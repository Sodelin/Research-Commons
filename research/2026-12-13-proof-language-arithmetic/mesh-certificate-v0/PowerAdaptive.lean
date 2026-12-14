import PanelAdaptive
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag passes seek)
open SuffixSharp (Ready)
open SuffixCount (count)
open SuffixRelabel (Label reads)
open RadixPhase (Letter)
open PowerPanel (zeros hit)
open VisibleSuffix (width)
variable {n k : Nat} {Q : Type} (read : Q → Fin n → Bool)

def Solves (w : Weight n) (k : Nat) :=
  ∃ tree, depth tree ≤ k ∧ Wins read tree w

-- Stop when one side would have used too many lies.
theorem vote (q : Q) (w : Weight n) (a b m : Nat)
    (budget : a+b ≤ m+1)
    (fa : ∀ x, read q x=false → w x ≤ a)
    (tb : ∀ x, read q x=true → w x ≤ b)
    (next : ∀ (v : Weight n), (∀ x, v x ≤ w x) →
      ∀ c, (∀ x, 0 < v x → read q x=c) → Solves read v k) :
    Solves read w (k+m) := by
  induction m using Nat.strongRecOn generalizing a b w with
  | ind m ih =>
    have done (c) (h : ∀ x, 0 < w x → read q x=c) : Solves read w (k+m) := by
      obtain ⟨tree,l,g⟩ := next w (fun _=>Nat.le_refl _) c h
      exact ⟨tree,Nat.le_trans l (Nat.le_add_right _ _),g⟩
    cases a with
    | zero =>
      apply done true
      intro x p
      cases h : read q x with
      | false => exact False.elim (Nat.not_lt_of_ge (fa x h) p)
      | true => rfl
    | succ a =>
      cases b with
      | zero =>
        apply done false
        intro x p
        cases h : read q x with
        | true => exact False.elim (Nat.not_lt_of_ge (tb x h) p)
        | false => rfl
      | succ b =>
        cases m with
        | zero =>
          exact False.elim (Nat.not_lt_of_ge (Nat.le_of_succ_le_succ budget)
            (Nat.lt_of_lt_of_le (Nat.succ_pos a) (Nat.le_add_right _ _)))
        | succ m =>
          have step (c) (x) : after w (read q) c x ≤ w x := by
            unfold after
            split
            · exact Nat.le_refl _
            exact Nat.sub_le _ _
          have cont (c) (v : Weight n) (h : ∀ x, v x ≤ after w (read q) c x) :=
            next v (fun x=>Nat.le_trans (h x) (step c x))
          have dec (z u : Nat) (h : z ≤ u+1) : z-1 ≤ u := by
            cases z with
            | zero => exact Nat.zero_le _
            | succ z => exact Nat.le_of_succ_le_succ h
          obtain ⟨l,lw,lg⟩ := ih m (Nat.lt_succ_self m) (after w (read q) false) (a+1) b
            (Nat.le_of_succ_le_succ budget) (fun x h=>Nat.le_trans (step _ x) (fa x h))
            (fun x h=>by unfold after;rw [h,if_neg (Ne.symm Bool.false_ne_true)];exact dec _ _ (tb x h))
            (cont false)
          rw [Nat.succ_add] at budget
          obtain ⟨r,rw,rg⟩ := ih m (Nat.lt_succ_self m) (after w (read q) true) a (b+1)
            (Nat.le_of_succ_le_succ budget)
            (fun x h=>by unfold after;rw [h,if_neg Bool.false_ne_true];exact dec _ _ (fa x h))
            (fun x h=>Nat.le_trans (step _ x) (tb x h)) (cont true)
          refine ⟨.ask q l r,Nat.succ_le_succ ?_,lg,rg⟩
          change (if depth l ≤ depth r then depth r else depth l) ≤ k+m
          split
          · exact rw
          exact lw

def cap : Nat → Nat
 | 0 => 0
 | z+1 => cap z + 1 + cap z

theorem search (inh : Fin n) (qs : Nat → Q)
    (mono : ∀ i j, i ≤ j → ∀ x, read (qs i) x=true → read (qs j) x=true)
    (t z l : Nat) (w : Weight n) (bound : ∀ x, w x ≤ t+1)
    (sep : ∀ x y, 0 < w x → 0 < w y →
      (∀ i, l ≤ i → i < l+cap z → read (qs i) x=read (qs i) y) → x=y) :
    Solves read w ((t+(t+1))*z) := by
  induction z generalizing w l with
  | zero =>
    cases seek (fun x=>0 < w x) (fun _=>inferInstance) with
    | mk o h =>
      cases o with
      | none => exact ⟨.leaf inh,Nat.zero_le _,fun x p=>False.elim (h x x.isLt p)⟩
      | some a => exact ⟨.leaf a,Nat.zero_le _,fun x p=>sep x a p h.1
          (fun i lo hi=>False.elim (Nat.not_lt_of_ge lo hi))⟩
  | succ z ih =>
    let mid := l+cap z
    have top : l+cap (z+1)=mid+1+cap z := by
      unfold mid
      rw [cap,←Nat.add_assoc,←Nat.add_assoc]
    rw [Nat.mul_succ]
    apply vote read (qs mid) w (t+1) (t+1) (t+(t+1))
      (Nat.le_of_eq (Nat.succ_add _ _)) (fun x _=>bound x) (fun x _=>bound x)
    intro v sub c side
    have vb (x) := Nat.le_trans (sub x) (bound x)
    cases c with
    | true =>
      apply ih l v vb
      intro x y a b e
      apply sep x y (Nat.lt_of_lt_of_le a (sub _)) (Nat.lt_of_lt_of_le b (sub _))
      intro i lo hi
      by_cases p : i < mid
      · exact e i lo p
      have s := mono mid i (Nat.le_of_not_lt p)
      exact (s x (side x a)).trans (s y (side y b)).symm
    | false =>
      apply ih (mid+1) v vb
      intro x y a b e
      apply sep x y (Nat.lt_of_lt_of_le a (sub _)) (Nat.lt_of_lt_of_le b (sub _))
      intro i lo hi
      rw [top] at hi
      by_cases p : mid < i
      · exact e i p hi
      have f (u) (g : 0 < v u) : read (qs i) u=false := by
        cases h : read (qs i) u with
        | false => rfl
        | true => exact False.elim (Bool.false_ne_true ((side u g).symm.trans
            (mono i mid (Nat.le_of_not_lt p) u h)))
      exact (f x a).trans (f y b).symm

variable {r d : Body} {j : Nat}

theorem grows (s : Ready r d j) (power : Body.app d = width r n)
    (i m : Nat) (le : i ≤ m) (x : Label r d j)
    (h : flag s (zeros r i) x=true) : flag s (zeros r m) x=true := by
  have link (u) : flag s (zeros r u) x=true ↔ hit r n (SuffixDecode.decode r d j x) (zeros r u) := by
    apply (passes ..).trans
    apply (reads ..).trans
    rw [power];exact Iff.rfl
  induction le with
  | refl => exact h
  | @step m _ ih =>
    have p := (link m).mp ih
    apply (link (m+1)).mpr
    clear link power h ih
    cases n with
    | zero => exact ⟨_,splice_zero_right _⟩
    | succ n =>
      apply (PowerPanel.peel ..).mpr
      exact ⟨rfl,factors_trans (PowerPanel.bigger r n 1) p⟩

theorem power_search (s : Ready r d j) (power : Body.app d = width r n)
    (t z : Nat) (enough : n ≤ cap z) :
    Solves (flag s) (fun _=>t+1) ((t+(t+1))*z) := by
  apply search (flag s) (SuffixPanel.last s) (zeros r) (grows s power)
    t z 0 _ (fun _=>Nat.le_refl _)
  intro a b _ _ e
  apply (PowerPanel.complete s power (fun i : Fin n=>zeros r i.val)).mpr (fun m h=>⟨⟨m,h⟩,rfl⟩) a b
  intro i
  have f := e i.val (Nat.zero_le _) (by rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le i.isLt enough)
  apply (passes ..).symm.trans
  exact Iff.trans ⟨fun h=>f.symm.trans h,fun h=>f.trans h⟩ (passes ..)

#print axioms vote
#print axioms search
#print axioms grows
#print axioms power_search

-- sphere k w counts length-k answer strings compatible with w credits.
def sphere : Nat → Nat → Nat
 | 0,0 => 0
 | 0,_+1 => 1
 | k+1,w => sphere k w + sphere k (w-1)

theorem cap_step (k) : cap (k+1)+1=(cap k+1)+(cap k+1) := by
  rw [cap]; rfl

theorem sphere_zero (k) : sphere k 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => change sphere k 0 + sphere k 0=0; rw [ih]

theorem sphere_one (k) : sphere k 1=1 := by
  induction k with
  | zero => rfl
  | succ k ih => change sphere k 1 + sphere k 0=1; rw [ih,sphere_zero]

theorem sphere_le (k w) : sphere k w ≤ cap k+1 := by
  induction k generalizing w with
  | zero =>
    cases w with
    | zero => exact Nat.zero_le _
    | succ _ => exact Nat.le_refl _
  | succ k ih =>
    rw [cap_step, sphere]
    exact Nat.add_le_add (ih _) (ih _)

theorem thin_bound (w : Weight n) (thin : Thin w) (a : Nat) (h : ∀ i, w i ≤ a)
    (m) (hm : m≤n) : stock w m hm ≤ a := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let i : Fin n := ⟨m,hm⟩
    by_cases p : 0 < w i
    · have zs (u) (g : u ≤ m) (k : u≤n) : stock w u k=0 := by
        induction u with
        | zero => rfl
        | succ u iz =>
          have z : w ⟨u,k⟩=0 :=
            Nat.le_zero.mp (Nat.le_of_not_gt (fun e=>Nat.ne_of_lt g
              (congrArg Fin.val (thin ⟨u,k⟩ i e p))))
          rw [stock,iz (Nat.le_of_lt g),z]
      rw [stock,zs m (Nat.le_refl _),Nat.zero_add]
      exact h _
    rw [stock, show w ⟨m,hm⟩=0 from Nat.le_zero.mp (Nat.le_of_not_gt p)]
    exact ih _

theorem sphere_bound (tree : Tree Q n) (w : Weight n) (win : Wins read tree w)
    (k : Nat) (limit : depth tree ≤ k) :
    total (fun i=>sphere k (w i)) ≤ cap k+1 := by
  induction tree generalizing w k with
  | leaf a =>
    change ∀ i, 0 < w i → i=a at win
    have p (i) (e : 0 < sphere k (w i)) : 0 < w i := by
      cases h : w i with
      | zero => rw [h,sphere_zero] at e; exact False.elim (Nat.lt_irrefl _ e)
      | succ _ => exact Nat.succ_pos _
    exact thin_bound _ (fun i j x y=>(win i (p i x)).trans (win j (p j y)).symm)
      _ (fun i=>sphere_le _ _) _ _
  | ask q l r il ir =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ limit)
    | succ k =>
      have z := Nat.le_of_succ_le_succ limit
      have left := il _ win.1 k (Nat.le_trans (both _ _).1 z)
      have right := ir _ win.2 k (Nat.le_trans (both _ _).2 z)
      let f (b) (i) := sphere k (after w (read q) b i)
      have split (i) : sphere (k+1) (w i)=f false i + f true i := by
        unfold f after
        cases h : read q i with
        | false => rfl
        | true => exact Nat.add_comm _ _
      have eq (m) (hm : m≤n) :
          stock (fun i=>sphere (k+1) (w i)) m hm =
          stock (f false) m hm + stock (f true) m hm := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [stock,stock,stock,ih,split]
          exact Nat.add_add_add_comm ..
      rw [cap_step]
      exact Nat.le_trans (Nat.le_of_eq (eq n (Nat.le_refl _))) (Nat.add_le_add left right)

theorem power_lower (s : Ready r d j) (power : Body.app d = width r n)
    (t k : Nat) (win : Solves (flag s) (fun _=>t+1) k) :
    sphere k (t+1)*(n+1) ≤ cap k+1 := by
  obtain ⟨tree,dw,ok⟩ := win
  have b := sphere_bound (flag s) tree _ ok k dw
  have eq (m) (h : m≤count r d 0 j) :
      stock (fun _=>sphere k (t+1)) m h=sphere k (t+1)*m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [stock,ih,Nat.mul_succ]
  unfold total at b
  rw [eq,PowerPanel.pure_count s power] at b
  exact b

theorem exact_noiseless (s : Ready r d j) (power : Body.app d = width r n)
    (k) : Solves (flag s) (fun _=>1) k ↔ n ≤ cap k := by
  constructor
  · intro win
    have b := power_lower s power 0 k win
    rw [sphere_one,Nat.one_mul] at b
    exact Nat.le_of_succ_le_succ b
  intro e
  have h := power_search s power 0 k e
  change Solves _ (fun _=>1) (1*k) at h
  rw [Nat.one_mul] at h
  exact h

#print axioms sphere_bound
#print axioms power_lower
#print axioms exact_noiseless

theorem gain (m : Nat) : m+3 ≤ cap (m+2) := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    change m+3+1 ≤ cap (m+2+1)
    rw [cap]
    exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_add_right _ _)

-- Every power exponent at least three: strict advantage over all
-- nonadaptive distance panels, including those allowed repetitions.
theorem strict_gain (s : Ready r d j) (m : Nat) (power : Body.app d = width r (m+3))
    (t : Nat) :
    Solves (flag s) (fun _=>t+1) ((t+(t+1))*(m+2)) ∧
    ∀ k (p : Fin k → List (Letter r)), PowerPanel.Apart s p (t+(t+1)) →
      (t+(t+1))*(m+2) < k := by
  refine ⟨power_search s power t _ (gain m),?_⟩
  intro k p h
  have b := PowerPanel.lower_distance s power p h
  rw [Nat.mul_succ _ (m+2)] at b
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) b

#print axioms strict_gain
end FreeProofAction.PanelDesign.Adaptive

