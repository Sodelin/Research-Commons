import PowerAdaptive
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag passes seek)
open SuffixSharp (Ready)
open SuffixCount (count)
open SuffixRelabel (Label reads)
open RadixPhase (Letter)
open PowerPanel (zeros hit)
open VisibleSuffix (width)
variable {n k m : Nat} {Q : Type} (read : Q → Fin n → Bool)

theorem sphere_two (k : Nat) : sphere k 2=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => change sphere k 2 + sphere k 1=k+2; rw [ih,sphere_one]

def vol (k : Nat) (w : Weight n) := total (fun i=>sphere k (w i))

theorem divide (k : Nat) (w : Weight n) (q : Fin n → Bool) :
    vol (k+1) w=vol k (after w q false)+vol k (after w q true) := by
  let f (b) (i) := sphere k (after w q b i)
  have split (i) : sphere (k+1) (w i)=f false i + f true i := by
    unfold f after
    cases h : q i with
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
  exact eq _ _


def Jump (p q : Fin n → Bool) :=
  ∀ a b, p a≠q a → p b≠q b → a=b

def charge : Nat → Nat
 | 0 => 1
 | k+1 => k+1

theorem gap (w : Weight n) (limit : ∀ x, w x ≤ 2)
    (p q : Fin n → Bool) (step : Jump p q) (k : Nat) :
    vol k (after w p false) ≤ vol k (after w q false)+charge k := by
  let f (i) := sphere k (after w p false i)
  let g (i) := sphere k (after w q false i)
  let h (i) := if p i=q i then 0 else charge k
  have nz (i) (t : 0 < h i) : p i≠q i := by
    intro e
    unfold h at t
    rw [if_pos e] at t
    exact Nat.lt_irrefl _ t
  have thin : Thin h := fun a b x y=>step _ _ (nz a x) (nz b y)
  have small := thin_bound h thin (charge k) (fun i=>by unfold h;split;exact Nat.zero_le _;exact Nat.le_refl _) n (Nat.le_refl _)
  have pt (i) : f i ≤ g i+h i := by
    unfold f g h after
    by_cases e : p i=q i
    · rw [if_pos e,e];exact Nat.le_refl _
    rw [if_neg e]
    have lo : sphere k (w i-1) ≤ sphere k (w i) ∧
        sphere k (w i) ≤ sphere k (w i-1)+charge k := by
      have t := limit i
      cases z : w i with
      | zero => exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
      | succ u =>
        cases u with
        | zero =>
          change sphere k 0 ≤ sphere k 1 ∧ sphere k 1 ≤ sphere k 0+charge k
          rw [sphere_zero,sphere_one,Nat.zero_add]
          exact ⟨Nat.zero_le _, by cases k <;> exact Nat.succ_pos _⟩
        | succ v =>
          rw [z] at t
          have y := Nat.le_zero.mp (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ t))
          subst v
          cases k with
          | zero => exact ⟨Nat.le_refl _,Nat.le_succ _⟩
          | succ k =>
            change sphere (k+1) 1 ≤ sphere (k+1) 2 ∧ sphere (k+1) 2 ≤ sphere (k+1) 1+(k+1)
            rw [sphere_one,sphere_two,Nat.one_add]
            exact ⟨Nat.succ_pos _,Nat.le_refl _⟩
    split <;> split
    · exact Nat.le_add_right _ _
    · exact lo.2
    · exact Nat.le_trans lo.1 (Nat.le_add_right _ _)
    exact Nat.le_add_right _ _
  have eq (m) (hm : m≤n) : stock f m hm ≤ stock g m hm+stock h m hm := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      rw [stock,stock,stock]
      exact Nat.le_trans (Nat.add_le_add (ih _) (pt _)) (Nat.le_of_eq (Nat.add_add_add_comm ..))
  exact Nat.le_trans (eq n _) (Nat.add_le_add_left small _)
#print axioms gap

def budget : Nat → Nat
 | 0 => 1
 | k+1 => (cap k+1)+(k+1)

theorem size (k) : budget (k+1)+charge k = budget k+budget k+1 := by
  cases k with
  | zero => rfl
  | succ k =>
    change (cap (k+1)+1)+(k+1+1)+(k+1) = (cap k+1+(k+1))+(cap k+1+(k+1))+1
    rw [cap_step, Nat.add_add_add_comm (cap k+1) (k+1), Nat.add_assoc]
    rw [Nat.succ_add,Nat.add_assoc,Nat.one_add];rfl

theorem crossing (w : Weight n) (limit : ∀ x, w x ≤ 2)
    (k) (small : vol (k+1) w ≤ budget (k+1))
    (p q : Fin n → Bool) (step : Jump p q)
    (before : budget k < vol k (after w p false)) :
    vol k (after w q true) ≤ budget k := by
  apply Nat.le_of_not_gt
  intro e
  have x := Nat.lt_of_lt_of_le before (gap w limit p q step k)
  have z := Nat.add_le_add x e
  rw [Nat.succ_add, Nat.add_right_comm, ←divide, Nat.add_succ] at z
  have a := Nat.le_trans z (Nat.add_le_add_right small (charge k))
  rw [size] at a
  exact Nat.not_succ_le_self _ a

theorem split_exists (family : Nat → Fin n → Bool)
    (first : ∀ i, family 0 i=false) (last : ∀ i, family m i=true)
    (step : ∀ i, i<m → Jump (family i) (family (i+1)))
    (w : Weight n) (limit : ∀ x, w x ≤ 2) (k)
    (small : vol (k+1) w ≤ budget (k+1)) :
    vol k w ≤ budget k ∨ ∃ i, i<m ∧ vol k (after w (family (i+1)) false) ≤ budget k ∧
      vol k (after w (family (i+1)) true) ≤ budget k := by
  by_cases h : vol k w ≤ budget k
  · exact .inl h
  have same (q : Fin n → Bool) (b : Bool) (g : ∀ i,q i=b) :
      vol k (after w q b)=vol k w := by
    have eq (u) (hu : u≤n) :
        stock (fun i=>sphere k (after w q b i)) u hu=stock (fun i=>sphere k (w i)) u hu := by
      induction u with
      | zero => rfl
      | succ u ih => rw [stock,stock,ih,after,if_pos (g _)]
    exact eq _ _
  right
  have loop (u) (hu : u≤m) : budget k < vol k (after w (family u) false) ∨
      ∃ i, i<m ∧ vol k (after w (family (i+1)) false) ≤ budget k ∧
        vol k (after w (family (i+1)) true) ≤ budget k := by
    induction u with
    | zero => left;rw [same _ _ first];exact Nat.lt_of_not_ge h
    | succ u ih =>
      rcases ih (Nat.le_of_lt hu) with x|y
      · have z := crossing w limit k small _ _ (step u hu) x
        by_cases p : budget k < vol k (after w (family (u+1)) false)
        · exact .inl p
        exact .inr ⟨u,hu,Nat.le_of_not_gt p,z⟩
      exact .inr y
  rcases loop m (Nat.le_refl _) with x|y
  · have z := crossing w limit k small _ _ (show Jump (family m) (family m) from
      fun _ _ t _=>False.elim (t rfl)) x
    rw [same _ _ last] at z
    exact False.elim (h z)
  exact y
#print axioms split_exists

theorem unique (w : Weight n) (small : vol 0 w ≤ 1) : Thin w := by
  let f (i) := sphere 0 (w i)
  have pos (x) (p : 0 < w x) : 0 < f x := by
    unfold f
    cases z : w x with
    | zero => rw [z] at p;exact False.elim (Nat.lt_irrefl _ p)
    | succ _ => exact Nat.zero_lt_one
  have one (m) (h : m≤n) (a : Fin n) (l : a.val<m) (p : 0 < w a) :
      0 < stock f m h := by
    induction m with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ m ih =>
      rw [stock]
      by_cases z : a.val<m
      · exact Nat.lt_of_lt_of_le (ih _ z) (Nat.le_add_right _ _)
      have eq : a=⟨m,h⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ l) (Nat.le_of_not_gt z))
      rw [←eq]
      exact Nat.lt_of_lt_of_le (pos a p) (Nat.le_add_left _ _)
  have two (m) (h : m≤n) (a b : Fin n) (l : a.val<m) (g : b.val<m)
      (p : 0 < w a) (q : 0 < w b) (t : stock f m h ≤ 1) : a=b := by
    induction m with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ m ih =>
      rw [stock] at t
      by_cases z : 0 < stock f m (Nat.le_of_lt h)
      · have last (i : Fin n) (v : i.val<m+1) (e : 0 < w i) : i.val<m := by
          apply Nat.lt_of_not_ge
          intro x
          have eq : i=⟨m,h⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ v) x)
          rw [←eq] at t
          exact Nat.not_succ_le_self 1 (Nat.le_trans (Nat.add_le_add z (pos i e)) t)
        exact ih _ (last a l p) (last b g q) (Nat.le_trans (Nat.le_add_right _ _) t)
      have last (i : Fin n) (v : i.val<m+1) (e : 0 < w i) : i.val=m :=
        Nat.le_antisymm (Nat.le_of_lt_succ v) (Nat.le_of_not_gt (fun x=>z (one _ _ i x e)))
      exact Fin.ext ((last a l p).trans (last b g q).symm)
  exact fun a b p q=>two _ _ a b a.isLt b.isLt p q small

def walls (qs : Nat → Q) : Nat → Fin n → Bool
 | 0 => fun _=>false
 | i+1 => read (qs i)

theorem bisect (inh : Fin n) (qs : Nat → Q)
    (last : ∀ x, walls read qs m x=true)
    (step : ∀ i, i<m → Jump (walls read qs i) (walls read qs (i+1)))
    (k) (w : Weight n) (limit : ∀ x, w x ≤ 2)
    (small : vol k w ≤ budget k) : Solves read w k := by
  induction k generalizing w with
  | zero =>
    cases seek (fun x=>0 < w x) (fun _=>inferInstance) with
    | mk o h =>
      cases o with
      | none => exact ⟨.leaf inh,Nat.zero_le _,fun x p=>False.elim (h x x.isLt p)⟩
      | some a => exact ⟨.leaf a,Nat.zero_le _,fun x p=>unique w small x a p h.1⟩
  | succ k ih =>
    rcases split_exists (walls read qs) (fun _=>rfl) last step w limit k small with
      z|⟨i,_,x,y⟩
    · obtain ⟨tr,h,v⟩ := ih w limit z
      exact ⟨tr,Nat.le_succ_of_le h,v⟩
    have lim (b) (a) : after w (read (qs i)) b a ≤ 2 := by
      unfold after
      split
      · exact limit a
      exact Nat.le_trans (Nat.sub_le _ _) (limit a)
    obtain ⟨l,lo,u⟩ := ih _ (lim false) x
    obtain ⟨r,hi,v⟩ := ih _ (lim true) y
    refine ⟨.ask (qs i) l r,Nat.succ_le_succ ?_,u,v⟩
    change (if depth l ≤ depth r then depth r else depth l) ≤ k
    split
    · exact hi
    exact lo
#print axioms bisect

variable {r d : Body} {j : Nat}
theorem last_true (s : Ready r d j) (power : Body.app d=width r n) (x : Label r d j) :
    flag s (zeros r n) x=true := by
  apply (passes ..).mpr
  apply (reads ..).mpr
  rw [power]
  change hit r n (SuffixDecode.decode r d j x) (zeros r n)
  clear power
  induction n with
  | zero => exact ⟨_,splice_zero_right _⟩
  | succ n ih => exact (PowerPanel.peel ..).mpr ⟨rfl,ih⟩

theorem wall_jump (s : Ready r d j) (power : Body.app d=width r n)
    (i : Nat) : Jump (walls (flag s) (zeros r) i) (walls (flag s) (zeros r) (i+1)) := by
  let f := flag s
  have at_or_after (x) (e : walls f (zeros r) i x≠walls f (zeros r) (i+1) x) :
      ∀ m, i≤m → f (zeros r m) x=true := by
    intro m l
    apply grows s power i m l
    cases z : f (zeros r i) x with
    | true => exact z
    | false =>
      apply False.elim
      apply e
      change _ = f (zeros r i) x
      rw [z]
      cases i with
      | zero => rfl
      | succ i =>
        change f (zeros r i) x=false
        cases h : f (zeros r i) x with
        | false => rfl
        | true => exact False.elim (Bool.false_ne_true (z.symm.trans
            (grows s power i (i+1) (Nat.le_succ _) x h)))
  have earlier (x) (e : walls f (zeros r) i x≠walls f (zeros r) (i+1) x) :
      ∀ m, m<i → f (zeros r m) x=false := by
    intro m l
    have h := at_or_after x e i (Nat.le_refl _)
    cases z : f (zeros r m) x with
    | false => rfl
    | true =>
      apply False.elim
      apply e
      cases i with
      | zero => exact False.elim (Nat.not_lt_zero _ l)
      | succ i => exact (grows s power m i (Nat.le_of_lt_succ l) x z).trans h.symm
  intro a b ha hb
  apply (PowerPanel.complete s power (fun i : Fin n=>zeros r i.val)).mpr (fun u l=>⟨⟨u,l⟩,rfl⟩) a b
  intro m
  have eq : f (zeros r m.val) a=f (zeros r m.val) b := by
    by_cases e : i ≤ m.val
    · exact (at_or_after a ha _ e).trans (at_or_after b hb _ e).symm
    exact (earlier a ha _ (Nat.lt_of_not_ge e)).trans (earlier b hb _ (Nat.lt_of_not_ge e)).symm
  apply (passes ..).symm.trans
  exact Iff.trans ⟨fun h=>eq.symm.trans h,fun h=>eq.trans h⟩ (passes ..)

theorem one_flip (s : Ready r d j) (power : Body.app d=width r n)
    (k : Nat) (small : (k+1)*(n+1) ≤ budget k) :
    Solves (flag s) (fun _=>2) k := by
  apply bisect (flag s) (SuffixPanel.last s) (zeros r) (m:=n+1) (last_true s power)
    (fun i _=>wall_jump s power i) k _ (fun _=>Nat.le_refl _)
  have eq (m) (h : m≤count r d 0 j) :
      stock (fun _=>sphere k 2) m h=(k+1)*m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [stock,ih,Nat.mul_succ,sphere_two]
  unfold vol total
  rw [eq,PowerPanel.pure_count s power]
  exact small
#print axioms last_true
#print axioms wall_jump
#print axioms one_flip

theorem within_two (s : Ready r d j) (power : Body.app d=width r n)
    (k : Nat) (necessary : (k+1)*(n+1) ≤ cap k+1) :
    Solves (flag s) (fun _=>2) (k+2) := by
  apply one_flip s power
  cases k with
  | zero =>
    rw [Nat.one_mul] at necessary
    exact Nat.le_trans (Nat.mul_le_mul_left 3 necessary) (Nat.le_succ 3)
  | succ k =>
    have t := Nat.le_trans (Nat.mul_le_mul_right (n+1)
      (show 2 ≤ k+1+1 from Nat.succ_le_succ (Nat.succ_pos _))) necessary
    have b := Nat.add_le_add necessary t
    have dist (a b u : Nat) : (a+b)*u=a*u+b*u := by
      induction u with
      | zero => rfl
      | succ u ih =>
        rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,ih]
        exact Nat.add_add_add_comm ..
    rw [←dist,←cap_step] at b
    exact Nat.le_trans b (Nat.le_add_right _ _)

#print axioms within_two
end FreeProofAction.PanelDesign.Adaptive

