import PowerVector
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine
variable {n d : Nat}
private theorem add_multiple {x y : Nat} (t : d ∣ y) :
    d ∣ x+y ↔ d ∣ x := by
  obtain ⟨b,rfl⟩ := t
  constructor
  · rintro ⟨a,e⟩
    cases d with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_mul] at e
      exact ⟨0,e⟩
    | succ d =>
      have l : b≤a := Nat.le_of_not_gt (fun h=>Nat.not_lt_of_ge
        (Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq e))
        (Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_succ _)))
      refine ⟨a-b,?_⟩
      have g : x+d.succ*b=d.succ*(a-b)+d.succ*b := by rw [← Nat.mul_add,diff_plus l,e]
      have u := congrArg (fun z=>z-d.succ*b) g
      change x+d.succ*b-d.succ*b=d.succ*(a-b)+d.succ*b-d.succ*b at u
      rw [minus_self,minus_self] at u
      exact u
  rintro ⟨a,rfl⟩
  exact ⟨a+b,(Nat.mul_add ..).symm⟩



private theorem exchange (a b x y : Nat) : a+b+(x+y)=a+x+(b+y) := by
  rw [Nat.add_assoc a b,←Nat.add_assoc b,Nat.add_comm b x,Nat.add_assoc a x,Nat.add_assoc x]


theorem shift (p : 0<d) {a b : Nat} (e : Same d a b) (x y : Nat) :
    Same d (x+a) (y+b) ↔ Same d x y := by
  apply (same_ok p ..).trans
  rw [Nat.mul_add,exchange]
  exact (add_multiple ((same_ok p ..).mp e)).trans (same_ok p ..).symm

private theorem reflSame (p : 0<d) (x : Nat) : Same d x x := by
  apply (same_ok p ..).mpr
  refine ⟨x,?_⟩
  rw [Nat.add_comm,←Nat.succ_mul]
  exact congrArg (fun a=>a*x) (diff_plus p)

private theorem symmetry {a b : Nat} : Same d a b ↔ Same d b a := by
  constructor <;> rintro ⟨r,t,i,j,u,v⟩ <;> exact ⟨r,t,j,i,v,u⟩

structure Claim (n : Nat) where
  row : Test n
  left : Nat
  right : Nat

def Holds (t : Claim n) (f : Row n) := Same t.row.d
  (value f t.row.x+t.left) (value f t.row.y+t.right)

def exclusive (f z : Row n) : Row n := fun i=>f i && !(z i)

private theorem parts (x : Wiring n) (f z : Row n) :
    value f x=value (exclusive f z) x+value (fun i=>f i && z i) x := by
  induction x with
  | blank => rfl
  | tap i w =>
    unfold value exclusive
    cases f i <;> cases z i <;> first | rfl | exact (Nat.zero_add _).symm
  | merge a b u v => rw [value,value,value,u,v,exchange]

/-- Only coordinates where f differs from a feasible origin survive.
At origin-on positions the roles of the two weights are interchanged. -/
theorem kernel (t : Claim n) (z f : Row n) (ok : Holds t z) :
    Holds t f ↔ Same t.row.d
      (value (exclusive f z) t.row.x + value (exclusive z f) t.row.y)
      (value (exclusive f z) t.row.y + value (exclusive z f) t.row.x) := by
  have e (u v : Wiring n) (a b : Nat) :
      value f u+a+(value z v+b) =
      value (exclusive f z) u + value (exclusive z f) v +
      (value (fun i=>f i && z i) u+value (fun i=>z i && f i) v+(a+b)) := by
    rw [exchange,parts u f z,parts v z f,exchange (value (exclusive f z) u) _ _ _,Nat.add_assoc (_+_)]
  have c (u : Wiring n) : value (fun i=>f i && z i) u=value (fun i=>z i && f i) u := by
    induction u with
    | blank => rfl
    | tap i w => unfold value;cases f i <;> cases z i <;> rfl
    | merge a b g h => rw [value,value,g,h]
  unfold Holds at *
  apply (shift t.row.pos (symmetry.mp ok) _ _).symm.trans
  rw [e,e,c t.row.x,c t.row.y,Nat.add_comm t.right t.left]
  rw [Nat.add_comm (value (fun i=>z i && f i) t.row.y) (value (fun i=>z i && f i) t.row.x)]
  exact shift t.row.pos (reflSame t.row.pos _) _ _
#print axioms kernel

def flip (z : Row n) (i : Fin n) : Row n := put z i (!(z i))

private theorem isolated (z : Row n) (i : Fin n) (x : Wiring n) :
    value (exclusive (flip z i) z) x=(if z i then 0 else aggregate x i) ∧
    value (exclusive z (flip z i)) x=(if z i then aggregate x i else 0) := by
  induction x with
  | blank => cases z i <;> exact ⟨rfl,rfl⟩
  | tap j w =>
    unfold value aggregate exclusive flip put
    by_cases e : j=i
    · subst j
      rw [if_pos rfl,if_pos rfl]
      cases z i <;> exact ⟨rfl,rfl⟩
    rw [if_neg e,if_neg (Ne.symm e)]
    cases z i <;> cases z j <;> exact ⟨rfl,rfl⟩
  | merge a b u v =>
    rw [value,value,aggregate,u.1,u.2,v.1,v.2]
    cases z i <;> exact ⟨rfl,rfl⟩

theorem flip_ok (t : Claim n) (z : Row n) (ok : Holds t z) (i : Fin n) :
    Holds t (flip z i) ↔ discord t.row.d t.row.x t.row.y i=false := by
  apply (kernel t _ _ ok).trans
  rw [(isolated z i _).1,(isolated z i _).1,(isolated z i _).2,(isolated z i _).2]
  apply Iff.trans _ (discord_ok t.row.pos ..).symm
  cases z i
  · exact Iff.rfl
  change Same _ (0+_) (0+_) ↔ _
  rw [Nat.zero_add,Nat.zero_add]
  exact symmetry
#print axioms flip_ok

def offset (t : Claim n) := t.left+(t.row.d-1)*t.right
def answer (t : Claim n) (f : Row n) :=
  readRow f (probe t.row.d (across t.row.d t.row.x t.row.y) n (Nat.le_refl _) (offset t))

theorem answer_ok (t : Claim n) (f : Row n) : answer t f=true ↔ Holds t f := by
  apply (probe_ok ..).2.trans
  change _ ∣ offset t+total (payment _ f) ↔ _
  rw [compare_total,Nat.add_comm (offset t)]
  apply Iff.trans _ (same_ok t.row.pos ..).symm
  unfold offset
  rw [exchange (value f _) (_*_) t.left _,Nat.mul_add]

def all (ts : List (Claim n)) (f : Row n) := ts.all (fun t=>answer t f)
def mask (ts : List (Claim n)) := supportOf (joint (ts.map Claim.row))
def Fits (ts : List (Claim n)) (f : Row n) := ∀ t,t∈ts → Holds t f

theorem all_ok (ts : List (Claim n)) (f : Row n) : all ts f=true ↔ Fits ts f := by
  unfold Fits
  induction ts with
  | nil => exact ⟨fun _ _ h=> (nomatch h),fun _=>rfl⟩
  | cons a ts ih =>
    change (answer a f && all ts f)=true ↔ _
    constructor
    · intro h t mem
      cases mem with
      | head =>
        apply (answer_ok ..).mp
        cases e : answer a f
        · rw [e] at h;contradiction
        rfl
      | tail _ g =>
        apply ih.mp _ _ g
        cases e : answer a f <;> rw [e] at h
        · contradiction
        exact h
    intro h
    rw [(answer_ok ..).mpr (h a (.head _)), ih.mpr (fun t l=>h t (.tail _ l))]
    rfl



theorem mask_ok (ts : List (Claim n)) (i : Fin n) :
    mask ts i=false ↔ ∀ t,t∈ts → discord t.row.d t.row.x t.row.y i=false := by
  apply (union_ok ..).trans
  have mem (t : Claim n) (h : t∈ts) : t.row∈ts.map Claim.row := by
    induction h with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  constructor
  · exact fun a t h=>a _ (mem t h)
  intro a
  clear mem
  induction ts with
  | nil => intro t h;contradiction
  | cons t ts ih =>
    intro r h
    cases h with
    | head => exact a t (.head _)
    | tail _ l => exact ih (fun _ h=>a _ (.tail _ h)) _ l

theorem all_stable (ts : List (Claim n)) (f g : Row n)
    (agree : ∀ i,mask ts i=true → f i=g i) : all ts f=all ts g := by
  have eq (t : Claim n) (mem : t∈ts) : answer t f=answer t g := by
    let w := across t.row.d t.row.x t.row.y
    have z (k) (h : k≤n) (u) :
        readRow f (probe t.row.d w k h u)=readRow g (probe t.row.d w k h u) := by
      induction k generalizing u with
      | zero => rfl
      | succ k ih =>
        rw [probe]
        split
        · exact ih _ _
        next r =>
          have a := agree ⟨k,h⟩ (by
            cases e : mask ts ⟨k,h⟩
            · have q := (mask_ok ..).mp e t mem
              change (!(check t.row.d (w ⟨k,h⟩)))=false at q
              rw [Bool.eq_false_iff.mpr r] at q;contradiction
            rfl)
          rw [readRow,readRow,a,ih,ih]
    exact z n _ (offset t)
  have allEq (xs : List (Claim n)) (sub : ∀ t,t∈xs → t∈ts) : all xs f=all xs g := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (answer a f && all xs f)=(answer a g && all xs g)
      rw [eq a (sub a (.head _)),ih (fun t m=>sub t (.tail _ m))]
  exact allEq ts (fun _ m=>m)


theorem latent (ts : List (Claim n)) (z : Row n) (ok : Fits ts z) (i : Fin n) :
    all ts (flip z i)=true ↔ mask ts i=false := by
  apply (all_ok ..).trans
  apply Iff.trans _ (mask_ok ..).symm
  exact ⟨fun a t h=>(flip_ok t z (ok t h) i).mp (a t h),
    fun a t h=>(flip_ok t z (ok t h) i).mpr (a t h)⟩

private theorem trace_ok (p : Policy n) (z : Row n) :
    (trace z p).length≤height p ∧
    ∀ f : Row n,(∀ i,i∈trace z p → f i=z i) → readRow f p=readRow z p := by
  induction p with
  | stop _ => exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  | ask i no yes a b =>
    rw [trace,height]
    constructor
    · rw [List.length_cons]
      split
      · exact Nat.succ_le_succ (Nat.le_trans b.1 (both ..).2)
      exact Nat.succ_le_succ (Nat.le_trans a.1 (both ..).1)
    intro f h
    rw [readRow,readRow,h i (.head _)]
    split
    next u => rw [if_pos u] at h;exact b.2 f (fun j g=>h j (.tail _ g))
    next u => rw [if_neg u] at h;exact a.2 f (fun j g=>h j (.tail _ g))

theorem affine_price (ts : List (Claim n)) (z : Row n) (ok : Fits ts z) :
    (∀ p,SolvesRow (all ts) p →
      (∀ i,mask ts i=true → i ∈ trace z p) ∧
      countOn (mask ts) ≤ (trace z p).length ∧
      (trace z p).length≤height p) ∧
    (let m := mask ts
     let p := gather m (all ts) n (Nat.le_refl _) (fun _=>false)
     SolvesRow (all ts) p ∧ height p=countOn m ∧
       ∀ f, trace f p=order m n (Nat.le_refl _) ∧
         (trace f p).length=countOn m) := by
  constructor
  · intro p g
    have force (i) (t : mask ts i=true) : i∈trace z p := by
      by_cases r : seen i (trace z p)=true
      · exact (seen_ok ..).mp r
      have eq := (trace_ok p z).2 (flip z i) (by
        intro j l
        exact if_neg (fun e : j=i=>r ((seen_ok ..).mpr (e ▸ l))))
      rw [g,g,(all_ok ..).mpr ok] at eq
      rw [(latent ts z ok i).mp eq] at t
      contradiction
    exact ⟨force,account _ n (Nat.le_refl _) _ (fun i _=>force i),(trace_ok p z).1⟩
  let m := mask ts
  let u : Row n := fun _=>false
  refine ⟨fun f=>gather_ok m (all ts) f (fun g=>all_stable ts g f) n _ u
    (fun i l=>False.elim (Nat.not_lt_of_ge l i.isLt)),(gather_cost m (all ts) u n _ u).1,?_⟩
  intro f
  obtain ⟨_,a,b⟩ := gather_cost m (all ts) f n (Nat.le_refl _) u
  exact ⟨a,(congrArg List.length a).trans b⟩

theorem impossible (ts : List (Claim n)) (bad : ∀ f,¬Fits ts f) :
    SolvesRow (all ts) (.stop false) ∧ height (Policy.stop (n:=n) false)=0 :=
  ⟨fun f=>(Bool.eq_false_iff.mpr (fun h=>bad f ((all_ok ..).mp h))).symm,rfl⟩
#print axioms answer_ok
#print axioms all_ok
#print axioms mask_ok
#print axioms all_stable
#print axioms latent
#print axioms affine_price
#print axioms impossible
#eval let a : Wiring 3 := .tap ⟨0,by decide⟩ 1
      let b : Wiring 3 := .tap ⟨1,by decide⟩ 1
      let c : Wiring 3 := .tap ⟨2,by decide⟩ 1
      let u : Claim 3 := ⟨⟨2,by decide,a,b⟩,0,1⟩
      let v : Claim 3 := ⟨⟨3,by decide,b,c⟩,0,0⟩
      let ts := [u,v]
      let z : Row 3 := unitRow ⟨0,by decide⟩
      (all ts (fun _=>false), all ts z,countOn (mask ts),all ts (flip z ⟨2,by decide⟩))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine
