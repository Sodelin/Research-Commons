import PowerWiring
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular
variable {n d : Nat}

/-- Common residue certificate, without quotient or remainder operations. -/
def Same (d x y : Nat) :=
  ∃ r, r < d ∧ ∃ a b, x=r+d*a ∧ y=r+d*b

private theorem decompose (h : 0<d) (x : Nat) : ∃ r,r<d ∧ ∃ a,x=r+d*a := by
  induction x with
  | zero => exact ⟨0,h,0,rfl⟩
  | succ x ih =>
    obtain ⟨r,t,a,rfl⟩ := ih
    by_cases e : r+1=d
    · refine ⟨0,h,a+1,?_⟩
      rw [Nat.zero_add,Nat.mul_succ,Nat.add_comm r, Nat.add_assoc, e]
    exact ⟨r+1,Nat.lt_of_le_of_ne t e,a,(Nat.succ_add ..).symm⟩

private theorem cancelRight {x y z : Nat} (e : x+z=y+z) : x=y := by
  have u := congrArg (fun b=>b-z) e
  change x+z-z=y+z-z at u
  rw [minus_self,minus_self] at u
  exact u

private theorem common (h : 0<d) (x y : Nat) (a b : Nat) (eq : x+d*a=y+d*b) :
    Same d x y := by
  obtain ⟨r,t,k,e⟩ := decompose h x
  rw [e,Nat.add_assoc,←Nat.mul_add] at eq
  have l : b≤k+a := by
    apply Nat.le_of_not_gt
    intro lt
    have g := Nat.mul_le_mul_left d (show k+a+1≤b from lt)
    rw [Nat.mul_succ] at g
    have u := Nat.le_trans g (Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq eq.symm))
    rw [Nat.add_comm r] at u
    exact Nat.not_lt_of_ge u (Nat.add_lt_add_left t _)
  refine ⟨r,t,k,k+a-b,e,cancelRight (z:=d*b) ?_⟩
  rw [←eq,Nat.add_assoc r (d*_ ) (d*b),←Nat.mul_add,diff_plus l]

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


theorem same_ok (h : 0<d) (x y : Nat) :
    Same d x y ↔ d ∣ x+(d-1)*y := by
  have shift : (d-1)*y+y=d*y := by rw [←Nat.succ_mul];exact congrArg (fun k=>k*y) (diff_plus h)
  constructor
  · rintro ⟨r,_,a,b,e,g⟩
    have eq : x+d*b=y+d*a := by rw [e,g,Nat.add_assoc,Nat.add_assoc,Nat.add_comm (d*a)]
    apply (add_multiple (show d ∣ d*b from ⟨b,rfl⟩)).mp
    refine ⟨y+a,?_⟩
    rw [Nat.add_comm x, Nat.add_assoc,eq,←Nat.add_assoc,shift,Nat.mul_add]
  rintro ⟨k,e⟩
  apply common h x y y k
  rw [←shift,←Nat.add_assoc,e,Nat.add_comm]

#print axioms same_ok

/-- The policy uses aggregated weights; it never constructs repeated copies. -/
def across (d : Nat) (x y : Wiring n) : Weight n :=
  fun i=>aggregate x i+(d-1)*aggregate y i

theorem compare_total (x y : Wiring n) (f : Row n) :
    total (payment (across d x y) f) = value f x+(d-1)*value f y := by
  have t (k) (h : k≤n) :
      stock (payment (across d x y) f) k h =
      stock (payment (aggregate x) f) k h + (d-1)*stock (payment (aggregate y) f) k h := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stock,stock,stock,ih,Nat.mul_add]
      have p : payment (across d x y) f ⟨k,h⟩ =
          payment (aggregate x) f ⟨k,h⟩ + (d-1)*payment (aggregate y) f ⟨k,h⟩ := by
        unfold payment
        split <;> rfl
      rw [p,Nat.add_assoc,←Nat.add_assoc ((d-1)*_),Nat.add_comm ((d-1)*_) (payment _ _ _),
        Nat.add_assoc (payment _ _ _),Nat.add_assoc]
  rw [←group_ok f x,←group_ok f y]
  exact t n _

def Distinguishes (d : Nat) (x y : Wiring n) (p : Policy n) :=
  ∀ f,readRow f p=true ↔ Same d (value f x) (value f y)

def discord (d : Nat) (x y : Wiring n) := active d (across d x y)

theorem discord_ok (h : 0<d) (x y : Wiring n) (i : Fin n) :
    discord d x y i=false ↔ Same d (aggregate x i) (aggregate y i) := by
  apply Iff.trans _ (same_ok h ..).symm
  unfold discord active
  apply Iff.trans _ (check_ok ..)
  unfold across
  cases check d (aggregate x i+(d-1)*aggregate y i)
  · exact ⟨fun t=>by contradiction,fun t=>by contradiction⟩
  exact ⟨fun _=>rfl,fun _=>rfl⟩

theorem compare_ok (h : 0<d) (x y : Wiring n) (p : Policy n) :
    Distinguishes d x y p ↔ Reads d (across d x y) p := by
  constructor
  · intro a f
    rw [compare_total]
    exact (a f).trans (same_ok h ..)
  intro a f
  have u := a f
  rw [compare_total] at u
  exact u.trans (same_ok h ..).symm

theorem compare_price (h : 0<d) (x y : Wiring n) :
    (∀ p,Distinguishes d x y p →
      (∀ i,discord d x y i=true → i ∈ trace (fun _=>false) p) ∧
      countOn (discord d x y) ≤ (trace (fun _=>false) p).length ∧
      (trace (fun _=>false) p).length≤height p) ∧
    (let p := probe d (across d x y) n (Nat.le_refl _) 0
     Distinguishes d x y p ∧ height p=countOn (discord d x y) ∧
       ∀ f, trace f p=roster d (across d x y) n (Nat.le_refl _) ∧
         (trace f p).length=countOn (discord d x y)) := by
  obtain ⟨l,u⟩ := optimum d (across d x y)
  constructor
  · intro p g
    have t := (compare_ok h ..).mp g
    rw [zero_path]
    exact ⟨forced_zero _ _ t,l p t⟩
  exact ⟨(compare_ok h ..).mpr u.1,u.2⟩
#print axioms compare_total
#print axioms discord_ok
#print axioms compare_ok
#print axioms compare_price

theorem compare_all (h : 0<d) (x y : Wiring n) :
    (∀ f,Same d (value f x) (value f y)) ↔
    ∀ i,Same d (aggregate x i) (aggregate y i) := by
  constructor
  · intro a i
    have t := a (fun j=>decide (j=i))
    rw [←group_ok,←group_ok,singleton,singleton] at t
    exact t
  intro a f
  apply (same_ok h ..).mpr
  rw [←compare_total]
  have u (k) (l : k≤n) : d ∣ stock (payment (across d x y) f) k l := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      rw [stock]
      apply (add_multiple ?_).mpr (ih _)
      unfold payment
      split
      · exact (same_ok h ..).mp (a _)
      exact ⟨0,rfl⟩
  exact u n _
#print axioms compare_all
#eval let x := singles 8 8 (Nat.le_refl _)
      let y := copies x 4
      (Cost 3 x,Cost 3 y,countOn (discord 3 x y),
       countOn (discord 3 x (.merge y (.tap ⟨0,by decide⟩ 1))))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular
