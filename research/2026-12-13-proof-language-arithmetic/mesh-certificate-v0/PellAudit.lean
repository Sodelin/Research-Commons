import RelationalTail
set_option autoImplicit false
namespace PellAudit
open ModulusZone RelationalTail

def defect (x : Value) := x.v*x.v-2*(x.d*x.d)
def advance (x : Value) (h : x.d≤x.v) : Value :=
  ⟨x.v+2*x.d,x.v+x.d,by have := x.pos; omega⟩

theorem flip (x : Value) (h : x.d≤x.v) : defect (advance x h) = -defect x := by
  simp only [defect,advance,show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,Int.mul_one,
    Int.one_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

def Pell (n : Nat) (x : Value) := (n:Int)<x.d ∧ x.d≤x.v ∧ (-1≤defect x ∧ defect x≤1)
def Side (n : Nat) (s : Int) := ∃ x, Pell n x ∧ defect x=s

private theorem next {n : Nat} {s : Int} (e : Side n s) : Side (n+1) (-s) := by
  obtain ⟨x,⟨a,b,c⟩,rfl⟩ := e
  refine ⟨advance x b,⟨?_,?_,?_⟩,flip x b⟩
  · dsimp [advance];omega
  · dsimp [advance];omega
  · rw [flip];constructor <;> omega

theorem both (n : Nat) : Side n (-1) ∧ Side n 1 := by
  induction n with
  | zero =>
    exact ⟨⟨⟨1,1,by decide⟩,by unfold Pell defect; decide,rfl⟩,
      ⟨⟨3,2,by decide⟩,by unfold Pell defect; decide,rfl⟩⟩
  | succ n ih => exact ⟨next ih.2,next ih.1⟩

theorem supply : Supply Pell := by
  intro n
  obtain ⟨x,h,_⟩ := (both n).1
  exact ⟨x,n,Nat.le_refl _,h⟩

private theorem norm (x y : Value) :
    (x.v*y.d-y.v*x.d)*(x.v*y.d+y.v*x.d) =
      defect x*(y.d*y.d)-defect y*(x.d*x.d) := by
  simp only [defect,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

private theorem bound (x y : Value) (p : defect x≤1) (q : -1≤defect y) :
    (x.v*y.d-y.v*x.d)*(x.v*y.d+y.v*x.d) ≤ y.d*y.d+x.d*x.d := by
  rw [norm]
  have a := Int.mul_le_mul_of_nonneg_right p (Int.le_of_lt (Int.mul_pos y.pos y.pos))
  have b := Int.mul_le_mul_of_nonneg_right q (Int.le_of_lt (Int.mul_pos x.pos x.pos))
  rw [Int.one_mul] at a
  rw [Int.neg_mul,Int.one_mul] at b
  omega

private theorem growing {k d : Int} (hk : 0<k) (h : k<d) : k<d*d := by
  have a := Int.mul_le_mul_of_nonneg_right (show 1≤d by omega) (show 0≤d by omega)
  rw [Int.one_mul] at a
  omega

theorem input_cauchy : Cauchy Pell := by
  intro k hk
  refine ⟨k.toNat,?_⟩
  rintro x y ⟨i,hi,a,b,c⟩ ⟨j,hj,d,e,f⟩ bad
  have tx := growing hk (show k<x.d by omega)
  have ty := growing hk (show k<y.d by omega)
  have u := Int.mul_lt_mul_of_pos_right tx (Int.mul_pos y.pos y.pos)
  have v := Int.mul_lt_mul_of_pos_right ty (Int.mul_pos x.pos x.pos)
  have w := Int.mul_le_mul_of_nonneg_left (bound x y c.2 f.1) (Int.le_of_lt hk)
  have p := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt y.pos)
  have r := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt x.pos)
  rw [Int.mul_comm y.d x.d] at r
  have lower : x.d*y.d+x.d*y.d≤x.v*y.d+y.v*x.d := by omega
  have z := Int.mul_pos x.pos y.pos
  have j := Int.mul_le_mul_of_nonneg_left lower (Int.le_of_lt z)
  have t := Int.mul_le_mul_of_nonneg_right bad (show 0≤x.v*y.d+y.v*x.d by omega)
  rw [Int.mul_comm y.d x.d] at t
  rw [Int.mul_assoc k] at t
  rw [Int.mul_add k] at w
  rw [Int.mul_add] at j
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at u v j t w
  omega

def bit (x : Value) : Value := if defect x<0 then ⟨0,1,by decide⟩ else ⟨1,1,by decide⟩
def image : Family := fun n y => ∃ x, Pell n x ∧ y=bit x

theorem respects {x y : Value} (same : x.v*y.d=y.v*x.d) : bit x = bit y := by
  have h := norm x y
  rw [same,Int.sub_self,Int.zero_mul] at h
  have e : defect x*(y.d*y.d)=defect y*(x.d*x.d) := by omega
  have sign : defect x<0 ↔ defect y<0 := by
    have p := Int.mul_pos x.pos x.pos
    have q := Int.mul_pos y.pos y.pos
    constructor
    · intro t
      have a := Int.mul_lt_mul_of_pos_right t q
      rw [e,Int.zero_mul] at a
      exact Int.lt_of_mul_lt_mul_right (by rw [Int.zero_mul];exact a) (Int.le_of_lt p)
    · intro t
      have a := Int.mul_lt_mul_of_pos_right t p
      rw [←e,Int.zero_mul] at a
      exact Int.lt_of_mul_lt_mul_right (by rw [Int.zero_mul];exact a) (Int.le_of_lt q)
  unfold bit
  by_cases a : defect x<0
  · rw [if_pos a,if_pos (sign.mp a)]
  · rw [if_neg a,if_neg (fun h => a (sign.mpr h))]

theorem image_not_cauchy : ¬Cauchy image := by
  intro c
  obtain ⟨n,t⟩ := c 1 (by decide)
  obtain ⟨⟨x,a,b⟩,⟨y,d,e⟩⟩ := both n
  apply t (bit y) (bit x) ⟨n,Nat.le_refl _,y,d,rfl⟩ ⟨n,Nat.le_refl _,x,a,rfl⟩
  unfold bit
  rw [b,e,if_pos (by decide : (-1:Int)<0),if_neg (by decide : ¬(1:Int)<0)]
  unfold RelationalTail.Sep
  decide

-- The two sides can also be treated as separate names of the same input.
def sideFamily (s : Int) : Family := fun n x => Pell n x ∧ defect x=s

theorem side_same :
    (∀ p, Lower (sideFamily (-1)) p ↔ Lower (sideFamily 1) p) := by
  have a : Supply (sideFamily (-1)) := by
    intro n
    obtain ⟨x,h,e⟩ := (both n).1
    exact ⟨x,n,Nat.le_refl _,h,e⟩
  have b : Supply (sideFamily 1) := by
    intro n
    obtain ⟨x,h,e⟩ := (both n).2
    exact ⟨x,n,Nat.le_refl _,h,e⟩
  have cut {s n x} (h : Late (sideFamily s) n x) : Late Pell n x := by
    obtain ⟨i,t,p,_⟩ := h
    exact ⟨i,t,p⟩
  have all (s t : Int) : Below (sideFamily s) (sideFamily t) := by
    intro k hk
    obtain ⟨n,h⟩ := input_cauchy k hk
    exact ⟨n,fun x y hx hy => h x y (cut hx) (cut hy)⟩
  exact (same_iff a b (all _ _) (all _ _)).mp ⟨all _ _,all _ _⟩

theorem separate_outputs {x y : Value} {n m : Nat} (p : sideFamily (-1) n x)
    (q : sideFamily 1 m y) : (bit x).v=0 ∧ (bit y).v=1 := by
  unfold bit
  rw [p.2,q.2,if_pos (by decide : (-1:Int)<0),if_neg (by decide : ¬(1:Int)<0)]
  exact ⟨rfl,rfl⟩

#print axioms side_same
#print axioms separate_outputs
#print axioms flip
#print axioms both
#print axioms supply
#print axioms input_cauchy
#print axioms respects
#print axioms image_not_cauchy
end PellAudit
