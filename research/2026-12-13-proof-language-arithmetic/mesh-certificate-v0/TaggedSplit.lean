import Init
import Init.Omega
set_option autoImplicit false
namespace TaggedSplit

-- Cleared rational abscissae and ordinates. Each leaf has its own tag,
-- local floor and ceiling. Splits on different trees need not coincide.
inductive Tagged (f : Nat → Int) : Nat → Nat → Int → Int → Prop
  | cell (a b t : Nat) (l u : Int) (ht : a≤t) (hb : t≤b)
      (localBand : ∀ i, a≤i → i≤b → l≤f i ∧ f i≤u) :
      Tagged f a b (((b:Int)-a)*f t) (((b:Int)-a)*(u-l))
  | split {a c b : Nat} {v e w d : Int} :
      Tagged f a c v e → Tagged f c b w d → Tagged f a b (v+w) (e+d)

-- Refinement to the same atomic left tags; no integral is supplied.
def ticks (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => ticks f n + f n

theorem leaf {f : Nat → Int} {a b : Nat} {l u : Int} (ab : a≤b)
    (h : ∀ i, a≤i → i≤b → l≤f i ∧ f i≤u) :
    ((b:Int)-a)*l ≤ ticks f b-ticks f a ∧ ticks f b-ticks f a ≤ ((b:Int)-a)*u := by
  induction b with
  | zero =>
    have x : a=0 := by omega
    simp [x]
  | succ b ih =>
    if s : a=b+1 then simp [s]
    else
      have r := ih (by omega) (fun i hi hj => h i hi (by omega))
      have y := h b (by omega) (by omega)
      rw [ticks,Int.natCast_add,Int.natCast_one]
      simp only [Int.sub_mul,Int.add_mul,Int.one_mul] at r ⊢
      constructor <;> omega

theorem refine_bound {f : Nat → Int} {a b : Nat} {v e : Int}
    (h : Tagged f a b v e) :
    -e≤v-(ticks f b-ticks f a) ∧ v-(ticks f b-ticks f a)≤e := by
  induction h with
  | cell a b t l u at' tb h =>
    have r := leaf (Nat.le_trans at' tb) h
    have pos : 0≤(b:Int)-a := by omega
    have p := Int.mul_le_mul_of_nonneg_left (h t at' tb).1 pos
    have q := Int.mul_le_mul_of_nonneg_left (h t at' tb).2 pos
    rw [Int.mul_sub]
    constructor <;> omega
  | split _ _ i j => constructor <;> omega

-- Whole grid may cross c in the interior of a cell; independent halves.
theorem split_error {f : Nat → Int} {a c b : Nat} {v e w d z g : Int}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g) :
    -(e+d+g)≤v-(w+z) ∧ v-(w+z)≤e+d+g := by
  have h := refine_bound whole
  have t := refine_bound (Tagged.split left right)
  constructor <;> omega

-- Independent cutoffs with any budget allocation. At common positive
-- scale D, the discrepancy of normalized reports is strictly below 1/m.
theorem narrow {f : Nat → Int} {a c b : Nat} {v e w d z g m D A B C : Int}
    (whole : Tagged f a b v e) (left : Tagged f a c w d) (right : Tagged f c b z g)
    (hm : 0<m) (hw : m*e≤A) (hl : m*d≤B) (hr : m*g≤C) (room : A+B+C<D) :
    0<D ∧ -D<m*(v-(w+z)) ∧ m*(v-(w+z))<D := by
  obtain ⟨p,q⟩ := split_error whole left right
  have x := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt hm)
  have y := Int.mul_le_mul_of_nonneg_left q (Int.le_of_lt hm)
  simp only [Int.mul_neg,Int.mul_add] at x y
  exact ⟨by omega,by omega,by omega⟩

#print axioms leaf
#print axioms refine_bound
#print axioms split_error
#print axioms narrow

-- At each joint comparison, clear all the rational stocks together.
-- f and the three endpoints can vary with this clearance.
def Tail (a b : Nat) (v e : Int) (D : Int) (f : Nat → Int) (m : Int) :=
  Tagged f a b v e ∧ 3*m*e<D

theorem additivity {m : Int} (hm : 0<m)
    (D v w z : Nat → Nat → Nat → Int)
    (fine : ∃ I J K : Nat, ∀ i j k, I≤i → J≤j → K≤k →
      ∃ f a c b e d g,
      Tail a b (v i j k) e (D i j k) f m ∧
      Tail a c (w i j k) d (D i j k) f m ∧
      Tail c b (z i j k) g (D i j k) f m) :
    ∃ I J K : Nat, ∀ i j k, I≤i → J≤j → K≤k →
      let t := m*(v i j k-(w i j k+z i j k))
      0<D i j k ∧ -(D i j k)<t ∧ t<D i j k := by
  obtain ⟨I,J,K,h⟩ := fine
  refine ⟨I,J,K,?_⟩
  intro i j k hi hj hk
  obtain ⟨f,a,c,b,e,d,g,⟨s,u⟩,⟨t,x⟩,⟨r,y⟩⟩ := h i j k hi hj hk
  rw [Int.mul_assoc] at u x y
  exact narrow s t r hm (Int.le_refl _) (Int.le_refl _) (Int.le_refl _) (by omega)

#print axioms additivity
end TaggedSplit
