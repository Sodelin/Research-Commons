import PairArithmetic
import ReciprocalCore
set_option autoImplicit false
namespace GradedReciprocal

-- Positive rational coefficient and integer degree. This monomial
-- fragment is not a construction of a field or of the ordinary reals.
structure Atom where
  num : Nat
  den : Nat
  numPos : 0<num
  denPos : 0<den
  deg : Int

def below (a b : Atom) : Prop :=
  b.deg < a.deg ∨ (a.deg=b.deg ∧ a.num*b.den < b.num*a.den)

def inverse (a : Atom) : Atom :=
  ⟨a.den,a.num,a.denPos,a.numPos,-a.deg⟩

def times (a b : Atom) : Atom :=
  ⟨a.num*b.num,a.den*b.den,Nat.mul_pos a.numPos b.numPos,
    Nat.mul_pos a.denPos b.denPos,a.deg+b.deg⟩

def Equivalent (a b : Atom) : Prop :=
  a.deg=b.deg ∧ a.num*b.den=b.num*a.den

def constant (n : Nat) : Atom := ⟨n.succ,1,Nat.zero_lt_succ _,Nat.zero_lt_succ _,0⟩
def small : Atom := ⟨1,1,Nat.zero_lt_succ _,Nat.zero_lt_succ _,1⟩

private theorem flipGrade {a b : Int} (h : a<b) : -b< -a := by
  change Int.NonNeg (-a-(-b+1))
  rw [Int.sub_eq_add_neg,PairArithmetic.flipSum,Int.neg_neg,←PairArithmetic.asc,
    PairArithmetic.comm (-a),PairArithmetic.asc,←PairArithmetic.flipSum]
  exact h

theorem flip {a b : Atom} (h : below a b) : below (inverse b) (inverse a) :=
  h.elim (fun hg => Or.inl (flipGrade hg))
    (fun he => Or.inr ⟨congrArg Int.neg he.1.symm,
      (Nat.mul_comm b.den a.num) ▸ (Nat.mul_comm a.den b.num) ▸ he.2⟩)

theorem twice_inverse (a : Atom) : inverse (inverse a)=a :=
  match a with
  | ⟨n,d,p,q,e⟩ => congrArg (fun k => Atom.mk n d p q k) (Int.neg_neg e)

theorem reverse_iff {a b : Atom} : below a (inverse b) ↔ below b (inverse a) :=
  ⟨fun h => Eq.mp (congrArg (fun t => below t (inverse a)) (twice_inverse b)) (flip h),
   fun h => Eq.mp (congrArg (fun t => below t (inverse b)) (twice_inverse a)) (flip h)⟩

theorem all_probes (a : Atom) :
    (∀ n, below a (inverse (constant n))) ↔ (∀ n, below (constant n) (inverse a)) :=
  ReciprocalCore.transfer below inverse constant a (fun _ => reverse_iff)

theorem inverse_one (a : Atom) : Equivalent (times a (inverse a)) (constant 0) :=
  ⟨PairArithmetic.inverse a.deg,
    (Nat.mul_one (a.num*a.den)).trans ((Nat.mul_comm a.num a.den).trans (Nat.one_mul _).symm)⟩

theorem below_every_reciprocal (n : Nat) : below small (inverse (constant n)) :=
  Or.inl (show (0:Int)<1 from by decide)

theorem above_every_finite (n : Nat) : below (constant n) (inverse small) :=
  Or.inl (show (-1:Int)<0 from by decide)

theorem separates_degree_zero (v : Atom) (h : v.deg=0) :
    below small v ∧ below v (inverse small) := by
  exact ⟨Or.inl (h.symm ▸ (show (0:Int)<1 from by decide)),
         Or.inl (h.symm ▸ (show (-1:Int)<0 from by decide))⟩

#print axioms separates_degree_zero
#print axioms flip
#print axioms all_probes
#print axioms inverse_one
#print axioms below_every_reciprocal
#print axioms above_every_finite
end GradedReciprocal
