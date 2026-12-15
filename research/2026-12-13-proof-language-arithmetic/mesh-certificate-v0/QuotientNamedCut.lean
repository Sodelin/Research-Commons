import JointTailTransfer
import CutHost
set_option autoImplicit false
namespace QuotientNamedCut
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Upper lower_cutoff lower_transfer)
open NamedGraph (Agree)
open JointTailTransfer (EventuallyIn paired)
open SignedOrderCore PairArithmetic
open WindowOscillation (InWindow)

private theorem move_upper {X Y : Family} {p : Value}
    (s : Supply X) (h : Below Y X) (a : Upper X p) : Upper Y p := by
  obtain ⟨k,t,n,f⟩ := a
  obtain ⟨m,g⟩ := h (2*k) (mulPos (positive 1) t)
  obtain ⟨x,w⟩ := s (n+m)
  exact ⟨2*k,mulPos (positive 1) t,m,fun y z =>
    (RelationalTail.split (f x (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_left
      (g y x z (lower_cutoff (Nat.le_add_left _ _) w))⟩

theorem same_cuts {X Y : Family} (sx : Supply X) (sy : Supply Y) (e : Agree X Y)
    (p : Value) :
    (RelationalTail.Lower X p ↔ RelationalTail.Lower Y p) ∧ (Upper X p ↔ Upper Y p) :=
  ⟨⟨lower_transfer sx e.1,lower_transfer sy e.2⟩,⟨move_upper sx e.2,move_upper sy e.1⟩⟩

theorem same_value {X Y : Family} (sx : Supply X) (sy : Supply Y)
    (cx : Cauchy X) (cy : Cauchy Y) (e : Agree X Y) :
    CutHost.Same (CutHost.value (CutShape.cut sx cx)) (CutHost.value (CutShape.cut sy cy)) :=
  same_cuts sx sy e

def reading {a b : Value} {X Y : Family} {n : Int} (cs ds : List Value)
    (hn : 0<n) (h : ∀ x, InWindow x a b → RationalProgram.Away n (FiniteHornerModulus.eval x ds))
    (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b)
    (sx : Supply X) (sy : Supply Y) (cx : Cauchy X) (cy : Cauchy Y) : CutHost.Point :=
  CutHost.value (CutShape.cut (JointTailTransfer.supply sx sy)
    (JointTailTransfer.quotient_cauchy cs ds hn h xw yw cx cy))

theorem invariant {a b : Value} {X Y U V : Family} {n : Int} (cs ds : List Value)
    (hn : 0<n) (h : ∀ x, InWindow x a b → RationalProgram.Away n (FiniteHornerModulus.eval x ds))
    (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b) (uw : EventuallyIn U a b) (vw : EventuallyIn V a b)
    (sx : Supply X) (sy : Supply Y) (su : Supply U) (sv : Supply V)
    (cx : Cauchy X) (cy : Cauchy Y) (cu : Cauchy U) (cv : Cauchy V)
    (xu : Agree X U) (yv : Agree Y V) :
    CutHost.Same (reading cs ds hn h xw yw sx sy cx cy) (reading cs ds hn h uw vw su sv cu cv) :=
  same_value (JointTailTransfer.supply sx sy) (JointTailTransfer.supply su sv)
    (JointTailTransfer.quotient_cauchy cs ds hn h xw yw cx cy)
    (JointTailTransfer.quotient_cauchy cs ds hn h uw vw cu cv)
    (JointTailTransfer.quotient cs ds hn h xw yw uw vw xu yv)

#print axioms same_cuts
#print axioms same_value
#print axioms reading
#print axioms invariant
end QuotientNamedCut
