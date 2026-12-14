import SpikeFill
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)

-- Every rational slit merely needs one shared completable site.
-- At that site either relation may already have a sample. Neither
-- integrability nor continuity of a selected sum is assumed.
def Sites (F J : Data) (a b : Value) :=
  ∀ p q, lt a p → lt p q → lt q b → ∃ T : Point, T.L p ∧ T.U q ∧
    (∃ Z, F T Z ∨ LimitAt F a b T Z) ∧ (∃ W, J T W ∨ LimitAt J a b T W)

def extensionSum (F J : Data) (a b : Value) :=
  superpose (hull F a b) (hull J a b)

theorem bounded_tag (l : lt a p) (t : T.L p) (u : T.U q) (r : lt q b) : Inside a b T :=
  ⟨fun _ h => CutAudit.down T.core (weak (TubePatch.smaller h (weak l))) t,
    fun _ h => CutAudit.up T.core (weak (TubePatch.smaller r (weak h))) u⟩

theorem bridge (f : Supply (ordinary F (rat a) (rat b))) (g : Supply (ordinary J (rat a) (rat b)))
    (s : Sites F J a b) : Common (hull F a b) (hull J a b) (rat a) (rat b) := by
  intro p q l h r
  obtain ⟨T,t,u,⟨Z,z⟩,⟨W,w⟩⟩ := s p q l h r
  have i := bounded_tag l t u r
  exact ⟨T,t,u,⟨Z,z.elim (fun j => .inl j) (fill f i)⟩,W,w.elim (fun j => .inl j) (fill g i)⟩

theorem one_sided (f : Supply (ordinary F (rat a) (rat b)))
    (c : ∀ T Z, Inside a b T → F T Z → ∃ W, LimitAt J a b T W) : Sites F J a b := by
  intro p q l h r
  obtain ⟨T,Z,t,u,z⟩ := Path.interior_tag f l h r
  obtain ⟨W,w⟩ := c T Z (bounded_tag l t u r) z
  exact ⟨T,t,u,⟨Z,.inl z⟩,W,.inr w⟩

theorem switch_plus {P Q : Family} (t : PlusCuts P Q W)
    (l : ∀ p, (Lower L p ↔ Lower P p) ∧ (Upper L p ↔ Upper P p))
    (r : ∀ p, (Lower R p ↔ Lower Q p) ∧ (Upper R p ↔ Upper Q p)) :
    PlusCuts L R W := by
  intro p
  constructor
  · apply (t p).1.trans
    constructor <;> rintro ⟨x,y,g,h,d⟩
    · exact ⟨x,y,(l _).1.mpr g,(r _).1.mpr h,d⟩
    exact ⟨x,y,(l _).1.mp g,(r _).1.mp h,d⟩
  apply (t p).2.trans
  constructor <;> rintro ⟨x,y,g,h,d⟩
  · exact ⟨x,y,(l _).2.mpr g,(r _).2.mpr h,d⟩
  exact ⟨x,y,(l _).2.mp g,(r _).2.mp h,d⟩

theorem repaired (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary J (rat a) (rat b))) (s : Sites F J a b) :
    Ready (ordinary (extensionSum F J a b) (rat a) (rat b)) ∧
    ∀ X Y, Inside a b X → Inside a b Y →
    Ready (signed (extensionSum F J a b) a b X Y) ∧
    PlusCuts (signed F a b X Y) (signed J a b X Y)
      (signed (extensionSum F J a b) a b X Y) := by
  have ab := Path.window f.1
  have e : Span a b (rat a) (rat b) := ⟨fun _ i => i,CutHost.embed.mpr ab,fun _ i => i⟩
  have c := bridge f.1 g.1 s
  have u := hull_cauchy e f.2
  have v := hull_cauchy e g.2
  refine ⟨(sharp u v).mpr ⟨e.2.1,c⟩,?_⟩
  intro X Y x y
  obtain ⟨_,_,w,_,t⟩ := signed_linear ab c u v x y
  exact ⟨w,switch_plus t (residual f x y).2.2.2 (residual g x y).2.2.2⟩

#print axioms bounded_tag
#print axioms bridge
#print axioms one_sided
#print axioms switch_plus
#print axioms repaired
end Spike.Stack
