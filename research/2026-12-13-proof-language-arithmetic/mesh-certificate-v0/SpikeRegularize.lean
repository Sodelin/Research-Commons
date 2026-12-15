import SpikeAdjoin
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


variable {P Q : Point → Prop}


-- Only fill locally convergent holes; a value witnessing mere
-- incident-cell adherence is not added by this rule.
def regularize (F : Data) (a b : Value) : Data :=
  fun T Z => F T Z ∨ (Inside a b T ∧ LimitAt F a b T Z)

def admits (F : Data) (a b : Value) (T : Point) :=
  (∃ Z, F T Z) ∨ Small F a b T

def Fit (F J : Data) (a b : Value) :=
  ∀ p q, lt a p → lt p q → lt q b → ∃ T : Point,
    T.L p ∧ T.U q ∧ admits F a b T ∧ admits J a b T

theorem eligible (s : Supply (ordinary F (rat a) (rat b))) (t : Inside a b T) :
    admits F a b T ↔ ∃ Z, regularize F a b T Z := by
  constructor
  · rintro (⟨Z,z⟩|h)
    · exact ⟨Z,.inl z⟩
    exact ⟨_,.inr ⟨t,converges (active s t) h⟩⟩
  rintro ⟨Z,z|⟨_,h⟩⟩
  · exact .inl ⟨Z,z⟩
  exact .inr (small_of_limit h)

theorem fit_iff (f : Supply (ordinary F (rat a) (rat b)))
    (g : Supply (ordinary J (rat a) (rat b))) :
    Fit F J a b ↔ Common (regularize F a b) (regularize J a b) (rat a) (rat b) := by
  constructor
  · intro h p q l d r
    obtain ⟨T,x,y,u,v⟩ := h p q l d r
    have t := bounded_tag l x y r
    exact ⟨T,x,y,(eligible f t).mp u,(eligible g t).mp v⟩
  intro h p q l d r
  obtain ⟨T,x,y,u,v⟩ := h p q l d r
  have t := bounded_tag l x y r
  exact ⟨T,x,y,(eligible f t).mpr u,(eligible g t).mpr v⟩

theorem reg_ready (f : Ready (ordinary F (rat a) (rat b))) :
    Ready (ordinary (regularize F a b) (rat a) (rat b)) := by
  have u : Levels F (regularize F a b) := fun _ h => ⟨_,no_sources (fun _ _ t => .inl t) h⟩
  have v : Levels (regularize F a b) (hull F a b) :=
    fun _ h => ⟨_,no_sources (fun _ _ t => t.elim (fun i => .inl i) (fun z => fill f.1 z.1 z.2)) h⟩
  have e : Span a b (rat a) (rat b) :=
    ⟨fun _ x => x,CutHost.embed.mpr (Path.window f.1),fun _ x => x⟩
  exact (transfer v (Path.supplies u f.1) (hull_cauchy e f.2)).1

theorem reg_signed (f : Ready (ordinary F (rat a) (rat b)))
    (x : Inside a b X) (y : Inside a b Y) :
    Ready (signed F a b X Y) ∧ Ready (signed (regularize F a b) a b X Y) ∧
    Agree (signed F a b X Y) (signed (regularize F a b) a b X Y) ∧
    ∀ p, (Lower (signed F a b X Y) p ↔ Lower (signed (regularize F a b) a b X Y) p) ∧
         (Upper (signed F a b X Y) p ↔ Upper (signed (regularize F a b) a b X Y) p) :=
  Path.transfer (fun _ h => ⟨_,no_sources (fun _ _ t => .inl t) h⟩) f.1 (reg_ready f).2 x y

def regSum (F J : Data) (a b : Value) :=
  superpose (regularize F a b) (regularize J a b)

theorem criterion (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary J (rat a) (rat b))) :
    Fit F J a b ↔ Ready (ordinary (regSum F J a b) (rat a) (rat b)) := by
  apply (fit_iff f.1 g.1).trans
  apply Iff.trans _ (sharp (reg_ready f).2 (reg_ready g).2).symm
  exact ⟨fun h => ⟨CutHost.embed.mpr (Path.window f.1),h⟩,And.right⟩

theorem regular_sum (f : Ready (ordinary F (rat a) (rat b)))
    (g : Ready (ordinary J (rat a) (rat b))) (h : Fit F J a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Ready (signed (regSum F J a b) a b X Y) ∧
    PlusCuts (signed F a b X Y) (signed J a b X Y) (signed (regSum F J a b) a b X Y) := by
  obtain ⟨_,_,w,_,t⟩ := signed_linear (Path.window f.1) ((fit_iff f.1 g.1).mp h)
    (reg_ready f).2 (reg_ready g).2 x y
  exact ⟨w,switch_plus t (reg_signed f x y).2.2.2 (reg_signed g x y).2.2.2⟩

#print axioms eligible
#print axioms fit_iff
#print axioms reg_ready
#print axioms reg_signed
#print axioms criterion
#print axioms regular_sum
end Spike.Stack
