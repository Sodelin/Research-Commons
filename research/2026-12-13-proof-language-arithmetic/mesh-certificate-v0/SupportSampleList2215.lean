import SupportEndpointFast2210
set_option autoImplicit false
namespace CoefficientPole.SupportSampleList2215
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read)
open PolynomialDecisionNamed2200 (NamedRoot)
open PoleFixture (In)
open WindowSlope (le)

abbrev points (a b : Value) := List {x : Value // In a b x}
def paired (u v : Int) : Prop := (u≤0 ∧ 0≤v) ∨ (0≤u ∧ v≤0)

instance pairedDecidable (u v : Int) : Decidable (paired u v) := by
  unfold paired
  infer_instance

theorem fromAnchor {p : Row} (B : Basis p.num) (a b : Value) (O : le a b)
    (x : Value) (X : In a b x) (P : paired (read (support B) a).v (read (support B) x).v) :
    NamedRoot p a b := by
  let f := MasonGridRoot.supportForm (p:=p) B
  have S : RationalProgram.Safe a x f := MasonGridRoot.supportSafe B a x
  have L := RawEndpointFast2205.sides (MasonGridRoot.supportRecode (p:=p) B a)
  have R := RawEndpointFast2205.sides (MasonGridRoot.supportRecode (p:=p) B x)
  have W : MasonGridRoot.BoundedRoot a x (RationalProgram.eval f) := by
    rcases P with P|P
    · exact MasonGridRoot.increasing S X.1 (L.1.mpr P.1) (R.2.mpr P.2)
    · exact MasonGridRoot.decreasing S X.1 (L.2.mpr P.1) (R.1.mpr P.2)
  obtain ⟨F,C,I,Z⟩ := W
  have T := MasonGridRoot.recodeZero (MasonGridRoot.supportRecode (p:=p) B) Z
  have I' : ∀ t, RelationalTail.Late F 0 t → In a b t :=
    fun t J => ⟨(I t J).1,Spike.Stack.transV (I t J).2 X.2⟩
  exact BernsteinBracketNamed2200.constructive p O
    ⟨F,C,I',(MasonRepresentedZero.sameCut B ⟨0,I'⟩).mp T⟩

def first {a b : Value} (test : Value → Bool) : points a b → Option {x : Value // In a b x}
  | [] => none
  | x::xs => if test x.val then some x else first test xs

theorem first_sound {a b : Value} (test : Value → Bool) (xs : points a b)
    (r : {x : Value // In a b x}) (H : first test xs=some r) : test r.val=true := by
  induction xs with
  | nil => cases H
  | cons x xs ih =>
    cases E : test x.val
    · exact ih (by simpa [first,E] using H)
    · have J : x=r := by simpa [first,E] using H
      rw [←J]
      exact E

theorem first_none {a b : Value} (test : Value → Bool) (xs : points a b) :
    first test xs=none ↔ ∀ (x : {x : Value // In a b x}), x ∈ xs → test x.val=false := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    cases E : test x.val <;> simp [first,E,List.forall_mem_cons,ih]

def run {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) (xs : points a b) :
    Option { x : Value // In a b x ∧ NamedRoot p a b } :=
  let s := read (support B) a
  let test := fun x => decide (paired s.v (read (support B) x).v)
  match H : first test xs with
  | none => none
  | some x =>
    some ⟨x.val,x.property,fromAnchor B a b O x.val x.property
      (of_decide_eq_true (first_sound test xs x H))⟩

#print axioms fromAnchor
#print axioms first_none
#print axioms run
end CoefficientPole.SupportSampleList2215
