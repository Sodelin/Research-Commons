import CertifiedCRTWitness
import SignedOrderCore
set_option autoImplicit false
namespace AdditivePrimeOwnership1115
open FreeProofAction.CertifiedCRT (Face JoinUnit face_delta)
open PairArithmetic (asc comm distribute distributeLeft inverse timesComm)

def Has (p a : Int) := Face p a 0

private theorem has_mul {p a : Int} (h : Has p a) (u : Int) : Has p (a*u) := by
  obtain ⟨x,X⟩ := h
  refine ⟨x*u,?_⟩
  rw [(comm 0 _).trans (Int.add_zero _)] at X ⊢
  rw [X]
  exact SignedOrderCore.slide _ _ _

theorem close_add {p a b : Int} (h : Has p a) (k : Has p b) : Has p (a+b) := by
  obtain ⟨x,X⟩ := h
  obtain ⟨y,Y⟩ := k
  refine ⟨x+y,?_⟩
  rw [(comm 0 _).trans (Int.add_zero _)] at X Y ⊢
  rw [X,Y,distribute]

theorem reveal_left {p a b c : Int} (e : a+b=c) (hc : Has p c) (hb : Has p b) : Has p a := by
  obtain ⟨x,X⟩ := hc
  obtain ⟨y,Y⟩ := hb
  rw [(comm 0 _).trans (Int.add_zero _)] at X Y
  refine ⟨x-y,?_⟩
  rw [(comm 0 _).trans (Int.add_zero _)]
  have z : a=c+(-b) := by rw [←e,asc,inverse,Int.add_zero]
  calc
    a=c+(-b) := z
    _=p*x+(-(p*y)) := by rw [X,Y]
    _=p*(x-y) := by rw [SignedOrderCore.timesSub,Int.sub_eq_add_neg]

theorem reveal_right {p a b c : Int} (e : a+b=c) (hc : Has p c) (ha : Has p a) : Has p b :=
  reveal_left ((comm b a).trans e) hc ha

private theorem unit_of_both {p a b : Int} (j : JoinUnit a b) (h : Has p a) (k : Has p b) :
    Has p 1 := j.balance ▸ close_add (has_mul h j.u) (has_mul k j.v)

inductive Owner (p a b c : Int) : Prop
  | left : Has p a → ¬Has p b → ¬Has p c → Owner p a b c
  | middle : ¬Has p a → Has p b → ¬Has p c → Owner p a b c
  | right : ¬Has p a → ¬Has p b → Has p c → Owner p a b c

/-- The support of a certified coprime sum is disjoint, even if the probe
    is not known prime. Only nonunit status and one Bezout witness matter. -/
theorem ownership {p a b c : Int} (e : a+b=c) (j : JoinUnit a b) (nu : ¬Has p 1) :
    (Has p a ∨ Has p b ∨ Has p c) ↔ Owner p a b c := by
  constructor
  · rintro (h|h|h)
    · have nb : ¬Has p b := fun k=>nu (unit_of_both j h k)
      exact .left h nb (fun k=>nb (reveal_right e k h))
    · have na : ¬Has p a := fun k=>nu (unit_of_both j k h)
      exact .middle na h (fun k=>na (reveal_left e k h))
    · have na : ¬Has p a := fun k=>nu (unit_of_both j k (reveal_right e h k))
      have nb : ¬Has p b := fun k=>nu (unit_of_both j (reveal_left e h k) k)
      exact .right na nb h
  · intro h
    cases h with
    | left x _ _ => exact .inl x
    | middle _ y _ => exact .inr (.inl y)
    | right _ _ z => exact .inr (.inr z)

open SignedOrderCore (weakStrict positive weak reflectPos scale noLt)

theorem nonunit_of_large {p : Int} (lp : 1<p) : ¬Has p 1 := by
  rintro ⟨u,U⟩
  rw [(comm 0 _).trans (Int.add_zero _)] at U
  have K := weakStrict (weak (positive 0)) lp
  have a : 0<p*u := U ▸ (positive 0)
  have b := scale K (show 1≤u from reflectPos K a)
  rw [timesComm p 1,Int.one_mul,←U] at b
  exact noLt b lp

theorem ownership_positive {p a b c : Int} (e : a+b=c) (j : JoinUnit a b) (lp : 1<p) :
    (Has p a ∨ Has p b ∨ Has p c) ↔ Owner p a b c :=
  ownership e j (nonunit_of_large lp)

theorem small_radical_fixture : Owner 2 1 8 9 ∧ Owner 3 1 8 9 := by
  have e : (1:Int)+8=9 := rfl
  have j : JoinUnit 1 8 := ⟨1,0,rfl⟩
  exact ⟨(ownership_positive e j (positive 0)).mp (.inr (.inl ⟨4,rfl⟩)),
    (ownership_positive e j (show (1:Int)<3 from positive 1)).mp (.inr (.inr ⟨3,rfl⟩))⟩

#print axioms nonunit_of_large
#print axioms ownership_positive
#print axioms small_radical_fixture
#print axioms close_add
#print axioms reveal_left
#print axioms reveal_right
#print axioms ownership
end AdditivePrimeOwnership1115
