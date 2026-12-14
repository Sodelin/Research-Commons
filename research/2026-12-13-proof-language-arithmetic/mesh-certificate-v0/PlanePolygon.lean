import PlaneCheck
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul)
open SegmentFTC (along diffV carry)
open SegmentMesh (coord)
open PolygonMesh (Path Smooth)
open PrimitiveChord (Receipt gapV)
open RationalAnchor (At)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryAdd)
open MovingWindow (atom)
variable {a b : Value} {z w : Vector} {s : Int} {P : Path a b z w}

-- A seam may change all coordinate stocks.
theorem recode (d : Safe s z) (e : Safe s w) (g : EqV z w) :
    EqV (H s z) (H s w) := by
  have r : EqV (inv s z) (inv s w) :=
    PlanarAlgebra.unique d (inverse d)
      (chain (scaleL s _ (subEq (eq PlanarAlgebra.one) g)) (inverse e))
  have m := chain (scaleL s z g) (carry s w g)
  have u : EqV (cube s z) (cube s w) := chain (scaleL s _ g) (carry s w m)
  exact join (carry s third u) (carry s three r)

private theorem projected (d : Safe s z) (e : Safe s w) (g : EqV z w) (i : Bool) :
    Same (prim s i z) (prim s i w) := by
  cases i
  · exact (recode d e g).2
  exact (recode d e g).1

def Valid (s : Int) : {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | a,b,_,_,.edge _ F p v => F=field s ∧ Clear s p v a b
  | _,_,_,_,.join P Q _ => Valid s P ∧ Valid s Q

-- The guard and the choice of integrand are deliberately separate.
def Uses (s : Int) : {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | _,_,_,_,.edge _ F _ _ => F=field s
  | _,_,_,_,.join P Q _ => Uses s P ∧ Uses s Q

def passes : {a b : Value} → {z w : Vector} → Path a b z w → Bool
  | a,b,_,_,.edge _ _ p v => check p v a b
  | _,_,_,_,.join P Q _ => passes P && passes Q

private theorem both {a b : Bool} : (a && b)=true ↔ a=true ∧ b=true := by
  constructor
  · cases a <;> cases b <;> intro h
    · contradiction
    · contradiction
    · contradiction
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem passes_iff (u : Uses (-1) P) : passes P=true ↔ Valid (-1) P := by
  induction P with
  | edge ab F p v =>
    constructor
    · intro h
      have g := (check_iff p v (weak ab)).mp h
      obtain ⟨_,hp,hd⟩ := (clearance_iff p v (weak ab)).mp g
      exact ⟨u,distance p v hp hd⟩
    exact fun h => (check_iff p v (weak ab)).mpr h.2.1
  | join P Q e l r =>
    constructor
    · intro h
      have k := both.mp h
      exact ⟨(l u.1).mp k.1,(r u.2).mp k.2⟩
    intro h
    exact both.mpr ⟨(l u.1).mpr h.1,(r u.2).mpr h.2⟩

theorem compile (d : Valid s P) (i : Bool) :
    Safe s z ∧ Safe s w ∧ Smooth P ∧ Receipt s i (prim s i) P := by
  induction P with
  | edge ab F p v =>
    obtain ⟨rfl,h⟩ := d
    exact ⟨h.1 _ ⟨refl _,weak ab⟩,h.1 _ ⟨weak ab,refl _⟩,smooth ab h,remainder h i⟩
  | join P Q e l r =>
    obtain ⟨a,b,hp,rp⟩ := l d.1
    obtain ⟨c,f,hq,rq⟩ := r d.2
    exact ⟨a,f,⟨hp,hq⟩,rp,rq,projected b c e i⟩

theorem polygon (d : Valid s P) (i : Bool) :
    At (PolygonChord.sums s i P) (coord i (diffV (H s w) (H s z))) := by
  obtain ⟨_,_,hp,rp⟩ := compile d i
  have t := PrimitiveChord.smooth rp hp
  cases i <;> exact t

theorem closed (d : Valid s P) (e : EqV z w) (i : Bool) :
    At (PolygonChord.sums s i P) (atom 0) := by
  obtain ⟨hz,hw,hp,rp⟩ := compile d i
  have equ := projected hz hw e i
  have zeroGap {x y : Value} (h : Same x y) : Same (add y (neg x)) (atom 0) := by
    apply same_trans (carryAdd (show Same y x from h.symm) (y:=neg x) (b:=neg x) rfl)
    dsimp only [Same,atom,add,AdjacentSplice.plus,OrientedCut.neg]
    rw [timesComm (-x.v),timesNeg,timesComm x.d x.v,PairArithmetic.inverse,zeroTimes,zeroTimes]
  have g := zeroGap equ
  intro p
  have t := PrimitiveChord.smooth rp hp p
  constructor
  · exact t.1.trans ⟨fun h => GaugeReplay.carryLt rfl g h,fun h => GaugeReplay.carryLt rfl g.symm h⟩
  exact t.2.trans ⟨fun h => GaugeReplay.carryLt g rfl h,fun h => GaugeReplay.carryLt g.symm rfl h⟩


theorem closed_checked (u : Uses (-1) P) (ok : passes P=true) (e : EqV z w) (i : Bool) :
    At (PolygonChord.sums (-1) i P) (atom 0) :=
  closed ((passes_iff u).mp ok) e i

#print axioms recode
#print axioms passes_iff
#print axioms compile
#print axioms polygon
#print axioms closed
#print axioms closed_checked
end PlaneTaylor
