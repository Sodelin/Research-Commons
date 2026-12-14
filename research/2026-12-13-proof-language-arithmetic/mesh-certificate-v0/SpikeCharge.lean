import SpikeCount
set_option autoImplicit false
namespace Spike
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}


variable {i o : Int} {f g : Nat → Int}
variable {D : Plan} {c : Int}
private theorem symV (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone {z : Value} (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem transV {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {z : Value} {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply transV (monotone x q)
  rw [symV x r,symV y r]
  exact monotone r h


private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,symV b c,assoc c,←assoc]


private theorem scaleLe (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q


def Pad (u v r : Value) := le u (add v r) ∧ le v (add u r)

theorem inflate (h : Pad u v r) (g : le r p) : Pad u v p :=
  ⟨trans h.1 (monotone _ g),trans h.2 (monotone _ g)⟩

theorem combine (h : Pad u v p) (g : Pad x y q) :
    Pad (add u x) (add v y) (add p q) := by
  have l := both h.1 g.1
  have r := both h.2 g.2
  rw [exchange] at l r
  exact ⟨l,r⟩

def amp (D : Plan) (i : Int) : Value := ⟨i,D.d,D.pos⟩
def fee (D : Plan) (i : Int) (hk : 0<k) : Value := ⟨i,k*D.d,mulPos hk D.pos⟩

theorem charge (hk : 0<k) (hi : 0≤i) (fine : ¬Sep k x y) :
    le (area x y (amp D i)) (fee D i hk) := by
  have e := order (fun z => fine (weak z))
  change k * delta y x ≤ x.d * y.d at e
  dsimp only [le,area,amp,fee]
  by_cases p : 0<i
  · have t := scale (mulPos p D.pos) e
    simp only [slide,switch,timesComm] at t ⊢
    exact t
  rw [anti (order p) hi,timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]
  exact refl _

def budget (D : Plan) (i : Int) (hk : 0<k) (hj : 0<j) (x y : Value) :=
  add (area x y (unit hj)) (fee D i hk)

theorem cell (hk : 0<k) (hj : 0<j) (hi : 0≤i) (xy : le x y)
    (fine : ¬Sep k x y) (h : Pad v w (add (unit hj) (amp D i))) :
    Pad (area x y v) (area x y w) (budget D i hk hj x y) := by
  apply inflate (r:=area x y (add (unit hj) (amp D i)))
  · exact ⟨carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe xy h.1),
      carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe xy h.2)⟩
  exact trans (asle (GaugeLedger.linear _ _ _ _)) (monotone _ (charge hk hi fine))

theorem append (hk : 0<k) (hj : 0<j) (h : Pad v w (budget D i hk hj x y))
    (g : Pad p q (budget D o hk hj y z)) :
    Pad (add v p) (add w q) (budget D (i+o) hk hj x z) := by
  apply inflate (combine h g)
  unfold budget
  rw [exchange]
  apply asle
  apply carryAdd (GaugeLedger.telescope _ _ _ _)
  dsimp only [Same,add,AdjacentSplice.plus,fee]
  rw [distributeLeft,distributeLeft]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

theorem expand (hk : 0<k) (hj : 0<j) (e : i≤o) :
    le (budget D i hk hj x y) (budget D o hk hj x y) :=
  monotone _ (rightScale (mulPos hk D.pos) e)

#print axioms combine
#print axioms charge
#print axioms cell
#print axioms append
#print axioms expand
end Spike
