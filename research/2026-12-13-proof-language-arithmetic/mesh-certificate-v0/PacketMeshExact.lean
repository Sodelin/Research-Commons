import QuotientRuleProgram
import FreeSeam
set_option autoImplicit false
namespace PacketMeshExact
open ModulusZone (Value)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open WindowPacket (Packet)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same delta same_trans)
open FreeSeam (Block)
open MovingWindow (Near atom)
open MixedMesh (Read)
open StepMesh (Grid ordered)
open EndpointMotion (add)
open OrientedCut (neg)
open RelationalTail (Sep)
open GaugeLedger (unit)
variable {a b x y z v w l u : Value} {j k : Int}
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩
  
private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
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

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h


private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]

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

private theorem error (p : 0<j) (g : ¬Sep j l u) : le u (add l (unit p)) := by
  have h := order (fun e => g (weak e))
  unfold le
  dsimp only [add,AdjacentSplice.plus,unit]
  rw [timesSub] at h
  have e := orderJoin h (refl (j*(l.v*u.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,switch] at e ⊢
  rw [comm]
  exact e

def increment (p : Packet a b) (x y : Value) := add (p.val y) (neg (p.val x))

theorem splice (p : Packet a b) (x y z : Value) :
    Same (add (increment p x y) (increment p y z)) (increment p x z) := by
  unfold increment
  rw [sym (p.val y) (neg (p.val x)),exchange,sym (neg (p.val x)) (p.val z),←assoc,
    sym (add (p.val z) (neg (p.val x))) (p.val y)]
  exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel _ _

theorem allowance (p : Packet a b) {e : Int} (he : 0<e) {j : Int} (hj : 0<j)
    (m : WindowPacket.Mod p.sec a b j e) {k : Int} (ek : e≤k)
    {g : Grid k x y} (r : Read (WindowPacket.G p) a b g v)
    (ax : le a x) (yb : le y b) :
    le v (add (increment p x y) (area x y (unit hj))) ∧
    le (increment p x y) (add v (area x y (unit hj))) := by
  induction r with
  | @leaf x y v ord fine tag =>
    obtain ⟨t,atp,tb,read,near⟩ := tag
    have X : InWindow x a b := ⟨ax,trans ord yb⟩
    have Y : InWindow y a b := ⟨trans ax ord,yb⟩
    have T : InWindow t a b := ⟨atp,tb⟩
    have e := m x y t t X Y T T
      (FiniteModulusSum.monotone he ek (near x (refl _) ord))
      (FiniteModulusSum.monotone he ek (near y ord (refl _)))
    have near' : Near j (p.sec x y) v :=
      ⟨fun q => e.1 (GaugeReplay.carrySep rfl read.symm q),
       fun q => e.2 (GaugeReplay.carrySep read.symm rfl q)⟩
    have r₁ := scaleLe ord (error hj near'.1)
    have r₂ := scaleLe ord (error hj near'.2)
    have s := p.change x y X Y
    have eq := GaugeLedger.linear x y (p.sec x y) (unit hj)
    have er := GaugeReplay.carryAdd s (show Same (area x y (unit hj)) _ from rfl)
    have eq' := GaugeLedger.linear x y v (unit hj)
    exact ⟨GaugeReplay.carryLe rfl (same_trans eq er) r₁,GaugeReplay.carryLe s eq' r₂⟩
  | @join x y z l u i g f t left right =>
    have L := left ax (trans (ordered g) yb)
    have R := right (trans ax (ordered i)) yb
    have E := GaugeLedger.telescope x y z (unit hj)
    have H := splice p x y z
    have B := both L.1 R.1
    have C := both L.2 R.2
    rw [exchange] at B C
    exact ⟨GaugeReplay.carryLe rfl (GaugeReplay.carryAdd H E) B,
      GaugeReplay.carryLe H (GaugeReplay.carryAdd rfl E) C⟩

theorem width_budget {M t : Int} (ht : 0<t)
    (bx : FiniteIntervalBounds.Bounded M x) (by' : FiniteIntervalBounds.Bounded M y) :
    t*delta y x < (t*(M+M)+1)*(y.d*x.d) := by
  dsimp only [FiniteIntervalBounds.Bounded,le,atom] at bx by'
  have l := rightScale y.pos bx.1
  have u := rightScale x.pos by'.2
  rw [timesComm x.v 1,Int.one_mul,slide,RationalProgram.nt] at l
  rw [timesComm y.v 1,Int.one_mul,slide,timesComm y.d x.d] at u
  have v := orderJoin u (negOrder l)
  rw [Int.neg_neg,←distributeLeft,←Int.sub_eq_add_neg] at v
  rw [timesComm x.d y.d] at v
  have S := scale ht v
  rw [←slide] at S
  apply weakStrict S
  rw [distributeLeft,Int.one_mul]
  exact (gap _ _).mpr (by
    rw [Int.sub_eq_add_neg,comm _ (y.d*x.d),asc,inverse,Int.add_zero]
    exact mulPos y.pos x.pos)

theorem uniform (p : Packet a b) (t : Int) (ht : 0<t) :
    ∃ e : Int, 0<e ∧ ∀ k, e≤k → ∀ x y v, le a x → le y b →
      Block (WindowPacket.G p) a b k x y v → Near t v (increment p x y) := by
  obtain ⟨M,hm,bnd⟩ := CubicTiltFTC.major a b
  let j := t*(M+M)+1
  have hj : 0<j := tri (mulPos ht (tri hm (FiniteModulusSum.int_sum M M hm hm).1))
    (weak (show t*(M+M)<j from refl _))
  obtain ⟨m,modulus⟩ := p.modulus j hj
  refine ⟨_,positive m,?_⟩
  rintro k h x y v ax yb ⟨g,r⟩
  have xy := ordered g
  have f := allowance p (positive m) hj modulus h r ax yb
  have big := width_budget ht (bnd x ⟨ax,trans xy yb⟩) (bnd y ⟨trans ax xy,yb⟩)
  exact ⟨GaugeLedger.small ht hj big f.2,GaugeLedger.small ht hj big f.1⟩

#print axioms splice
#print axioms allowance
#print axioms width_budget
#print axioms uniform
end PacketMeshExact
