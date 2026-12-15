import SpikeWaveTotal
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CutAudit (lt)
open SignedOrderCore PairArithmetic

def fifth : Value := ⟨1,5,positive 4⟩

theorem fifth_room (p : Value) : ∃ n, 6*p.d < scale4 (n+1) := by
  let q : Value := ⟨1,3*p.d,mulPos (positive 2) p.pos⟩
  obtain ⟨n,e⟩ := denominator_room q
  change 2*(3*p.d) < scale4 (n+1) at e
  rw [←slide] at e
  exact ⟨n,e⟩

theorem fifth_lower (p : Value) (n : Nat) (h : lt p fifth)
    (room : 6*p.d < scale4 (n+1)) :
    lt p (stockValue (signedStock (n+1)+ -1) n) := by
  let D := scale4 (n+1)
  let S := signedStock (n+1)
  have o : 0<D := (unitMass n).pos
  have t : D ≤ 5*(S+ -1)+6 := by
    have s : 5*S+polarity (n+1)=D := signed_telescope _
    rw [←s,distribute,asc]
    apply orderJoin (refl _)
    unfold polarity
    cases even (n+1) <;> decide
  change p.v*5 < 1*p.d at h
  rw [timesComm p.v 5,Int.one_mul] at h
  have v := rightScale o (show 5*p.v+1 ≤ p.d from h)
  rw [distributeLeft,Int.one_mul,timesComm p.d D] at v
  have w := rightScale p.pos t
  rw [distributeLeft] at w
  change p.v*D < (S+ -1)*p.d
  apply ltUnscale (positive 4)
  rw [←slide,←slide]
  have b := tri (orderJoin (refl ((5*p.v)*D)) (show 6*p.d+1 ≤ D from room)) (tri v w)
  rw [comm (6*p.d) 1, ←asc] at b
  have z := orderJoin b (refl (-(6*p.d)))
  rw [asc,inverse,Int.add_zero,asc,inverse,Int.add_zero] at z
  exact z

theorem fifth_upper (p : Value) (n : Nat) (h : lt fifth p)
    (room : 6*p.d < scale4 (n+1)) :
    lt (stockValue (signedStock (n+1)+1) n) p := by
  let D := scale4 (n+1)
  let S := signedStock (n+1)
  have o : 0<D := (unitMass n).pos
  have t : 5*(S+1) ≤ D+6 := by
    have s : 5*S+polarity (n+1)=D := signed_telescope _
    rw [←s,distribute,asc]
    apply orderJoin (refl _)
    unfold polarity
    cases even (n+1) <;> decide
  change 1*p.d < p.v*5 at h
  rw [timesComm p.v 5,Int.one_mul] at h
  have v := rightScale o (show p.d+1 ≤ 5*p.v from h)
  rw [distributeLeft,Int.one_mul,timesComm p.d D] at v
  have w := rightScale p.pos t
  rw [distributeLeft] at w
  change (S+1)*p.d < p.v*D
  apply ltUnscale (positive 4)
  rw [←slide,←slide]
  apply weakStrict w
  change D*p.d + 6*p.d + 1 ≤ (5*p.v)*D
  rw [asc]
  exact tri (orderJoin (refl _) (show 6*p.d+1 ≤ D from room)) v

theorem fifth_join (a b : Int) (n : Nat) :
    CutHost.Same (plusPoint (rat (stockValue a n)) (rat (stockValue b n)))
      (rat (stockValue (b+a) n)) := by
  refine via (ratPlus _ _) (stock_rat ?_)
  let D := scale4 (n+1)
  change (a*D+b*D)*D=(b+a)*(D*D)
  rw [←distributeLeft,comm a b,slide]

#print axioms fifth_join
#print axioms fifth_lower
#print axioms fifth_upper
#print axioms fifth_room
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
