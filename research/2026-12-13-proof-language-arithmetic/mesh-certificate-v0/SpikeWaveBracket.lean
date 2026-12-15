import SpikeWaveTail
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open ModulusZone (Value)
open CutHost (rat)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)

def third : Value := ⟨1,3,positive 2⟩

theorem denominator_room (p : Value) : ∃ n, 2*p.d < scale4 (n+1) := by
  let q : Value := ⟨1,2*p.d,mulPos (positive 1) p.pos⟩
  have t : lt (atom 0) q := by
    change 0*(2*p.d) < 1*1
    rw [zeroTimes,Int.one_mul]
    exact positive 0
  obtain ⟨n,z⟩ := dyadic_cofinal (rat q) (CutHost.embed.mpr t)
  have lt' := CutHost.embed.mp (CutHost.trans (dyadic_decrease n) z)
  change 1*(2*p.d) < 1*dyadicDen (n+1) at lt'
  rw [Int.one_mul,Int.one_mul] at lt'
  have b := scale (val (n+1)).pos (show 1≤dyadicDen (n+1) from (val (n+1)).pos)
  change dyadicDen (n+1)*1 ≤ dyadicDen (n+1)*dyadicDen (n+1) at b
  rw [timesComm (dyadicDen (n+1)) 1,Int.one_mul,←scale_square] at b
  exact ⟨n,tri lt' b⟩

private theorem trim {a b c : Int} (h : a+c ≤ b+c) : a≤b := by
  have g := orderJoin h (refl (-c))
  rw [asc,inverse,Int.add_zero,asc,inverse,Int.add_zero] at g
  exact g

theorem head_above (p : Value) (n : Nat) (h : lt p third)
    (room : 2*p.d < scale4 (n+1)) :
    lt p ⟨magnitudeStock (n+1),scale4 (n+1),(unitMass n).pos⟩ := by
  let D := scale4 (n+1)
  let S := magnitudeStock (n+1)
  have o : 0<D := (unitMass n).pos
  have z : 3*S+1=D := magnitude_telescope _
  have u : 3*p.v < p.d := by
    change p.v*3 < 1*p.d at h
    rw [timesComm p.v 3,Int.one_mul] at h
    exact h
  have v := rightScale o (show 3*p.v + 1 ≤ p.d from u)
  rw [distributeLeft,Int.one_mul] at v
  change p.v*D < S*p.d
  apply ltUnscale (positive 2)
  rw [←slide,←slide]
  have s := congrArg (fun j : Int => j*p.d) z
  change (3*S+1)*p.d = D*p.d at s
  rw [distributeLeft,Int.one_mul] at s
  rw [timesComm D p.d] at s
  change 2*p.d < D at room
  change (3*p.v)*D < (3*S)*p.d
  have pd : p.d ≤ 2*p.d := by
    have e := rightScale p.pos (show (1:Int)≤2 by decide)
    rw [Int.one_mul] at e
    exact e
  have far : p.d+1≤D := weakStrict pd room
  have b := tri (orderJoin (refl ((3*p.v)*D)) far) v
  rw [←s,comm p.d 1,←asc] at b
  exact trim b

theorem head_plus_tail_below (p : Value) (n : Nat) (h : lt third p)
    (room : 2*p.d < scale4 (n+1)) :
    lt ⟨magnitudeStock (n+1)+1,scale4 (n+1),(unitMass n).pos⟩ p := by
  let D := scale4 (n+1)
  let S := magnitudeStock (n+1)
  have o : 0<D := (unitMass n).pos
  have z : 3*S+1=D := magnitude_telescope _
  have u : p.d < 3*p.v := by
    change 1*p.d < p.v*3 at h
    rw [timesComm p.v 3,Int.one_mul] at h
    exact h
  have v := rightScale o (show p.d + 1 ≤ 3*p.v from u)
  rw [distributeLeft,Int.one_mul] at v
  change (S+1)*p.d < p.v*D
  apply ltUnscale (positive 2)
  rw [←slide,←slide]
  change (3*(S+1))*p.d < (3*p.v)*D
  rw [distribute,timesComm 3 1,Int.one_mul,distributeLeft]
  have s := congrArg (fun j : Int => j*p.d) z
  change (3*S+1)*p.d = D*p.d at s
  rw [distributeLeft,Int.one_mul] at s
  rw [timesComm D p.d] at s
  change 2*p.d < D at room
  have d : 3*p.d = p.d+2*p.d := by
    change (1+2)*p.d = _
    rw [distributeLeft,Int.one_mul]
  change ((3*S)*p.d + 3*p.d)+1 ≤ (3*p.v)*D
  rw [d,←asc,asc]
  rw [←s] at v
  exact tri (orderJoin (refl _) (show 2*p.d+1≤D from room)) v

#print axioms denominator_room
#print axioms head_above
#print axioms head_plus_tail_below
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
