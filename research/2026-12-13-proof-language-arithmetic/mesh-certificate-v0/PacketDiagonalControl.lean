import CompletedPacket
import PacketValueControl
set_option autoImplicit false
namespace PacketDiagonalControl
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open WindowPacket (Packet)
open MovingWindow (Near atom)
open GaugeBalls (low high)
open SignedOrderCore PairArithmetic
open FiniteIntervalBounds (Bounded)
open RealGrid (guess)
open RealWindow (Span readings)
open NamedGraph (Agree)
variable {a b x z : Value}

private theorem trans {y : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

theorem near_bound {M : Int} (hz : Bounded M z) (h : Near 1 x z) : Bounded (M+1) x := by
  have e := (GaugeBalls.interval (t:=z) (x:=x) (positive 0)).mpr h
  have l : le (atom (-(M+1))) (low z 1 (positive 0)) := by
    dsimp only [Bounded,le,atom] at hz
    dsimp only [le,atom,low]
    rw [Int.one_mul,Int.one_mul,timesComm (z.v-z.d) 1,Int.one_mul,flipSum,distributeLeft]
    have k := hz.1
    rw [timesComm z.v 1,Int.one_mul] at k
    have q := orderJoin k (refl (-z.d))
    rw [RationalProgram.nt 1,Int.one_mul,Int.sub_eq_add_neg]
    exact q
  have r : le (high z 1 (positive 0)) (atom (M+1)) := by
    dsimp only [Bounded,le,atom] at hz
    dsimp only [le,atom,high]
    rw [Int.one_mul,Int.one_mul,timesComm (z.v+z.d) 1,Int.one_mul,distributeLeft,Int.one_mul]
    have k := hz.2
    rw [timesComm z.v 1,Int.one_mul] at k
    exact orderJoin k (refl _)
  exact ⟨trans l (weak e.1),trans (weak e.2) r⟩

theorem value_mod (p : Packet a b) {M : Int} (hm : 0<M)
    (h : ∀ x, InWindow x a b → Bounded M (p.sec x x)) :
    CompletedPacket.ValueMod p.val a b := by
  obtain ⟨m,f⟩ := p.modulus 1 (positive 0)
  intro j hj
  have hM : 0<M+1 := tri hm (FiniteModulusSum.int_sum M 1 hm (positive 0)).1
  have t := mulPos hj hM
  have p₀ := positive m
  have ord := FiniteModulusSum.int_sum (Int.ofNat m+1) (j*(M+1)) p₀ t
  refine ⟨_,tri p₀ ord.1,fun x y hx hy e => ?_⟩
  have q := FiniteModulusSum.monotone p₀ ord.1 e
  have r : Near (Int.ofNat m+1) x x :=
    let g := fun b => noLt (refl _) (RelationalTail.pos p₀ b)
    ⟨g,g⟩
  have z := f x y x x hx hy hx hx r ⟨q.2,q.1⟩
  exact RateContinuity.pull hj (p.change x y hx hy) (near_bound (h x hx) z)
    (FiniteModulusSum.monotone t ord.2 e)

theorem exact {X Y : CutHost.Point} (p : Packet a b) {M : Int} (hm : 0<M)
    (h : ∀ x, InWindow x a b → Bounded M (p.sec x x)) (s : Span a b X Y) :
    Agree (readings (WindowPacket.G p) a b X Y)
      (PrimitiveIncrement.difference (NamedQuotient.name a b p.val (guess Y))
        (NamedQuotient.name a b p.val (guess X))) :=
  CompletedPacket.completed p (value_mod p hm h) s

#print axioms near_bound
#print axioms value_mod
#print axioms exact
end PacketDiagonalControl
