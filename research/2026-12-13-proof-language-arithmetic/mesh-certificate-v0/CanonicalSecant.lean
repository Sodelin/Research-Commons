import PacketFundamentalTheorem
import RawRatio
set_option autoImplicit false
namespace CanonicalSecant
open ModulusZone (Value)
open AdjacentSplice (Same delta same_trans)
open WindowSlope (area le)
open WindowOscillation (InWindow)
open WindowPacket (Packet Mod)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (Near)
open SignedOrderCore PairArithmetic
variable {a b x y u v s : Value}

def change (F : Value → Value) (x y : Value) : Value := add (F y) (neg (F x))

def reading (F D : Value → Value) (x y : Value) : Value :=
  match RawRatio.divide x y (change F x y) with
  | some r => r
  | none => D x

theorem diagonal {F D : Value → Value} (h : Same x y) : reading F D x y = D x := by
  have e : RawRatio.divide x y (change F x y) = none := RawRatio.zero.mpr h
  rw [reading,e]

private theorem zero_change {F : Value → Value} (resp : ∀ {x y}, Same x y → Same (F x) (F y))
    (h : Same x y) (s : Value) : Same (area x y s) (change F x y) := by
  have e : y.v*x.d=x.v*y.d := h.symm
  have hf : (F x).v*(F y).d=(F y).v*(F x).d := resp h
  dsimp only [Same,area,delta,change,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [e,diag,zeroTimes,zeroTimes,RationalProgram.nt,←Int.sub_eq_add_neg,←hf,diag,zeroTimes]

theorem exact {F D : Value → Value} (resp : ∀ {x y}, Same x y → Same (F x) (F y)) :
    Same (area x y (reading F D x y)) (change F x y) := by
  cases e : RawRatio.divide x y (change F x y) with
  | none => exact zero_change resp (RawRatio.zero.mp e) _
  | some r =>
    rw [reading,e]
    exact (RawRatio.spec.mp ⟨r,e,rfl⟩).2

theorem unique_off {F D : Value → Value} (ne : ¬Same x y)
    (h : Same (area x y s) (change F x y)) : Same s (reading F D x y) := by
  obtain ⟨r,e,h'⟩ := RawRatio.spec.mpr ⟨ne,h⟩
  rw [reading,e]
  exact h'

def HasMod (S : Value → Value → Value) (a b : Value) :=
  ∀ j, 0<j → ∃ k : Nat, Mod S a b j (Int.ofNat k+1)

theorem two_coordinates {S : Value → Value → Value}
    (first : ∀ j, 0<j → ∃ k : Nat, ∀ x u y, InWindow x a b → InWindow u a b → InWindow y a b →
      Near (Int.ofNat k+1) x u → Near j (S x y) (S u y))
    (second : ∀ j, 0<j → ∃ k : Nat, ∀ x y v, InWindow x a b → InWindow y a b → InWindow v a b →
      Near (Int.ofNat k+1) y v → Near j (S x y) (S x v)) : HasMod S a b := by
  intro j hj
  have h₂ := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := first _ h₂
  obtain ⟨k,g⟩ := second _ h₂
  have hi := positive i
  have hk := positive k
  change 0<Int.ofNat i+1 at hi
  change 0<Int.ofNat k+1 at hk
  have u := FiniteModulusSum.int_sum (Int.ofNat i+1) (Int.ofNat k+1) hi hk
  obtain ⟨m,e⟩ := oneRep (tri hi u.1)
  change (Int.ofNat i+1)+(Int.ofNat k+1)=Int.ofNat m+1 at e
  refine ⟨m,?_⟩
  rw [←e]
  intro x y v w hx hy hv hw n p
  exact TubeAtlas.near_join (f x v y hx hv hy (FiniteModulusSum.monotone hi u.1 n))
    (g v y w hv hy hw (FiniteModulusSum.monotone hk u.2 p))

def packet {F D : Value → Value}
    (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (h : HasMod (reading F D) a b) : Packet a b where
  val := F
  sec := reading F D
  respect := fr
  diagonal := by
    intro x y e
    rw [diagonal (F:=F) (show Same x x from rfl),diagonal (F:=F) (show Same y y from rfl)]
    exact dr e
  change := fun _ _ _ _ => exact fr
  modulus := h

theorem same_near {k : Int} (hk : 0<k) (e : Same x y) : Near k x y :=
  ⟨fun q => noLt (refl (x.v*x.d)) (GaugeReplay.carryLt rfl e.symm (RelationalTail.pos hk q)),
    fun q => noLt (refl (x.v*x.d)) (GaugeReplay.carryLt e.symm rfl (RelationalTail.pos hk q))⟩

theorem near_same (h : ∀ k : Int, 0<k → Near k x y) : Same x y := by
  have hp := mulPos x.pos y.pos
  have hq := mulPos y.pos x.pos
  have l : ¬ x.v*y.d<y.v*x.d := fun e => (h (x.d*y.d) hp).1
    (by
      have q := scale hp (show (1:Int)≤y.v*x.d-x.v*y.d from (gap _ _).mp e)
      rw [timesComm _ 1,Int.one_mul] at q
      exact q)
  have r : ¬ y.v*x.d<x.v*y.d := fun e => (h (y.d*x.d) hq).2
    (by
      have q := scale hq (show (1:Int)≤x.v*y.d-y.v*x.d from (gap _ _).mp e)
      rw [timesComm _ 1,Int.one_mul] at q
      exact q)
  exact anti (order r) (order l)

theorem recover (p : Packet a b) {x y : Value} (hx : InWindow x a b) (hy : InWindow y a b) :
    Same (p.sec x y) (reading p.val (fun x => p.sec x x) x y) := by
  by_cases e : x.v*y.d=y.v*x.d
  · rw [diagonal e]
    apply near_same
    intro j hj
    obtain ⟨m,f⟩ := p.modulus j hj
    exact f x y x x hx hy hx hx (same_near (positive m) rfl) (same_near (positive m) e.symm)
  exact unique_off e (p.change x y hx hy)

theorem packet_mod (p : Packet a b) : HasMod (reading p.val (fun x => p.sec x x)) a b := by
  intro j hj
  obtain ⟨m,f⟩ := p.modulus j hj
  refine ⟨m,fun x y u v hx hy hu hv e d => ?_⟩
  have q := f x y u v hx hy hu hv e d
  have a := recover p hx hy
  have b := recover p hu hv
  exact ⟨fun s => q.1 (GaugeReplay.carrySep a.symm b.symm s),
    fun s => q.2 (GaugeReplay.carrySep b.symm a.symm s)⟩

def canonicalize (p : Packet a b) : Packet a b :=
  packet (fun h => p.respect h) (fun h => p.diagonal h) (packet_mod p)

theorem same_reads (p : Packet a b) {x y : Value} (hx : InWindow x a b) (hy : InWindow y a b) :
    Same (p.sec x y) ((canonicalize p).sec x y) := recover p hx hy

theorem graph (p : Packet a b) (x w : Value) :
    WindowPacket.G p x w ↔ WindowPacket.G (canonicalize p) x w := by
  change Same (p.sec x x) w ↔ Same (reading p.val (fun x => p.sec x x) x x) w
  rw [diagonal (show Same x x from rfl)]

#print axioms diagonal
#print axioms exact
#print axioms unique_off
#print axioms two_coordinates
#print axioms packet
#print axioms recover
#print axioms packet_mod
#print axioms canonicalize
#print axioms same_reads
#print axioms graph
end CanonicalSecant
