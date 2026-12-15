import GaugeJointConvergence0940
import HybridGaugeRoster
import PacketBothFTC
set_option autoImplicit false
namespace PacketLatticeRoster
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open CutAudit (lt)
open WindowSlope (le)
open AdjacentSplice (Same)
open MovingWindow (Near)
open RelationalTail (Sep)
open LatticeGaugeCheck (Chart check)
open GaugeConnectivity (Ball)
open CompactLocalGauge (HasTag)
open LocalGaugeCancellation (Local)
open MixedMesh (stage)
open WindowPacket (Packet)
open RealWindow (Span readings)
variable {a b x y : Value}

private theorem stage_le {i n : Nat} (h : i≤n) : stage i≤stage n := by
  have r : Int.ofNat i≤Int.ofNat n := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin r (refl _)

private theorem cell_near {D v : Int} (d : 0<D) {y : Value}
    (h : GaugeAtlas.Inside D (v-1) (v+1) y) :
    Near D y ⟨v,D,d⟩ := by
  constructor
  · intro e
    change y.d*D ≤ D*(v*y.d-y.v*D) at e
    rw [timesComm y.d D] at e
    have q := unscale d e
    have z := orderJoin q (refl (y.v*D))
    rw [Int.sub_eq_add_neg,asc,comm (-(y.v*D)),inverse,Int.add_zero,comm y.d] at z
    have w := orderJoin z (refl (-y.d))
    rw [asc,inverse,Int.add_zero,←Int.sub_eq_add_neg] at w
    have h' := h.1
    change (v-1)*y.d<y.v*D at h'
    rw [subTimes,Int.one_mul] at h'
    exact noLt w h'
  · intro e
    change D*y.d ≤ D*(y.v*D-v*y.d) at e
    have q := unscale d e
    have z := orderJoin q (refl (v*y.d))
    rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero,comm y.d] at z
    have h' := h.2
    change y.v*D<(v+1)*y.d at h'
    rw [distributeLeft,Int.one_mul] at h'
    exact noLt z h'

private def emit {A : Type} {N : Nat} (f : ∀ i : Nat, i≤N → A) :
    (k : Nat) → k≤N → List A
  | 0,h => [f 0 h]
  | k+1,h => f (k+1) h :: emit f k (Nat.le_trans (Nat.le_succ _) h)

private theorem emit_mem {A : Type} {N : Nat} (f : ∀ i : Nat, i≤N → A)
    (k : Nat) (h : k≤N) (i : Nat) (g : i≤k) :
    f i (Nat.le_trans g h) ∈ emit f k h := by
  induction k generalizing i with
  | zero => have e := Nat.eq_zero_of_le_zero g;subst i;exact .head _
  | succ k ih =>
    cases Nat.eq_or_lt_of_le g with
    | inl e => subst i;exact .head _
    | inr e => exact .tail _ (ih _ _ (Nat.le_of_lt_succ e))

theorem localSlope (p : Packet a b) {j : Int} {m : Nat}
    (M : WindowPacket.Mod p.sec a b j (stage m)) (t : Value) (at' : le a t) (tb : le t b) :
    Local p.val a b j t (p.sec t t) m := by
  intro x y ax xy yb xt ty tx yt
  have X := And.intro ax (transV (weak xy) yb)
  have Y := And.intro (transV ax (weak xy)) yb
  exact ⟨p.sec x y,p.change x y X Y,M x y t t X Y ⟨at',tb⟩ ⟨at',tb⟩ tx ⟨yt.2,yt.1⟩⟩

/-- This constructs the roster itself: every chart is centered at the
    corresponding rational lattice vertex, with radius one coordinate unit. -/
private theorem emit_length {A : Type} {N : Nat} (f : ∀ i : Nat, i≤N → A)
    (k : Nat) (h : k≤N) : (emit f k h).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (emit f k (Nat.le_trans (Nat.le_succ _) h)).length+1=k+1+1
    rw [ih]

theorem canonical (p : Packet a b) (n : Nat) (x y : Value) (ax : le a x) (xy : lt x y)
    (yb : le y b) :
    ∃ (D U : Int) (N : Nat) (d : 0<D), Same ⟨U,D,d⟩ x ∧
    Same ⟨U+Int.ofNat N,D,d⟩ y ∧
    ∃ cs : List (Chart x y (HasTag (WindowPacket.G p) (Local p.val a b (stage n))) n D),
      cs.length=N+1 ∧ check cs U N=true := by
  obtain ⟨m,M⟩ := p.modulus (stage n) (positive n)
  let K := stage (n+m)
  let D := (x.d*y.d)*K
  let U := (x.v*y.d)*K
  let V := (y.v*x.d)*K
  have kd : 0<K := positive _
  have d : 0<D := mulPos (mulPos x.pos y.pos) kd
  have xY : x.d*y.d ≥ 1 := mulPos x.pos y.pos
  have kD : K≤D := by
    have h := rightScale kd xY
    rw [Int.one_mul] at h
    exact h
  have nd := tri (stage_le (Nat.le_add_right n m)) kD
  have md := tri (stage_le (Nat.le_add_left m n)) kD
  have uv : U≤V := rightScale kd (weak xy)
  obtain ⟨N,e⟩ := Int.le.dest_sub uv
  have end' : U+Int.ofNat N=V := by
    change V-U=Int.ofNat N at e
    rw [←e,Int.sub_eq_add_neg,comm U,asc,comm (-U),inverse,Int.add_zero]
  have left : Same ⟨U,D,d⟩ x := by
    change (x.v*y.d)*K*x.d=x.v*((x.d*y.d)*K)
    rw [slide (x.v*y.d) K x.d,slide x.v y.d,timesComm K x.d,←slide y.d x.d K,timesComm y.d x.d]
  have right : Same ⟨U+Int.ofNat N,D,d⟩ y := by
    rw [end']
    change (y.v*x.d)*K*y.d=y.v*((x.d*y.d)*K)
    rw [slide (y.v*x.d) K y.d,slide y.v x.d,timesComm K y.d,←slide x.d y.d K]
  let chart (i : Nat) (hi : i≤N) :
      Chart x y (HasTag (WindowPacket.G p) (Local p.val a b (stage n))) n D := by
    let v := U+Int.ofNat i
    let t : Value := ⟨v,D,d⟩
    have xt : le x t := by
      apply GaugeReplay.carryLe left rfl
      change U*D≤v*D
      apply rightScale d
      have q := orderJoin (refl U) (show 0≤Int.ofNat i from Int.NonNeg.mk _)
      rw [Int.add_zero] at q
      exact q
    have ty : le t y := by
      apply GaugeReplay.carryLe rfl right
      change v*D≤(U+Int.ofNat N)*D
      apply rightScale d
      have h := stage_le hi
      change Int.ofNat i+1≤Int.ofNat N+1 at h
      have i' := orderJoin h (refl (-(1:Int)))
      rw [asc,inverse,Int.add_zero,asc,inverse,Int.add_zero] at i'
      exact orderJoin (refl U) i'
    refine ⟨v-1,v+1,t,m,xt,ty,⟨_,rfl,localSlope p M t (transV ax xt) (transV ty yb)⟩,?_⟩
    intro z h
    have T := cell_near d h
    have A := FiniteModulusSum.monotone (positive n) nd T
    have B := FiniteModulusSum.monotone (positive m) md T
    exact ⟨⟨A.1,B.1⟩,⟨A.2,B.2⟩⟩
  refine ⟨D,U,N,d,left,right,emit chart N (Nat.le_refl _),emit_length chart N (Nat.le_refl _),?_⟩
  apply (LatticeGaugeCheck.check_iff _ _ _).mpr
  intro i hi
  refine ⟨chart i hi,emit_mem chart N (Nat.le_refl _) i hi,?_⟩
  constructor
  · change U+Int.ofNat i-1<U+Int.ofNat i
    change (U+Int.ofNat i)-1+1≤_
    rw [Int.sub_eq_add_neg,asc,comm (-1),inverse,Int.add_zero]
    exact refl _
  · exact refl _

theorem diagonal (p : Packet a b) : DiagonalGauge0935.CheckedDiagonal (WindowPacket.G p) p.val a b := by
  intro n x y ax xy yb
  obtain ⟨D,U,N,d,l,r,c,_,e⟩ := canonical p n x y ax xy yb
  exact ⟨D,U,N,d,l,r,c,e⟩

theorem represented (p : Packet a b) (ab : lt a b) {X Y : CutHost.Point} (s : Span a b X Y) :
    NamedGraph.Agree (readings (WindowPacket.G p) a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image p.val a b Y)
        (RationalCancellationTransfer.image p.val a b X)) := by
  have h := PacketBothFTC.forward p ab
  exact GaugeJointConvergence0940.represented_difference (diagonal p) ⟨h.1,h.2.1⟩ s

open RationalProgram (Tree verify Form)
theorem checked_quotient (cs ds : List Value) {n : Int} {tree : Tree}
    (ok : verify a b tree (.recip n (QuotientPacket.expression ds)) = true) :
    DiagonalGauge0935.CheckedDiagonal (QuotientPacket.slope cs ds) (QuotientPacket.val cs ds) a b := by
  obtain ⟨_,hn,h⟩ := RationalProgram.sound ok
  apply diagonal (QuotientPacket.packet cs ds hn ?_)
  intro x hx
  rw [←QuotientPacket.expression_eval]
  exact h x hx

theorem checked_represented (cs ds : List Value) {n : Int} {tree : Tree} (ab : lt a b)
    (ok : verify a b tree (.recip n (QuotientPacket.expression ds)) = true)
    {X Y : CutHost.Point} (s : Span a b X Y) :
    NamedGraph.Agree (readings (QuotientPacket.slope cs ds) a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image (QuotientPacket.val cs ds) a b Y)
        (RationalCancellationTransfer.image (QuotientPacket.val cs ds) a b X)) := by
  obtain ⟨_,hn,h⟩ := RationalProgram.sound ok
  apply represented (QuotientPacket.packet cs ds hn ?_) ab s
  intro x hx
  rw [←QuotientPacket.expression_eval]
  exact h x hx

#print axioms canonical
#print axioms represented
#print axioms checked_quotient
#print axioms checked_represented
#print axioms emit_mem
#print axioms cell_near
#print axioms localSlope
#print axioms diagonal
end PacketLatticeRoster
