import SynchronizedThreshold0025
set_option autoImplicit false
namespace CoefficientPole.SynchronizedTerminal0025
open ModulusZone (Value)
open MovingWindow (Near)
open MasonGeneralRationalABC (Row)
open RelationalTail (Late Family lower_cutoff)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open MasonGuardRational (read)
open SymbolicLeadingReceipt0000 (stockSlot)
local notation "L" => NamedLeadingBivariate0010.leading
local notation "Raw" => ReducedCompletionAgreement2330.raw

/-- Every sufficiently close punctured endpoint works. Once it is fixed,
    every sufficiently fine center approximant and every independently late
    stocked-coefficient readout satisfy the requested comparison. -/
theorem terminal (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (j : Int) (J : 0<j) :
    ∃ m vStage : Nat, ∀ y, InWindow y a b → Close (Int.ofNat m+1) X (constant y) →
      (read q y).v≠0 → ∃ t : Int, 0<t ∧
        ∀ x v, InWindow x a b → Close t X (constant x) →
          Late (Raw p (stockSlot q k) a b X) vStage v →
          Near j (NamedSynchronized0020.normalized p q k x y) v := by
  have P := mulPos (positive 1) J
  obtain ⟨_,_,A,B⟩ := NamedLeadingTail0015.completion p q k N G O H.1
    (Y:=NamedBridge0005.joint a b (L p q k) X) (fun _ _ e => e)
  obtain ⟨l,T⟩ := A (2*j) P
  obtain ⟨r,U⟩ := B (2*j) P
  obtain ⟨w,E⟩ := oneRep P
  change 2*j = Int.ofNat w+1 at E
  let i := max (l+r) w
  have it : l+r≤i := Nat.le_max_left ..
  have iw : w≤i := Nat.le_max_right ..
  obtain ⟨m,S⟩ := SynchronizedThreshold0025.threshold p q k N O H K G i
  refine ⟨m,l+r,fun y WY CY D => ?_⟩
  obtain ⟨t,Q,S⟩ := S y WY CY D
  refine ⟨t,Q,fun x v WX CX V => ?_⟩
  obtain ⟨⟨WX,WY,CX,CY,_⟩,_,Y⟩ := S x WX CX
  have W : Late (NamedBridge0005.joint a b (L p q k) X) (l+r) (L p q k x y) :=
    ⟨i,it,x,y,WX,WY,CX,CY,rfl⟩
  have il : l ≤ l+r := Nat.le_add_right _ _
  have ir : r ≤ l+r := Nat.le_add_left _ _
  have C : Near (2*j) (L p q k x y) v :=
    ⟨U _ _ (lower_cutoff ir V) (lower_cutoff ir W),T _ _ (lower_cutoff il W) (lower_cutoff il V)⟩
  have D : 2*j ≤ Int.ofNat i+1 := by
    rw [E]; exact Int.add_le_add_right (Int.ofNat_le.mpr iw) _
  exact TubeAtlas.near_join (FiniteModulusSum.monotone P D Y) C

#print axioms terminal
end CoefficientPole.SynchronizedTerminal0025
