import BernsteinLocalMarginNamed2145
set_option autoImplicit false
namespace CoefficientPole.BernsteinPointwiseLocal2150
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open WindowSlope (le)
open PoleFixture (In)
open RelationalTail (Family Late Sep)
open NamedGraph (constant)
open NamedContinuity (Center)
open MetricChart (Close)
open MovingWindow (Near atom)
open RationalProgram (Away)
open BernsteinLocalMargin2140 (namedImage zeroSep)

def horner (p : Row) : RationalProgram.Form :=
  QuotientPacket.expression (MasonGuardPacket.coefficients p)

def radius (p : Row) (a b : Value) (k : Int) : Int :=
  2 * RationalProgram.need a b (horner p) (2*k)

private theorem alias (p : Row) (t : Value) :
    AdjacentSplice.Same (RationalProgram.eval (horner p) t) (read p t) := by
  unfold horner
  rw [QuotientPacket.expression_eval]
  exact MasonGuardPacket.readPacket p t

private theorem near_of_close {k : Int} {x y : Value} (H : Close k (constant x) (constant y)) :
    Near k x y := by
  obtain ⟨n,A⟩ := H
  exact A x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩

/-- One named center, its own cutoff and its own reciprocal witness. No
    compactness and no uniform apartness are used to obtain this neighborhood. -/
theorem signedNeighborhood (p : Row) (a b : Value) (O : le a b)
    (X : Family) (H : Center a b X) (k : Int) (K : 0<k)
    (n : Nat) (T : ∀ y, Late (namedImage p a b X) n y → Away k y) :
    let D := fun y => In a b y ∧ Close (radius p a b k) X (constant y)
    0 < radius p a b k ∧
      ((∀ y, D y → Sep (2*k) (atom 0) (read p y)) ∨
       (∀ y, D y → Sep (2*k) (read p y) (atom 0))) := by
  have safe : RationalProgram.Safe a b (horner p) :=
    QuotientPacket.safe (MasonGuardPacket.coefficients p)
  have K2 : 0<2*k := Int.mul_pos (by decide) K
  obtain ⟨J,M⟩ := RationalProgram.modulus safe K2
  have R : 0 < radius p a b k := Int.mul_pos (by decide) J
  let m := max (radius p a b k) ((n:Int)+1)
  have mR : radius p a b k ≤ m := Int.le_max_left ..
  have mN : (n:Int)+1 ≤ m := Int.le_max_right ..
  have N : 0<(n:Int)+1 := SignedOrderCore.positive n
  obtain ⟨x,L,U,C⟩ := NamedContinuity.approximate O H (Int.lt_of_lt_of_le R mR)
  have A := (zeroSep k _).mpr (T _ ⟨n,Nat.le_refl _,x,⟨L,U⟩,NamedContinuity.clip N mN C,rfl⟩)
  have nearRead (y : Value) (Y : In a b y) (CY : Close (radius p a b k) X (constant y)) :
      Near (2*k) (read p x) (read p y) := by
    have B := M x y ⟨L,U⟩ Y (near_of_close
      (NamedContinuity.join H.1 (NamedContinuity.reverse (NamedContinuity.clip R mR C)) CY))
    exact ⟨fun S => B.1 (GaugeReplay.carrySep (alias p x).symm (alias p y).symm S),
      fun S => B.2 (GaugeReplay.carrySep (alias p y).symm (alias p x).symm S)⟩
  refine ⟨R,?_⟩
  rcases A with A|A
  · exact Or.inl (fun y ⟨Y,CY⟩ => (RelationalTail.split A (read p y)).elim id
      (fun S => ((nearRead y Y CY).2 S).elim))
  · exact Or.inr (fun y ⟨Y,CY⟩ => (RelationalTail.split A (read p y)).elim
      (fun S => ((nearRead y Y CY).1 S).elim) id)

theorem neighborhood (p : Row) (a b : Value) (O : le a b)
    (X : Family) (H : Center a b X) (k : Int) (K : 0<k)
    (n : Nat) (T : ∀ y, Late (namedImage p a b X) n y → Away k y) :
    0 < radius p a b k ∧ ∀ y, In a b y → Close (radius p a b k) X (constant y) →
      Away (2*k) (read p y) := by
  obtain ⟨R,S⟩ := signedNeighborhood p a b O X H k K n T
  refine ⟨R,fun y Y CY => (zeroSep (2*k) _).mp ?_⟩
  exact S.elim (fun P => Or.inl (P y ⟨Y,CY⟩)) (fun P => Or.inr (P y ⟨Y,CY⟩))

/-- A closed rational cell subordinate to a named neighborhood provides
    exactly the signed lower/upper bound expected by the finite-cover FTC. -/
theorem cellMargin (p : Row) (a b : Value) (O : le a b)
    (X : Family) (H : Center a b X) (k : Int) (K : 0<k)
    (n : Nat) (T : ∀ y, Late (namedImage p a b X) n y → Away k y)
    (c : FiniteMarginCover.Cell)
    (sub : ∀ y, In c.1 c.2 y → In a b y ∧ Close (radius p a b k) X (constant y)) :
    FiniteMarginCover.Local (read p) c := by
  obtain ⟨_,S⟩ := signedNeighborhood p a b O X H k K n T
  have K2 : 0<2*k := Int.mul_pos (by decide) K
  rcases S with S|S
  · refine .inl ⟨⟨1,2*k,K2⟩,by change 0 < (1:Int); decide,?_⟩
    intro y Y
    have E := S y (sub y Y)
    simp only [RelationalTail.Sep, atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero] at E
    change 1*(read p y).d ≤ (read p y).v*(2*k)
    simpa only [Int.one_mul,Int.mul_comm (read p y).v (2*k)] using E
  · refine .inr ⟨⟨-1,2*k,K2⟩,by change 0 < -(-1:Int); decide,?_⟩
    intro y Y
    have E := S y (sub y Y)
    simp only [RelationalTail.Sep, atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.zero_sub] at E
    change (read p y).v*(2*k) ≤ -1*(read p y).d
    have F := Int.neg_le_neg E
    rw [Int.mul_neg,Int.neg_neg] at F
    simpa only [Int.mul_comm (2*k), Int.neg_one_mul] using F

#print axioms cellMargin
#print axioms signedNeighborhood
#print axioms neighborhood
end CoefficientPole.BernsteinPointwiseLocal2150
