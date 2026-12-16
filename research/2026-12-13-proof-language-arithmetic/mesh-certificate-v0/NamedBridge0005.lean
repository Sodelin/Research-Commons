import NamedQuotient
set_option autoImplicit false
namespace CoefficientPole.NamedBridge0005
open ModulusZone (Value)
open NamedGraph (constant Agree)
open NamedContinuity (Center approximate clip reverse join)
open RelationalTail (Family Late Supply Cauchy)
open WindowOscillation (InWindow)
open MetricChart (Close)
open SignedOrderCore PairArithmetic
open FiniteQuotientModulus (Control)
variable {a b : Value} {X : Family} {F : Value → Value → Value}

def joint (a b : Value) (F : Value → Value → Value) (X : Family) : Family :=
  fun i f => ∃ x y, InWindow x a b ∧ InWindow y a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) X (constant y) ∧ f=F x y

theorem diagonal {i : Nat} {v : Value}
    (h : Late (NamedQuotient.name a b (fun x => F x x) X) i v) : Late (joint a b F X) i v := by
  obtain ⟨n,N,x,H,P,E⟩ := h
  exact ⟨n,N,x,x,H,H,P,P,E⟩

private theorem castLe {i j : Nat} (p : i≤j) : Int.ofNat i≤Int.ofNat j := by
  induction p with
  | refl => exact refl _
  | @step j _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

theorem cauchy (C : Control F a b) (S : Supply X) : Cauchy (joint a b F X) := by
  intro k K
  obtain ⟨j,J,T⟩ := C.near k K
  have P := mulPos (show (0:Int)<2 from positive 1) J
  obtain ⟨i,e⟩ := oneRep P
  change 2*j=Int.ofNat i+1 at e
  refine ⟨i,?_⟩
  intro u v A B
  obtain ⟨r,R,x,y,H,L,U,V,rfl⟩ := A
  obtain ⟨s,D,z,w,G,M,Y,Z,rfl⟩ := B
  have near {p q : Value} (h : Close (Int.ofNat r+1) X (constant p))
      (g : Close (Int.ofNat s+1) X (constant q)) : MovingWindow.Near j p q := by
    obtain ⟨n,Hn⟩ := join S (reverse (clip P (by rw [e]; exact orderJoin (castLe R) (refl _)) h)) (clip P (by rw [e]; exact orderJoin (castLe D) (refl _)) g)
    exact Hn _ _ ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩
  exact (T x y z w H L G M (near U Y) (near V Z)).2

/-- Independent approximants; no diagonal identification of the two inputs.
Any supplied subfamily (e.g. punctured pairs) has the same limit. -/
theorem complete (H : Center a b X) (C : Control F a b)
    {Y : Family} (S : Supply Y) (inc : ∀ i v, Y i v → joint a b F X i v) :
    Supply (joint a b F X) ∧ Cauchy Y ∧ Agree Y (NamedQuotient.name a b (fun x => F x x) X) := by
  have sub {i : Nat} {v : Value} (h : Late Y i v) : Late (joint a b F X) i v := by
    obtain ⟨n,N,P⟩ := h
    exact ⟨n,N,inc n v P⟩
  have A := cauchy C H.1
  refine ⟨fun i => (S i).imp fun _ h => sub h,?_,?_,?_⟩
  · intro k K
    obtain ⟨n,T⟩ := A k K
    exact ⟨n,fun u v p q => T u v (sub p) (sub q)⟩
  · intro k K
    obtain ⟨n,T⟩ := A k K
    exact ⟨n,fun u v p q => T u v (sub p) (diagonal q)⟩
  · intro k K
    obtain ⟨n,T⟩ := A k K
    exact ⟨n,fun u v p q => T u v (diagonal p) (sub q)⟩

#print axioms complete
end CoefficientPole.NamedBridge0005
