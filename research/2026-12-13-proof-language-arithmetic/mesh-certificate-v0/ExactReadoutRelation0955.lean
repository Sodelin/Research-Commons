import RepresentedPrimitiveUniqueness0955
import NormalizedSeamQuotients
set_option autoImplicit false
namespace ExactReadoutRelation0955
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Late Supply Cauchy Sep)
variable {G : Graph} {x y u v : Value}

/-- A claimed rational readout is certified directly, without a chosen
    function from intervals to readouts. -/
def Check (G : Graph) (x y v : Value) : Prop :=
  Agree (ordinary G x y) (constant v)

private theorem separate {v w : Value} (h : lt v w) : Sep (v.d*w.d) v w := by
  have q := scale (mulPos v.pos w.pos) (show 1≤w.v*v.d-v.v*w.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at q
  exact q

private theorem reduce {v w : Value} (c : Agree (constant v) (constant w)) : Same v w := by
  have uv (n : Nat) : Late (constant v) n v := ⟨n,Nat.le_refl _,rfl⟩
  have uw (n : Nat) : Late (constant w) n w := ⟨n,Nat.le_refl _,rfl⟩
  apply anti
  · apply order
    intro b
    obtain ⟨i,h⟩ := c.1 _ (mulPos w.pos v.pos)
    exact h v w (uv i) (uw i) (separate b)
  · apply order
    intro b
    obtain ⟨i,h⟩ := c.2 _ (mulPos v.pos w.pos)
    exact h w v (uw i) (uv i) (separate b)

theorem unique (s : Supply (ordinary G x y)) (p : Check G x y u) (q : Check G x y v) :
    Same u v :=
  reduce (NamedGraph.trans s ⟨p.2,p.1⟩ q)

theorem recode (e : Same u v) (p : Check G x y u) : Check G x y v := by
  have s : Supply (constant u) := fun i=>⟨u,i,Nat.le_refl _,rfl⟩
  have t : Agree (constant u) (constant v) := by
    constructor <;> intro k hk
    · refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ h
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep e.symm rfl h))
    · refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ h
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep e rfl h))
  exact NamedGraph.trans s p t

/-- Any two independent families of exact certificate outputs agree
    immediately, regardless of their representatives or enumeration. -/
theorem families {A B : Family} (s : Supply (ordinary G x y))
    (p : ∀ n w, A n w → Check G x y w) (q : ∀ n w, B n w → Check G x y w) :
    Agree A B := by
  have one {C D : Family} (r : ∀ n w, C n w → Check G x y w)
      (t : ∀ n w, D n w → Check G x y w) : RelationalTail.Below C D := by
    intro j hj
    refine ⟨0,?_⟩
    rintro u v ⟨n,_,h⟩ ⟨m,_,i⟩ b
    exact noLt (refl _) (RelationalTail.pos hj
      (GaugeReplay.carrySep (unique s (t m v i) (r n u h)) rfl b))
  exact ⟨one p q,one q p⟩

/-- A tree of guarded pieces supplies a certificate for every rational
    subinterval; callers do not carry a pre-selected readout function. -/
theorem normalized_total {P : Value → Value} {a b : Value}
    (d : NormalizedSeamQuotients.Unaligned P G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) : ∃ r, Check G x y r :=
  ⟨_,(NormalizedSeamQuotients.exact d).2 x y ax xy yb⟩

/-- Independent normalization trees representing the same derivative graph
    have the same represented values once one shared anchor is fixed. -/
theorem normalization_unique {P Q : Value → Value} {a b c : Value} {X Y : CutHost.Point}
    (p : NormalizedSeamQuotients.Unaligned P G a b)
    (q : NormalizedSeamQuotients.Unaligned Q G a b)
    (ac : le a c) (cb : le c b) (anchor : Same (P c) (Q c))
    (s : RealWindow.Span a b X Y) :
    Agree (RationalCancellationTransfer.image P a b X) (RationalCancellationTransfer.image Q a b X) ∧
    Agree (RationalCancellationTransfer.image P a b Y) (RationalCancellationTransfer.image Q a b Y) :=
  RepresentedPrimitiveUniqueness0955.arbitrary_represented_anchor
    (NormalizedSeamQuotients.exact p).1 (NormalizedSeamQuotients.exact p).2
    (NormalizedSeamQuotients.exact q).2 ac cb anchor s

#print axioms normalized_total
#print axioms normalization_unique
#print axioms unique
#print axioms recode
#print axioms families
end ExactReadoutRelation0955
