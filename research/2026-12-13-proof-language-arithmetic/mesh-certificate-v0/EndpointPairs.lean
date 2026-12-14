import FlexibleEdge
import EndpointTest
set_option autoImplicit false
namespace EndpointPairs
open FlexibleEdge
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open AdjacentSplice (Same Sat)
open ReverseWindow (Cell)
open ReverseLocal (atPoint)

variable {D S U Q j W v u w r t : Int} {x y z : Value}

variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

-- A single independently chosen pair at each requested tail. There is no
-- demand that an edge start at any previously observed reading, and its
-- stock need not agree with another edge. Zero-width edges are omitted.
def Good (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ n : Nat,
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r → (t=l ∨ t=r) →
    (Int.ofNat n+1)*(r-l)<D → Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    ∀ m, ∃ x y, Late (atPoint P ⟨l,D,d⟩) m x ∧ Late (atPoint P ⟨r,D,d⟩) m y ∧
      ∃ Q : Int, ∃ q : 0<Q, ∃ u w : Int, Same x ⟨u,Q,q⟩ ∧ Same y ⟨w,Q,q⟩ ∧
        Cell D S Q j (r-l) v (w-u)

theorem transition
    (c : ∀ x, WindowSlope.le a x → WindowSlope.le x b → Cauchy (atPoint P x))
    (g : Good P G a b) : EndpointTest.EndpointSteps P G a b := by
  intro j hj
  have f := mulPos (positive 1) hj
  obtain ⟨n,p⟩ := g _ f
  refine ⟨n,?_⟩
  intro D S d s l r t v al rb lr tagAt fine tag m
  have lb := tri (rightScale b.pos (weak lr)) rb
  have h := mulPos (positive 1) (mulPos (positive 1) (mulPos f d))
  obtain ⟨i,w⟩ := c ⟨l,D,d⟩ al lb _ h
  obtain ⟨x,y,hx,hy,U,hu,o,z,so,sz,err⟩ :=
    p D S d s l r t v al rb lr tagAt fine tag (i+m)
  refine ⟨i,?_⟩
  intro x' hx'
  refine ⟨y,lower_cutoff (Nat.le_add_left _ _) hy,?_⟩
  intro Q q u w' a' b'
  have ix := lower_cutoff (Nat.le_add_right _ _) hx
  exact change_start d s hj hu q ((gap l r).mp lr) so sz a' b' err
    ⟨w _ _ hx' ix,w _ _ ix hx'⟩

theorem reverse (ab : WindowSlope.le a b) (g : Good P G a b)
    (c : ∀ x, WindowSlope.le a x → WindowSlope.le x b → Cauchy (atPoint P x))
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v) :
    Cauchy (WindowAddition.window G a b) ∧ CutShape.IsCut (WindowAddition.window G a b) ∧
    ∀ p, (Lower (WindowAddition.window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (WindowAddition.window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) :=
  ReverseLocal.reverse ab (EndpointTest.to_local (transition c g)) l r (c a (refl _) ab) (c b ab (refl _)) tags

#print axioms transition
#print axioms reverse
end EndpointPairs
