import EndpointPairs
import FlexibleFailure
set_option autoImplicit false
namespace EndpointAudit
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open AdjacentSplice (Sat Same)
open ReverseLocal (atPoint Local)
open EndpointTest (EndpointSteps)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

private theorem tag {l r t : Int} (h : l<r) (e : t=l ∨ t=r) : l≤t ∧ t≤r := by
  cases e with
  | inl el => exact el.symm ▸ And.intro (refl _) (weak h)
  | inr er => exact er.symm ▸ And.intro (weak h) (refl _)

theorem steps_iff : EndpointSteps P G a b ↔ Local P G a b := by
  refine ⟨EndpointTest.to_local,?_⟩
  intro f j hj
  obtain ⟨n,p⟩ := f j hj
  refine ⟨n,?_⟩
  intro D S d s l r t v al rb lr e
  exact p D S d s l r t v al rb (tag lr e).1 (tag lr e).2

theorem restrict (h : FlexibleEdge.Good P G a b) : EndpointPairs.Good P G a b := by
  intro j hj
  obtain ⟨n,p⟩ := h j hj
  refine ⟨n,?_⟩
  intro D S d s l r t v al rb lr e
  exact p D S d s l r t v al rb (tag lr e).1 (tag lr e).2 lr

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

-- For a strict interior tag the left half already supplies the start.
-- No pointwise supply of the primitive, graph, or window is assumed.
theorem recover (h : EndpointPairs.Good P G a b) (f : Local P G a b) :
    FlexibleEdge.Good P G a b := by
  intro j hj
  obtain ⟨n,p⟩ := f j hj
  obtain ⟨i,q⟩ := h j hj
  refine ⟨n+i,?_⟩
  intro D S d s l r t v al rb lt tr lr fine g m
  have shrink {k : Nat} (hk : k≤n+i) : (Int.ofNat k+1)*(r-l)<D :=
    weakStrict (rightScale ((gap l r).mp lr) (orderJoin (castLe hk) (refl 1))) fine
  have fi := shrink (Nat.le_add_left _ _)
  by_cases split : l<t
  · obtain ⟨k,next⟩ := p D S d s l r t v al rb lt tr (shrink (Nat.le_add_right _ _)) g m
    have left := weakStrict (scale (positive i) (orderJoin tr (refl (-l)))) fi
    obtain ⟨x,_,hx,_⟩ := q D S d s l t t v al (tri (rightScale b.pos tr) rb)
      split (.inr rfl) left g (k+m)
    obtain ⟨y,hy,w⟩ := next x (lower_cutoff (Nat.le_add_right _ _) hx)
    have e : Same x ⟨x.v*y.d,x.d*y.d,mulPos x.pos y.pos⟩ := by
      change x.v*(x.d*y.d)=x.v*y.d*x.d
      rw [timesComm x.d y.d,slide]
    have u : Same y ⟨y.v*x.d,x.d*y.d,mulPos x.pos y.pos⟩ := (slide _ _ _).symm
    exact ⟨x,y,lower_cutoff (Nat.le_add_left _ _) hx,hy,_,_,_,_,e,u,w _ _ _ _ e u⟩
  · exact q D S d s l r t v al rb lr (.inl (anti (order split) lt)) fi g m

theorem pairs_iff
    (c : ∀ x, WindowSlope.le a x → WindowSlope.le x b → Cauchy (atPoint P x)) :
    EndpointPairs.Good P G a b ↔ FlexibleEdge.Good P G a b :=
  ⟨fun h => recover h (steps_iff.mp (EndpointPairs.transition c h)),restrict⟩

theorem failure :
    EndpointPairs.Good SeamFailure.P SeamFailure.G SeamFailure.zero SeamFailure.one ∧
    ¬EndpointSteps SeamFailure.P SeamFailure.G SeamFailure.zero SeamFailure.one :=
  ⟨restrict SeamFailure.good,fun s => SeamFailure.incompatible (steps_iff.mp s)⟩

#print axioms steps_iff
#print axioms restrict
#print axioms recover
#print axioms pairs_iff
#print axioms failure
end EndpointAudit
