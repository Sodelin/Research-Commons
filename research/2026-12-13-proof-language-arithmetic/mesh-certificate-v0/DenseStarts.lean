import EndpointPairs
set_option autoImplicit false
namespace DenseStarts
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open AdjacentSplice (Same Sat)
open ReverseWindow (Cell)
open ReverseLocal (atPoint)
open EndpointTest (Step EndpointSteps)

variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}
variable {D S j width v : Int} {L R : Family}

-- Each request can use a different pair, at one convenient denominator.
-- Its actual start need only approximate the requested input. No
-- comparisons between starts of different requests are imposed.
def Dense (L R : Family) (D S j width v : Int) :=
  ∀ m, ∃ k, ∀ z, Late L k z →
    ∃ x y, Late L m x ∧ Late R m y ∧ MovingWindow.Near (2*(2*(j*D))) x z ∧
      ∃ Q : Int, ∃ q : 0<Q, ∃ u w : Int, Same x ⟨u,Q,q⟩ ∧ Same y ⟨w,Q,q⟩ ∧
        Cell D S Q j width v (w-u)

theorem necessary (hd : 0<D) (hj : 0<j) (h : Step L R D S j width v) :
    Dense L R D S j width v := by
  intro m
  obtain ⟨k,f⟩ := h m
  refine ⟨k+m,?_⟩
  intro x hx
  obtain ⟨y,hy,p⟩ := f x (lower_cutoff (Nat.le_add_right _ _) hx)
  have u := mulPos (positive 1) (mulPos (positive 1) (mulPos hj hd))
  have e : ¬Sep (2*(2*(j*D))) x x := fun b => noLt (refl _) (RelationalTail.pos u b)
  let Q := x.d*y.d
  have q : 0<Q := mulPos x.pos y.pos
  have i : Same x ⟨x.v*y.d,Q,q⟩ := by
    change x.v*(x.d*y.d)=x.v*y.d*x.d
    rw [slide,timesComm x.d]
  have l : Same y ⟨y.v*x.d,Q,q⟩ := (slide y.v x.d y.d).symm
  exact ⟨x,y,lower_cutoff (Nat.le_add_left _ _) hx,hy,⟨e,e⟩,Q,q,_,_,i,l,p _ q _ _ i l⟩

theorem sufficient (hd : 0<D) (hs : 0<S) (hj : 0<j) (hw : 0<width)
    (h : Dense L R D S (2*j) width v) :
    Step L R D S j width v := by
  intro m
  obtain ⟨k,f⟩ := h m
  refine ⟨k,?_⟩
  intro z hz
  obtain ⟨x,y,_,hy,t,Q,q,u,w,e,l,g⟩ := f z hz
  exact ⟨y,hy,fun _ s _ _ a b => FlexibleEdge.change_start hd hs hj q s hw e l a b g t⟩

def Covers (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ n : Nat,
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r → (t=l ∨ t=r) →
    (Int.ofNat n+1)*(r-l)<D → Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    Dense (atPoint P ⟨l,D,d⟩) (atPoint P ⟨r,D,d⟩) D S j (r-l) v

theorem criterion : Covers P G a b ↔ EndpointSteps P G a b := by
  constructor
  · intro h j hj
    obtain ⟨n,p⟩ := h _ (mulPos (positive 1) hj)
    exact ⟨n,fun D S d s l r t v al rb lr edge fine g =>
      sufficient d s hj ((gap l r).mp lr) (p D S d s l r t v al rb lr edge fine g)⟩
  · intro h j hj
    obtain ⟨n,p⟩ := h j hj
    exact ⟨n,fun D S d s l r t v al rb lr edge fine g =>
      necessary d hj (p D S d s l r t v al rb lr edge fine g)⟩

theorem reverse (ab : WindowSlope.le a b) (g : Covers P G a b)
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (tags : ∀ t : Value, a.v*t.d<t.v*a.d → t.v*b.d<b.v*t.d → ∃ v, Sat G t v) :
    Cauchy (WindowAddition.window G a b) ∧ CutShape.IsCut (WindowAddition.window G a b) ∧
    ∀ p, (Lower (WindowAddition.window G a b) p ↔
      Lower (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) ∧
      (Upper (WindowAddition.window G a b) p ↔
      Upper (PrimitiveIncrement.difference (atPoint P b) (atPoint P a)) p) :=
  ReverseLocal.reverse ab (EndpointTest.to_local (criterion.mp g)) l r cl cr tags

#print axioms necessary
#print axioms sufficient
#print axioms criterion
#print axioms reverse
end DenseStarts
