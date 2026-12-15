import FootprintIdeal
set_option autoImplicit false
namespace BoundedFootprint
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open MovingWindow (atom)
open AdjacentSplice (delta)
open EndpointMotion (add)
open RationalDensity (Graph)
open RelationalTail (Sep)
open OrdinaryTag (Sum)
open OrdinaryFootprint (Foot)
open Spike.Stack (mix)
variable {E : Value → Prop} {G : Graph} {M k : Int} {a b z : Value}

def stretch (M : Int) (v : Value) : Value := ⟨M*v.v,v.d,v.pos⟩

private theorem stretch_add (M : Int) (x y : Value) :
    stretch M (add x y) = add (stretch M x) (stretch M y) := by
  unfold stretch add AdjacentSplice.plus
  congr 1
  change M*(x.v*y.d+y.v*x.d)=(M*x.v)*y.d+(M*y.v)*x.d
  rw [timesComm M _,distributeLeft,timesComm (x.v*y.d) M,timesComm (y.v*x.d) M,slide,slide]

private theorem area_le {x y v : Value} (xy : CutAudit.lt x y) (b : le v (atom M)) :
    le (area x y v) (stretch M (area x y (atom 1))) := by
  change v.v*1 ≤ M*v.d at b
  rw [timesComm v.v 1,Int.one_mul] at b
  change (delta y x*v.v)*(y.d*x.d*1) ≤ (M*(delta y x*1))*(y.d*x.d*v.d)
  rw [timesComm (y.d*x.d) 1,Int.one_mul,timesComm (delta y x) 1,Int.one_mul]
  calc
    delta y x*v.v*(y.d*x.d) = (delta y x*(y.d*x.d))*v.v := by
      rw [slide, timesComm v.v (y.d*x.d),←slide]
    _ ≤ (delta y x*(y.d*x.d))*(M*v.d) :=
      scale (mulPos ((gap _ _).mp xy) (mulPos y.pos x.pos)) b
    _ = M*delta y x*(y.d*x.d*v.d) := by
      rw [timesComm M (delta y x),Spike.Stack.mix]

theorem prices (h : ∀ x v, G x v → v.v=0 ∨ (E x ∧ le v (atom M)))
    (p : Sum G k a b z) : ∃ w, Foot E k a b w ∧ le z (stretch M w) := by
  induction p with
  | @leaf x y t v xy fine xt ty g =>
      rcases h t v g with e|⟨m,d⟩
      · refine ⟨_,.skip xy fine xt ty,?_⟩
        change (delta y x*v.v)*(y.d*x.d*1) ≤ (M*(delta y x*0))*(y.d*x.d*v.d)
        rw [e,Int.mul_zero,Int.mul_zero,zeroTimes,zeroTimes]
        exact refl _
      · exact ⟨_,.mark xy fine xt ty m,area_le xy d⟩
  | join _ _ l r =>
    obtain ⟨u,p,d⟩ := l
    obtain ⟨v,q,e⟩ := r
    exact ⟨_,.join p q,(stretch_add M u v).symm ▸ Spike.Stack.both d e⟩

theorem vanishing_upper (hm : 0<M)
    (h : ∀ x v, G x v → v.v=0 ∨ (E x ∧ le v (atom M)))
    (thin : OrdinaryFootprint.Vanishes E a b) : ∀ j, 0<j → ∃ n : Nat,
      ∀ i, n≤i → ∀ z, Sum G (MixedMesh.stage i) a b z → ¬Sep j (atom 0) z := by
  intro j hj
  obtain ⟨n,p⟩ := thin (j*M) (mulPos hj hm)
  refine ⟨n,?_⟩
  intro i hi z t sep
  obtain ⟨w,q,b⟩ := prices h t
  have u := CutMesh.right hj b sep
  apply p i hi w q
  change 1*w.d≤(j*M)*(w.v*1-0*w.d)
  change 1*w.d≤j*((M*w.v)*1-0*w.d) at u
  have one (x : Int) : x*1=x := (timesComm x 1).trans (Int.one_mul x)
  simp only [Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,one] at u ⊢
  rwa [slide]

private theorem nonneg_sum (h : ∀ x v, G x v → 0≤v.v)
    (t : Sum G k a b z) : 0≤z.v := by
  induction t with
  | @leaf x y t v xy _ _ _ r =>
    have e := scale ((gap _ _).mp xy) (h t v r)
    rw [Int.mul_zero] at e
    exact e
  | @join x y z u v _ _ p q =>
    dsimp only [add,AdjacentSplice.plus]
    have r := orderJoin (rightScale v.pos p) (rightScale u.pos q)
    rwa [zeroTimes,zeroTimes] at r

theorem integral (ab : CutAudit.lt a b) (hm : 0<M)
    (zero : ∀ x, G x (atom 0)) (hn : ∀ x v, G x v → 0≤v.v)
    (h : ∀ x v, G x v → v.v=0 ∨ (E x ∧ le v (atom M)))
    (thin : OrdinaryFootprint.Vanishes E a b) :
    OrdinaryFreeSeam.Integrates G a b := by
  have available : RelationalTail.Supply (OrdinaryTag.ordinary G a b) :=
    OrdinaryTag.supply.mpr ⟨ab,fun t _ _ l r p q=>⟨t,atom 0,l,r,p,q,zero _⟩⟩
  refine ⟨available,CleanCut.cut available ?_⟩
  intro j hj
  have jp := mulPos (positive 1) hj
  obtain ⟨n,f⟩ := vanishing_upper hm h thin (2*j) jp
  refine ⟨n,?_⟩
  rintro x y ⟨i,hi,s⟩ ⟨k,hk,t⟩ sep
  rcases RelationalTail.split sep (atom 0) with l|r
  · have q := RelationalTail.pos jp l
    change y.v*1<0*y.d at q
    rw [zeroTimes,timesComm y.v 1,Int.one_mul] at q
    exact noLt (nonneg_sum hn t) q
  · exact f i hi x s r

#print axioms prices
#print axioms integral
#print axioms vanishing_upper
end BoundedFootprint
