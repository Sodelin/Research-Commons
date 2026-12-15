import OrdinaryThinGap
set_option autoImplicit false
namespace OrdinaryThinEdits
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (Near)
open CutHost (rat)
open SignedOrderCore PairArithmetic
variable {G D : Graph} {a b t r : Value}

/-- Only actual choices at active tags are tested. No density or value
    requirement is imposed on the edit graph itself. -/
def NearAt (G : Graph) (a b t r : Value) :=
  ∀ k : Int,0<k → ∃ p q,lt p t ∧ lt t q ∧
    ∀ x v,le a x → le x b → lt p x → lt x q → G x v → Near k v r

def adjoin (G D : Graph) : Graph := fun t v=>G t v ∨ D t v

theorem thin_near (ax : le a t) (tb : le t b) (anchor : G t r)
    (thin : WindowFTC.ThinAt G a b (rat t)) : NearAt G a b t r := by
  intro k hk
  obtain ⟨l,u,⟨p,q,lp,uq,f⟩,small⟩ := thin k hk
  have z := f t r ax tb lp uq anchor
  refine ⟨p,q,lp,uq,?_⟩
  intro x v l' r' p' q' read
  have e := f x v l' r' p' q' read
  exact ⟨fun s=>small (CutMesh.left hk e.1 (CutMesh.right hk z.2 s)),
    fun s=>small (CutMesh.left hk z.1 (CutMesh.right hk e.2 s))⟩

private theorem margin {x y : Value} (h : lt x y) : Sep (x.d*y.d) x y := by
  unfold RelationalTail.Sep
  have q : (1:Int)≤y.v*x.d-x.v*y.d := (gap _ _).mp h
  have f := scale (mulPos x.pos y.pos) q
  rw [timesComm (x.d*y.d) 1,Int.one_mul] at f
  exact f

private theorem rise {j k : Int} {x y : Value} (hj : 0<j) (p : j≤k) (q : Sep j x y) : Sep k x y :=
  tri q (rightScale ((gap _ _).mp (RelationalTail.pos hj q)) p)

theorem near_law (near : NearAt G a b t r) : WindowFTC.Law G a b (rat t) (rat r) := by
  intro l u lo hi
  have p : 0<l.d*r.d := mulPos l.pos r.pos
  have q : 0<r.d*u.d := mulPos r.pos u.pos
  obtain ⟨m,n⟩ := FiniteModulusSum.int_sum _ _ p q
  let k := l.d*r.d+r.d*u.d
  have hk : 0<k := tri p m
  obtain ⟨x,y,a',b',g⟩ := near k hk
  have ll : Sep k l r := rise p m (margin lo)
  have rr : Sep k r u := rise q n (margin hi)
  refine ⟨x,y,a',b',?_⟩
  intro t' v ta tb x' y' read
  have close := g t' v ta tb x' y' read
  exact ⟨order (fun bad=>close.1 (CutMesh.left hk (weak bad) ll)),
    order (fun bad=>close.2 (CutMesh.right hk (weak bad) rr))⟩

theorem law_thin (law : WindowFTC.Law G a b (rat t) (rat r)) :
    WindowFTC.ThinAt G a b (rat t) := by
  intro j hj
  obtain ⟨l,u,p,q,e,_⟩ := ClosureTag.estimate_rat r hj
  exact ⟨l,u,law l u p q,e⟩

private theorem order_trans {x y z : Value} (h : lt x y) (q : lt y z) : lt x z := by
  have v := scale z.pos (weak h)
  have w := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at v w ⊢
  exact weakStrict v w

private theorem left_max {x y t : Value} (p : lt x t) (q : lt y t) :
    ∃ w,lt w t ∧ (∀ v,lt w v → lt x v ∧ lt y v) := by
  by_cases h : x.v*y.d<y.v*x.d
  · exact ⟨y,q,fun _ t=>⟨order_trans h t,t⟩⟩
  refine ⟨x,p,fun v t=>⟨t,?_⟩⟩
  have f := scale v.pos (order h)
  have g := ltScale y.pos t
  apply ltUnscale x.pos
  simp only [slide,switch,timesComm] at f g ⊢
  exact weakStrict f g

private theorem right_min {x y t : Value} (p : lt t x) (q : lt t y) :
    ∃ w,lt t w ∧ (∀ v,lt v w → lt v x ∧ lt v y) := by
  by_cases h : x.v*y.d<y.v*x.d
  · exact ⟨x,p,fun _ t=>⟨t,order_trans t h⟩⟩
  refine ⟨y,q,fun v t=>⟨?_,t⟩⟩
  have f := ltScale x.pos t
  have g := scale v.pos (order h)
  apply ltUnscale y.pos
  simp only [slide,switch,timesComm] at f g ⊢
  exact tri f g

theorem near_adjoin (p : NearAt G a b t r) (q : NearAt D a b t r) :
    NearAt (adjoin G D) a b t r := by
  intro j hj
  obtain ⟨u,v,a',b',g⟩ := p j hj
  obtain ⟨x,y,c',d',h⟩ := q j hj
  obtain ⟨l,t',f⟩ := left_max a' c'
  obtain ⟨r,t'',e⟩ := right_min b' d'
  refine ⟨l,r,t',t'',?_⟩
  intro t w ta tb lt' tr
  exact fun h'=>h'.elim
    (fun p=>g _ _ ta tb (f _ lt').1 (e _ tr).1 p)
    (fun p=>h _ _ ta tb (f _ lt').2 (e _ tr).2 p)

theorem exact (ax : le a t) (tb : le t b) (anchor : G t r)
    (thin : WindowFTC.ThinAt G a b (rat t)) :
    (WindowFTC.ThinAt (adjoin G D) a b (rat t) ↔ NearAt D a b t r) ∧
    (WindowFTC.Law (adjoin G D) a b (rat t) (rat r) ↔ NearAt D a b t r) := by
  have base := thin_near ax tb anchor thin
  have necessary (h : WindowFTC.ThinAt (adjoin G D) a b (rat t)) :
      NearAt D a b t r := by
    intro k hk
    obtain ⟨p,q,l,u,f⟩ := thin_near ax tb (show adjoin G D t r from .inl anchor) h k hk
    exact ⟨p,q,l,u,fun x v a b c d e=>f x v a b c d (.inr e)⟩
  have sufficient (h : NearAt D a b t r) := near_law (near_adjoin base h)
  exact ⟨⟨necessary,fun h=>law_thin (sufficient h)⟩,
    ⟨fun h=>necessary (law_thin h),sufficient⟩⟩

#print axioms thin_near
#print axioms near_law
#print axioms law_thin
#print axioms near_adjoin
#print axioms exact
end OrdinaryThinEdits

