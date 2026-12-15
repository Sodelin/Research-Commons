import LocalSecantAdmission
set_option autoImplicit false
namespace PiecewiseValueMod0710
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic

private theorem chain {x y z : Value} (h : le x y) (q : le y z) : le x z := by
  have r := scale z.pos h
  have s := scale x.pos q
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,timesComm z.d x.d,
    switch y.v x.d] at r
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at s
  exact unscale y.pos (tri r s)

private theorem splitNear {k : Int} {x m y : Value} (hk : 0<k) (xm : le x m) (my : le m y)
    (p : Near k x y) : Near k x m ∧ Near k m y := by
  exact ⟨⟨fun s => p.1 (CutMesh.right hk my s),
    fun s => noLt xm (RelationalTail.pos hk s)⟩,
    ⟨fun s => p.1 (CutMesh.left hk xm s),
    fun s => noLt my (RelationalTail.pos hk s)⟩⟩

private theorem joinNear {j : Int} {x y z : Value}
    (l : Near (2*j) x y) (r : Near (2*j) y z) : Near j x z :=
  ⟨fun h => (RelationalTail.split h y).elim l.1 r.1,
    fun h => (RelationalTail.split h y).elim r.2 l.2⟩

private theorem total (x y : Int) : x≤y ∨ y≤x := by
  if h : x≤y then exact Or.inl h
  else exact Or.inr (order (fun h' => h (weak h')))

theorem glue {P : Value → Value} {a m b : Value} (am : le a m) (mb : le m b)
    (l : CompletedPacket.ValueMod P a m) (r : CompletedPacket.ValueMod P m b) :
    CompletedPacket.ValueMod P a b := by
  intro j hj
  have h₂ := mulPos (positive 1) hj
  obtain ⟨i,hi,L⟩ := l (2*j) h₂
  obtain ⟨k,hk,R⟩ := r (2*j) h₂
  have bounds := FiniteModulusSum.int_sum i k hi hk
  have p := tri hi bounds.1
  refine ⟨i+k,p,?_⟩
  intro x y hx hy n
  have u := FiniteModulusSum.monotone hi bounds.1 n
  have v := FiniteModulusSum.monotone hk bounds.2 n
  have relax {s t : Value} (h : Near (2*j) s t) : Near j s t := by
    apply FiniteModulusSum.monotone hj _ h
    have e := (FiniteModulusSum.int_sum j j hj hj).1
    rwa [show j+j=2*j by rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]] at e
  rcases total (x.v*m.d) (m.v*x.d) with xl|xr
  · rcases total (y.v*m.d) (m.v*y.d) with yl|yr
    · exact relax (L x y ⟨hx.1,xl⟩ ⟨hy.1,yl⟩ u)
    · obtain ⟨s,t⟩ := splitNear p xl yr n
      exact joinNear (L x m ⟨hx.1,xl⟩ ⟨am,refl _⟩ (FiniteModulusSum.monotone hi bounds.1 s))
        (R m y ⟨refl _,mb⟩ ⟨yr,hy.2⟩ (FiniteModulusSum.monotone hk bounds.2 t))
  · rcases total (y.v*m.d) (m.v*y.d) with yl|yr
    · obtain ⟨s,t⟩ := splitNear p yl xr ⟨n.2,n.1⟩
      exact joinNear (R x m ⟨xr,hx.2⟩ ⟨refl _,mb⟩
        (FiniteModulusSum.monotone hk bounds.2 ⟨t.2,t.1⟩))
        (L m y ⟨am,refl _⟩ ⟨hy.1,yl⟩ (FiniteModulusSum.monotone hi bounds.1 ⟨s.2,s.1⟩))
    · exact relax (R x y ⟨xr,hx.2⟩ ⟨yr,hy.2⟩ v)

/-- A nonempty finite chain of local moduli on closed adjacent windows. -/
inductive LocalChain (P : Value → Value) : Value → Value → Prop
  | single {a b : Value} : le a b → CompletedPacket.ValueMod P a b → LocalChain P a b
  | append {a m b : Value} : LocalChain P a m → le m b → CompletedPacket.ValueMod P m b → LocalChain P a b

theorem finite_glue {P : Value → Value} {a b : Value} (h : LocalChain P a b) :
    le a b ∧ CompletedPacket.ValueMod P a b := by
  induction h with
  | single ab f => exact ⟨ab,f⟩
  | append _ mb f h => exact ⟨chain h.1 mb,glue h.1 mb h.2 f⟩

#print axioms glue
#print axioms finite_glue
end PiecewiseValueMod0710
