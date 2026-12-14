import GridReadout
set_option autoImplicit false
namespace RealWindow
open RealGrid (Partition complete realize)
open ClosureTag (Adheres Estimate)
open CutHost (Point rat less)
open PiecewiseMesh (pair assemble)
open RateGate (Ready)
open RelationalTail (Sep lower_cutoff)
open WidthCancel (scaled)
open FreeSeam OrdinaryTag
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem cofinal (k : Int) : ∃ n, k≤stage n := by
  by_cases h : 0<k
  · obtain ⟨n,e⟩ := oneRep h
    exact ⟨n,e.symm ▸ refl _⟩
  exact ⟨0,tri (order h) (weak (positive 0))⟩



variable {X Y Z T V : Point} {S U : Family} {G : Graph} {v w : Value} {n : Nat}


private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩

private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g





open ClosureTag (Inside)
open RealGrid (guess Fine)
open GridReadout (Tube)
open CutShape (IsCut)

-- Only the left ambient guard for X and the right guard for Y are needed.
def Span (a c : Value) (X Y : Point) :=
  (∀ p, lt p a → X.L p) ∧ less X Y ∧ (∀ q, lt c q → Y.U q)

theorem edges (d : Dense G a c) (b : Span a c X Y) (n : Nat) :
    ∃ x y S U, le a x ∧ lt x y ∧ le y c ∧ Late (guess X) n x ∧ Late (guess Y) n y ∧
      Partition G a c (stage n) X (rat x) S ∧ Partition G a c (stage n) (rat y) Y U := by
  obtain ⟨ax,⟨z,xz,zy⟩,yc⟩ := b
  have e (p : Value) (f : X.U p) : le a p :=
    order (fun h => X.core.apart _ (ax _ h) f)
  have g (q : Value) (f : Y.L q) : le q c :=
    order (fun h => Y.core.apart _ f (yc _ h))
  obtain ⟨_,l,u,xl,xu,fl,_⟩ := ClosureTag.exists_estimate X (positive n)
  obtain ⟨_,p,q,yp,yq,fr,_⟩ := ClosureTag.exists_estimate Y (positive n)
  obtain ⟨r,ru,rz,h⟩ := BoundedSeam.smaller u z
  have xr : X.U r := h.elim (fun eq => eq.symm ▸ xu) (fun eq => eq.symm ▸ xz)
  obtain ⟨s,ps,zs,h'⟩ : ∃ s, le p s ∧ le z s ∧ (s=p ∨ s=z) := by
    by_cases h : p.v*z.d<z.v*p.d
    · exact ⟨z,weak h,refl _,.inr rfl⟩
    exact ⟨p,refl _,order h,.inl rfl⟩
  have sy : Y.L s := h'.elim (fun eq => eq.symm ▸ yp) (fun eq => eq.symm ▸ zy)
  obtain ⟨i,ir,xi⟩ := X.core.right r xr
  obtain ⟨j,sj,jy⟩ := Y.core.left s sy
  obtain ⟨t,it,tr⟩ := (rat r).core.left _ ir
  obtain ⟨w,sw,wj⟩ := (rat j).core.left _ sj
  obtain ⟨x,v,xa,cx,ix,xx,vx⟩ := d t i r (trans (e i xi) (weak it))
    (trans (weak tr) (trans rz (g _ zy))) it tr
  obtain ⟨y,v',ya,cy,yy,yj,vy⟩ := d w s j (trans (e z xz) (trans zs (weak sw)))
    (trans (weak wj) (g _ jy)) sw wj
  have xh := CutAudit.up X.core (weak ix) xi
  have yh := CutAudit.down Y.core (weak yj) jy
  have l' := CutAudit.separated X.core xl xh
  have r' := CutAudit.separated Y.core yh yq
  exact ⟨x,y,_,_,xa,tt xx (trans rz (trans zs (weak yy))),cy,
    ⟨n,Nat.le_refl _,l,u,xl,xu,fl,weak l',trans (weak xx) ru⟩,
    ⟨n,Nat.le_refl _,p,q,yp,yq,fr,trans ps (weak yy),weak r'⟩,
    .leaf (T:=rat x) (V:=rat v) (CutHost.right.mpr xh) ⟨l,u,xl,tt xx ru,fl⟩
      ⟨fun _ h => CutAudit.separated X.core h xh,fun _ h => h⟩
      (fun _ _ _ _ f g h i => ⟨x,v,xa,cx,vx,f,g,h,i⟩),
    .leaf (T:=rat y) (V:=rat v') (CutHost.left.mpr yh) ⟨p,q,tl ps yy,yq,fr⟩
      ⟨fun _ h => h,fun _ h => CutAudit.separated Y.core yh h⟩
      (fun _ _ _ _ f g h i => ⟨y,v',ya,cy,vy,f,g,h,i⟩)⟩

theorem every (d : Dense G a c) (b : Span a c X Y) (n : Nat) :
    ∃ S, Partition G a c (stage n) X Y S := by
  obtain ⟨x,y,_,_,ax,xy,yc,_,_,h,g⟩ := edges d b n
  have d' : Dense G x y := FreeReflection.interior d ax xy yc (fun _ _ _ _ f => f)
  obtain ⟨_,e⟩ := OrdinaryTag.make xy d' (stage n)
  obtain ⟨_,f,_⟩ := RealGrid.embed e (positive n) ax yc
  exact ⟨_,.join (.join h f) g⟩

def readings (G : Graph) (a c : Value) (X Y : Point) : Family := fun n v =>
  ∃ S, Partition G a c (stage n) X Y S ∧ Tube (stage n) S v

theorem supply (d : Dense G a c) (b : Span a c X Y) : Supply (readings G a c X Y) := by
  intro n
  obtain ⟨S,g⟩ := every d b n
  obtain ⟨v,h⟩ := GridReadout.possible g (positive n)
  exact ⟨v,n,Nat.le_refl _,S,g,h⟩

#print axioms edges
#print axioms every
#print axioms supply

-- Two unaligned represented partitions can be rationalized simultaneously,
-- keeping both external coordinates identical and cancelling the same padding.
theorem common (d : Dense G a c) (b : Span a c X Y) {i j : Nat} (ni : n≤i) (nj : n≤j)
    (s : Partition G a c (stage i) X Y S) (t : Partition G a c (stage j) X Y U)
    (m r : Nat) : ∃ v w, Late S m v ∧ Late U r w ∧ ∀ k,
      (∀ p q, base G a c n p → base G a c n q → ¬Sep k p q) → ¬Sep k v w := by
  obtain ⟨l,p⟩ := RealGrid.synchronize s (positive i) m
  obtain ⟨u,q⟩ := RealGrid.synchronize t (positive j) r
  obtain ⟨x,y,_,_,ax,xy,yc,h,g,_,_⟩ := edges d b (l+u)
  obtain ⟨v,hv,f⟩ := p x y (lower_cutoff (Nat.le_add_right _ _) h) (lower_cutoff (Nat.le_add_right _ _) g)
  obtain ⟨w,hw,e⟩ := q x y (lower_cutoff (Nat.le_add_left _ _) h) (lower_cutoff (Nat.le_add_left _ _) g)
  obtain ⟨gl⟩ := StepMesh.supply ax (stage n)
  obtain ⟨gr⟩ := StepMesh.supply yc (stage n)
  obtain ⟨z,hz⟩ := MixedMesh.readable d (positive n) (refl _) (trans (weak xy) yc) gl
  obtain ⟨t',ht⟩ := MixedMesh.readable d (positive n) (trans ax (weak xy)) (refl _) gr
  have pad (w : Value) (h : Block G a c (stage n) x y w) :
      base G a c n (add (add w t') z) := by
    rw [sym _ z]
    exact FreeSeam.join ⟨gl,hz⟩ (FreeSeam.join h ⟨gr,ht⟩)
  refine ⟨v,w,hv,hw,?_⟩
  intro k g bad
  exact g _ _ (pad _ (FreeReflection.weaken (positive n) (stageLe ni) f))
    (pad _ (FreeReflection.weaken (positive n) (stageLe nj) e))
    ((shiftSep _ _ z k).mpr ((shiftSep _ _ t' k).mpr bad))

theorem uniform (d : Dense G a c) (e : Cauchy (base G a c)) (hk : 0<k) :
    ∃ n, ∀ X Y, Span a c X Y → ∀ v w, Late (readings G a c X Y) n v →
       Late (readings G a c X Y) n w → ¬Sep k v w := by
  have h := mulPos (positive 1) hk
  have f := mulPos (positive 1) h
  obtain ⟨n,t⟩ := e _ f
  obtain ⟨m,hm⟩ := cofinal (2*k)
  obtain ⟨r,hr⟩ := cofinal (2*(2*k))
  refine ⟨n+(m+r),?_⟩
  rintro X Y b v w ⟨i,hi,S,s,p,z⟩ ⟨j,hj,U,u,q,y⟩ bad
  obtain ⟨x,x',hx,hx',pair⟩ := common d b (Nat.le_trans (Nat.le_add_right _ _) hi)
    (Nat.le_trans (Nat.le_add_right _ _) hj) s u p q
  have a' := tri hm (stageLe (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_left _ _) hi)))
  have b' := tri hr (stageLe (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_left _ _) hj)))
  have l : ¬Sep (2*k) v x := fun a => (z x hx).1 (promote h a' a)
  have g : ¬Sep (2*(2*k)) x' w := fun a => (y x' hx').2 (promote f b' a)
  exact pair _ (fun x y f g => t y x ⟨n,Nat.le_refl _,g⟩ ⟨n,Nat.le_refl _,f⟩)
    ((RelationalTail.split ((RelationalTail.split bad x).resolve_left l) x').resolve_right g)

theorem cauchy (d : Dense G a c) (e : Cauchy (base G a c)) (b : Span a c X Y) :
    Cauchy (readings G a c X Y) := by
  intro k hk
  obtain ⟨n,p⟩ := uniform d e hk
  exact ⟨n,fun x y f g => p X Y b y x g f⟩

theorem restriction (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (b : Span a c X Y) : Supply (readings G a c X Y) ∧ IsCut (readings G a c X Y) := by
  have d := (OrdinaryTag.supply.mp s).2
  have e := OrdinarySqueeze.near_cauchy s (MixedCriterion.law h)
  exact ⟨supply d b,CleanCut.cut (supply d b) (cauchy d e b)⟩

#print axioms common
#print axioms uniform
#print axioms cauchy
#print axioms restriction

-- The cutoff is uniform in both completed boundaries and in all tag and
-- subdivision choices. Numerical evaluation of a given tree may go deeper.
theorem converge (d : Dense G a c) (e : Cauchy (base G a c)) (hk : 0<k) :
    ∃ n, ∀ X Y, Span a c X Y → ∀ i, n≤i → ∀ S, Partition G a c (stage i) X Y S →
      MetricChart.Close k S (readings G a c X Y) := by
  have h := mulPos (positive 1) hk
  obtain ⟨n,t⟩ := uniform d e h
  obtain ⟨m,g⟩ := cofinal (2*k)
  refine ⟨n+m,?_⟩
  intro X Y b i hi S q
  obtain ⟨v,r,p⟩ := GridReadout.possible q (positive i)
  have hv : Late (readings G a c X Y) n v :=
    ⟨i,Nat.le_trans (Nat.le_add_right _ _) hi,S,q,r,p⟩
  have f := tri g (stageLe (Nat.le_trans (Nat.le_add_left _ _) hi))
  refine ⟨r+n,?_⟩
  intro x y hx hy
  have a' := p x (lower_cutoff (Nat.le_add_right _ _) hx)
  have y' := lower_cutoff (Nat.le_add_left _ _) hy
  exact ⟨fun bad => t X Y b v y hv y'
    ((RelationalTail.split bad v).resolve_left (fun j => a'.2 (promote h f j))),
    fun bad => t X Y b y v y' hv
      ((RelationalTail.split bad v).resolve_right (fun j => a'.1 (promote h f j)))⟩

-- Taking the ambient interval itself recovers the ordinary rational criterion.
theorem criterion (ac : lt a c) :
    (∀ X Y, Span a c X Y → Supply (readings G a c X Y) ∧ IsCut (readings G a c X Y)) ↔
    (Supply (ordinary G a c) ∧ IsCut (ordinary G a c)) :=
  ⟨fun h => GridReadout.criterion.mp (h (rat a) (rat c)
    ⟨fun _ p => p,CutHost.embed.mpr ac,fun _ q => q⟩),fun h _ _ => restriction h.1 h.2⟩

#print axioms converge
#print axioms criterion
end RealWindow
