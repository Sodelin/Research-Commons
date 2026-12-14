import AnchoredMean
set_option autoImplicit false
namespace AnchorExample
open ModulusZone (Value)
open RelationalTail (Family Supply Late Below Sep)
open AnchoredMean (Rise Up tilted tilt Anchored)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open CutMesh (left right)
variable {a b x y : Value} {F : Value → Family} {D : Int}

open AdjacentSplice (Same Sat)
private theorem transport {u v : Value} {j : Int} (e : Same x u) (f : Same y v) (h : Sep j x y) : Sep j u v := by
  have p := scale (mulPos u.pos v.pos) h
  apply unscale (mulPos x.pos y.pos)
  have a := congrArg (fun t => (x.d*u.d)*t) (show y.v*v.d=v.v*y.d from f)
  have b := congrArg (fun t => (y.d*v.d)*t) (show x.v*u.d=u.v*x.d from e)
  dsimp only at a b
  rw [switch (u.d*v.d) j,timesSub] at p
  rw [switch (x.d*y.d) j,timesSub]
  simp only [timesComm,slide,switch] at p a b ⊢
  rw [a,b] at p
  exact p


private theorem separate (h : lt x y) : Sep (x.d*y.d) x y := by
  have t := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

private theorem wide (a b : Value) : ∃ p q, lt p a ∧ lt b q := by
  have self (x : Value) : ¬Sep 1 x x :=
    fun h => noLt (refl _) (RelationalTail.pos (positive 0) h)
  exact ⟨_,_,((GaugeBalls.interval (positive 0)).mpr ⟨self a,self a⟩).1,
    ((GaugeBalls.interval (positive 0)).mpr ⟨self b,self b⟩).2⟩

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

-- A supplied anchor for an increasing contraction at an arbitrary cut.
theorem increasing (f : Value → Value)
    (exactF : ∀ x n y, F x n y → Same y (f x))
    (step : ∀ x y, lt x y → lt (f x) (f y))
    (contract : ∀ x y k, 0<k → Sep k (f x) (f y) → Sep k x y) :
    Rise F a b := by
  intro L U c lo hi
  obtain ⟨p,q,l,r⟩ := wide a b
  let M : Family := fun n z => ∃ x y, L x ∧ U y ∧ ¬Sep (Int.ofNat n+1) x y ∧ z=f x
  have sup : Supply M := by
    intro n
    obtain ⟨x,y,i,j,h⟩ := CutMesh.narrow c (lo _ l) (hi _ r) (positive n)
    exact ⟨_,n,Nat.le_refl n,x,y,i,j,h,rfl⟩
  have id {x z : Value} {n : Nat} (h : Late (F x) n z) : Same z (f x) := by
    obtain ⟨m,_,t⟩ := h
    exact exactF _ _ _ t
  have close {z : Value} {k : Int} {n : Nat} (e : k=Int.ofNat (n+1)) (hk : 0<k)
      (w : Late M n z) : ∃ x y, L x ∧ U y ∧ ¬Sep k x y ∧ z=f x := by
    obtain ⟨i,g,x,y,lx,uy,m,a'⟩ := w
    refine ⟨x,y,lx,uy,?_,a'⟩
    intro bad
    have t : k≤Int.ofNat i+1 := by rw [e]; exact castLe (Nat.succ_le_succ g)
    exact m (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) t))
  refine ⟨p,q,M,lo _ l,hi _ r,sup,?_,?_⟩
  · intro x _ _ nx
    constructor
    · intro k hk
      obtain ⟨n,e⟩ := oneRep hk
      refine ⟨n,?_⟩
      intro u v s t
      obtain ⟨z,w,_,uw,g,rfl⟩ := close e hk t
      have xw : le x w := order (fun q => nx (CutAudit.up c (weak q) uw))
      exact fun bad => g (right hk xw (contract _ _ _ hk (transport (show Same _ _ from rfl) (id s) bad)))
    · intro lx
      obtain ⟨z,xz,lz⟩ := c.left x lx
      let k := (f x).d*(f z).d
      have hk : 0<k := mulPos (f x).pos (f z).pos
      obtain ⟨w,zw,lw⟩ := c.left z lz
      obtain ⟨i,g⟩ := oneRep (mulPos z.pos w.pos)
      refine ⟨k,hk,i,?_⟩
      intro u v s t
      obtain ⟨t',h',_,uh',m,rfl⟩ := close g (mulPos z.pos w.pos) t
      have zz : le z t' := order (fun bad => m
        (left (mulPos z.pos w.pos) (weak bad) (right (mulPos z.pos w.pos)
          (weak (CutAudit.separated c lw uh')) (separate zw))))
      have yz : le (f z) (f t') := by
        apply order
        intro bad
        have j := mulPos (f t').pos (f z).pos
        exact noLt zz (RelationalTail.pos j (contract _ _ _ j
          (separate (x:=f t') (y:=f z) bad)))
      exact transport (show Same (f x) u from (id s).symm) (show Same _ _ from rfl) (right hk yz (separate (step _ _ xz)))
  · intro x _ _ nx
    constructor
    · intro k hk
      refine ⟨0,?_⟩
      intro u v s t bad
      obtain ⟨_,_,z,_,lz,_,_,rfl⟩ := s
      exact nx (CutAudit.down c (weak (RelationalTail.pos hk (contract _ _ _ hk (transport (id t) (show Same _ _ from rfl) bad)))) lz)
    · intro ux
      obtain ⟨z,zx,uz⟩ := c.right x ux
      have hk := mulPos (f z).pos (f x).pos
      refine ⟨_,hk,0,?_⟩
      intro u v s t
      obtain ⟨_,_,w,_,lw,_,_,rfl⟩ := s
      exact transport (show Same (f w) (f w) from rfl) (show Same (f x) v from (id t).symm)
        (left hk (weak (step _ _ (CutAudit.separated c lw uz))) (separate (step _ _ zx)))

#print axioms increasing

def shrink (d : 0<D) (x : Value) : Value := ⟨x.v,x.d*D,mulPos x.pos d⟩

theorem rise (d : 0<D) (e : ∀ x n y, F x n y → Same y (shrink d x)) :
    Rise F a b := by
  apply increasing (shrink d) e
  · intro x y h
    have z := ltScale d h
    dsimp only [lt,shrink]
    simp only [timesComm,slide,switch] at z ⊢
    exact z
  intro x y k hk z
  dsimp only [RelationalTail.Sep,shrink] at z
  have t := scale (mulPos x.pos y.pos) (show 1≤D from d)
  rw [timesComm _ 1,Int.one_mul] at t
  apply tri t
  apply unscale d
  simp only [timesSub,slide,switch,timesComm] at z ⊢
  exact z

def P (s : Int) (x : Value) : Family := fun _ y => y=⟨s*x.v,x.d,x.pos⟩
def G (s : Int) (_ y : Value) : Prop := y.v=s*y.d

theorem supplied (s : Int) : EndpointTest.Supplied (P s) a b := by
  intro x _ _ n
  exact ⟨_,n,Nat.le_refl _,x,rfl,rfl⟩

theorem total (s : Int) (x : Value) : ∃ y, Sat (G s) x y := by
  exact ⟨⟨s,1,positive 0⟩,AdjacentSplice.includes
    (show s=s*1 by rw [timesComm,Int.one_mul])⟩

private theorem value {s : Int} (h : Sat (G s) x y) : y.v=s*y.d := by
  obtain ⟨_,z,g,_,e⟩ := h
  have w : z.v*y.d=y.v*z.d := e
  rw [show z.v=s*z.d from g,slide,timesComm z.d y.d,←slide,timesComm _ z.d,timesComm y.v z.d] at w
  exact anti (unscale z.pos (by rw [w];exact refl _)) (unscale z.pos (by rw [w];exact refl _))

private theorem once (x : Int) : x*1=x := by rw [timesComm,Int.one_mul]
private theorem trim (a b : Int) : a-(a-b)=b := by
  rw [Int.sub_eq_add_neg,diff,comm,Int.sub_eq_add_neg,asc,comm (-a),inverse,Int.add_zero]

theorem anchored (s : Int) : Anchored (P s) (G s) a b := by
  intro j hj L U c lo hi
  obtain ⟨p,q,h,k⟩ := wide a b
  let D := 2*j+1
  have d : 0<D := tri (mulPos (positive 1) hj) (weak (show 2*j<2*j+1 from refl _))
  let l : Value := ⟨s*D-1,D,d⟩
  let u : Value := ⟨s*D+1,D,d⟩
  refine ⟨p,q,l,u,lo _ h,hi _ k,?_,?_,?_⟩
  · intro bad
    have t : s*D+1-(s*D-1)=2 := by
      rw [Int.sub_eq_add_neg (a:=s*D+1),diff,comm (s*D),Int.sub_eq_add_neg,
        shuffle, inverse, Int.add_zero]
      rfl
    change D*D≤j*((s*D+1)*D-(s*D-1)*D) at bad
    rw [←subTimes,t,←slide,timesComm j,timesComm (2*j)] at bad
    exact noLt (unscale d bad) (show 2*j<D from refl _)
  · intro x y _ _ _ _ g
    have w := value g
    have z : s*D*y.d=y.v*D := by rw [w,slide,slide,timesComm D]
    have u := weak (show s*D<s*D+1 from refl _)
    have t := orderJoin u (refl (-1))
    rw [asc,inverse,Int.add_zero] at t
    constructor
    · change (s*D-1)*y.d≤y.v*D
      rw [←z];exact rightScale y.pos t
    · change y.v*D≤(s*D+1)*y.d
      rw [←z];exact rightScale y.pos u
  · intro x y _ _ _ _ _
    constructor
    · apply rise d
      rintro z n w ⟨f,⟨r,e,g⟩,rfl⟩
      change f=⟨s*r.v,r.d,r.pos⟩ at g
      subst f
      have eq : s*r.v*(z.d*D)=z.v*(s*D)*r.d := by
        rw [slide,switch r.v z.d,←slide z.d,timesComm z.d r.v,
          show r.v*z.d=z.v*r.d from e]
        apply anti <;> simp only [timesComm,slide,switch] <;> exact refl _
      dsimp only [Same,tilt,shrink,l]
      rw [timesSub,once,subTimes (z.v*(s*D)) z.v r.d,eq,trim]
      apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
    · apply rise d
      rintro z n w ⟨_,⟨f,⟨r,e,g⟩,rfl⟩,rfl⟩
      change f=⟨s*r.v,r.d,r.pos⟩ at g
      subst f
      have eq : s*r.v*(z.d*D)=z.v*(s*D)*r.d := by
        rw [slide,switch r.v z.d,←slide z.d,timesComm z.d r.v,
          show r.v*z.d=z.v*r.d from e]
        apply anti <;> simp only [timesComm,slide,switch] <;> exact refl _
      dsimp only [Same,tilt,shrink,u,OrientedCut.neg]
      rw [distribute z.v (s*D) 1,once,distributeLeft _ z.v r.d,eq,diff,comm _ (z.v*r.d),Int.sub_eq_add_neg,asc,
        inverse,Int.add_zero]
      apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

#print axioms rise
#print axioms total
#print axioms supplied
#print axioms anchored
end AnchorExample
