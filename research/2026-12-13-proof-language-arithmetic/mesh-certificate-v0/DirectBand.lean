import RealLinear
set_option autoImplicit false
namespace DirectBand
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Lower Upper Sep lower_cutoff)
open SignedOrderCore PairArithmetic
open WindowSlope (area Band le)
open AdjacentSplice (delta)
open MovingWindow (Near atom)
open CutAudit (lt)
open RealLinear (density)
open NamedGraph (constant Agree)
open ReadingLevels (rows graph)
variable {X : Family} {x y a b p q : Value} {k : Int}

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem bands (s : Supply X) (l : Lower X p) (u : Upper X q) (a b : Value) :
    ∃ m, ∀ n, m≤n → Band (graph (density X) n) a b p q := by
  obtain ⟨k,hk,g⟩ := MetricChart.inside s l u
  obtain ⟨m,r⟩ := oneRep hk
  refine ⟨m,?_⟩
  rintro n mn x y ⟨i,v⟩ _ _
  have e : k≤Int.ofNat n+1 := r.symm ▸ castLe (Nat.succ_le_succ mn)
  have relax {z w : Value} (h : Sep k z w) : Sep (Int.ofNat n+1) z w :=
    tri h (rightScale ((gap _ _).mp (RelationalTail.pos hk h)) e)
  have t : MetricChart.Close k X (constant y) := by
    refine ⟨i,?_⟩
    rintro z w ⟨j,ij,h⟩ ⟨_,_,f⟩
    change w=y at f
    subst w
    have d := v z ⟨j,ij,x,rfl,h⟩
    exact ⟨fun b => d.2 (relax b),fun b => d.1 (relax b)⟩
  exact ⟨weak (g y t).1,weak (g y t).2⟩

private theorem mono (h : lt a b) (e : le x y) : le (area a b x) (area a b y) := by
  have d : 0<delta b a := (gap _ _).mp h
  have w := scale d (scale (mulPos b.pos a.pos) e)
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at w ⊢
  exact w

theorem shrink (h : Sep k (area a b p) (area a b q)) : Sep (k*delta b a) p q := by
  have r := mulPos b.pos a.pos
  have w := rightScale (mulPos p.pos q.pos) (show 1≤b.d*a.d from r)
  rw [Int.one_mul] at w
  apply tri w
  apply unscale r
  dsimp only [RelationalTail.Sep,area] at h ⊢
  simp only [timesSub,slide,timesComm,switch] at h ⊢
  exact h

theorem tail (ab : lt a b) (s : Supply X) (c : Cauchy X) (hk : 0<k) :
    ∃ n, ∀ z t, Late (rows (density X) a b) n z → Late X n t → Near k z (area a b t) := by
  have d : 0<delta b a := (gap _ _).mp ab
  obtain ⟨⟨_,l⟩,⟨_,u⟩⟩ := CleanCut.inhabited s c
  obtain ⟨p,q,f,g,t⟩ := CutMesh.narrow (MetricChart.core s c) l u (mulPos hk d)
  obtain ⟨n,h⟩ := bands s f g a b
  obtain ⟨i,hi,r,v⟩ := f
  obtain ⟨j,hj,o,e⟩ := g
  refine ⟨n+(r+o),?_⟩
  rintro z y ⟨m,hm,w⟩ hy
  obtain ⟨w1,w2⟩ := WindowSlope.band (h m (Nat.le_trans (Nat.le_add_right _ _) hm)) w
  have hy' := lower_cutoff (Nat.le_add_left _ _) hy
  have l' := mono ab (weak (RelationalTail.pos hi (v y (lower_cutoff (Nat.le_add_right _ _) hy'))))
  have u' := mono ab (weak (RelationalTail.pos hj (e y (lower_cutoff (Nat.le_add_left _ _) hy'))))
  exact ⟨fun b => t (shrink (CutMesh.left hk w1 (CutMesh.right hk u' b))),
    fun b => t (shrink (CutMesh.left hk l' (CutMesh.right hk w2 b)))⟩
#print axioms bands
#print axioms shrink
#print axioms tail

theorem all_windows (ab : lt a b) (s : Supply X) (c : Cauchy X) :
    Supply (rows (density X) a b) ∧ Cauchy (rows (density X) a b) ∧
    Agree (rows (density X) a b) (WidthCancel.scaled (constant a) (constant b) X) := by
  let A := WidthCancel.scaled (constant a) (constant b) X
  have ta : Supply A := by
    intro n
    obtain ⟨x,v⟩ := s n
    exact ⟨_,n,Nat.le_refl _,a,b,x,⟨n,Nat.le_refl _,rfl⟩,⟨n,Nat.le_refl _,rfl⟩,v,rfl⟩
  have d : ∀ k : Int, 0<k → MetricChart.Close k (rows (density X) a b) A := by
    intro k hk
    obtain ⟨n,f⟩ := tail ab s c hk
    refine ⟨n,?_⟩
    rintro z y v ⟨m,h,p,q,x,⟨_,_,e⟩,⟨_,_,g⟩,u,rfl⟩
    change p=a at e
    change q=b at g
    subst p q
    exact f z x v (lower_cutoff h u)
  have e : Agree (rows (density X) a b) A := by
    constructor
    · intro k hk
      obtain ⟨n,f⟩ := d k hk
      exact ⟨n,fun x y u v => (f x y u v).2⟩
    intro k hk
    obtain ⟨n,f⟩ := d k hk
    exact ⟨n,fun y x v u => (f x y u v).1⟩
  exact ⟨ReadingLevels.supply (RealLinear.valid s c) (weak ab),
    (NamedGraph.trans ta e ⟨e.2,e.1⟩).1,e⟩

theorem unit (s : Supply X) (c : Cauchy X) :
    Agree (rows (density X) (atom 0) (atom 1)) X := by
  have ab : lt (atom 0) (atom 1) := positive 0
  have t (x : Value) : area (atom 0) (atom 1) x=x := by
    have ext {u v : Value} (h : u.v=v.v) (d : u.d=v.d) : u=v := by
      cases u;cases v;dsimp only at h d;cases h;cases d;rfl
    exact ext (Int.one_mul x.v) (Int.one_mul x.d)
  constructor
  · intro k hk
    obtain ⟨n,f⟩ := tail ab s c hk
    exact ⟨n,fun x y u v => (show Near k x y by rw [←t y]; exact f x y u v).2⟩
  intro k hk
  obtain ⟨n,f⟩ := tail ab s c hk
  exact ⟨n,fun y x v u => (show Near k x y by rw [←t y]; exact f x y u v).1⟩

#print axioms all_windows
#print axioms unit
end DirectBand
