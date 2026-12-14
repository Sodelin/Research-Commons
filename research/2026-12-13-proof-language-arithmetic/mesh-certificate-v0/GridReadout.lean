import RealGrid
set_option autoImplicit false
namespace GridReadout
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


-- Each completed sum is evaluated to prescribed absolute accuracy.
-- The required depth may depend on the whole finite partition.
def Tube (k : Int) (S : Family) (v : Value) :=
  ∃ i, ∀ w, Late S i w → Near k v w

def readings (G : Graph) (a c : Value) : Family := fun n v =>
  ∃ S, Partition G a c (stage n) (rat a) (rat c) S ∧ Tube (stage n) S v

theorem possible (t : Partition G a c k X Y S) (hj : 0<j) : ∃ v, Tube j S v := by
  obtain ⟨s,g⟩ := complete t
  obtain ⟨i,f⟩ := g j hj
  obtain ⟨v,h⟩ := s i
  exact ⟨v,i,fun w e => ⟨f w v e h,f v w h e⟩⟩

theorem ordered (t : Partition G a c k X Y S) : less X Y := by
  induction t with
  | leaf h _ _ _ => exact h
  | join _ _ p q => exact CutHost.trans p q

theorem rational (h : Late (ordinary G a c) n v) : Late (readings G a c) n v := by
  obtain ⟨i,f,t⟩ := h
  obtain ⟨S,g,p⟩ := RealGrid.embed t (positive i) (refl _) (refl _)
  obtain ⟨m,r⟩ := (complete g).2 (stage i) (positive i)
  exact ⟨i,f,S,g,m,fun w e => ⟨r w v e (p m),r v w (p m) e⟩⟩

theorem approximate (hj : 0<j) (n : Nat) :
    ∃ i, ∀ v, Late (readings G a c) i v → ∃ w, Late (base G a c) n w ∧ Near j v w := by
  obtain ⟨m,t⟩ := cofinal j
  refine ⟨m+n,?_⟩
  rintro v ⟨i,e,S,g,d,h⟩
  obtain ⟨w,z,p⟩ := realize g d
  have f := tri t (stageLe (Nat.le_trans (Nat.le_add_right _ _) e))
  obtain ⟨l,r⟩ := h w z
  exact ⟨w,⟨i,Nat.le_trans (Nat.le_add_left _ _) e,p⟩,
    fun bad => l (promote hj f bad),fun bad => r (promote hj f bad)⟩
theorem supply : Supply (readings G a c) ↔ Supply (ordinary G a c) := by
  constructor
  · intro s
    obtain ⟨_,_,_,_,h,_⟩ := s 0
    apply OrdinarySqueeze.supplied (CutHost.embed.mp (ordered h))
    intro n
    obtain ⟨i,p⟩ := approximate (G:=G) (a:=a) (c:=c) (positive 0) n
    obtain ⟨v,f⟩ := s i
    obtain ⟨w,g,_⟩ := p v f
    exact ⟨w,g⟩
  intro s n
  obtain ⟨v,h⟩ := s n
  exact ⟨v,rational h⟩

theorem cauchy (s : Supply (ordinary G a c)) :
    Cauchy (readings G a c) ↔ Cauchy (ordinary G a c) := by
  constructor
  · intro e j hj
    obtain ⟨n,t⟩ := e j hj
    exact ⟨n,fun x y hx hy => t x y (rational hx) (rational hy)⟩
  intro c' k hk
  have d := OrdinarySqueeze.near_cauchy s c'
  have h := mulPos (positive 1) hk
  have i := mulPos (positive 1) h
  obtain ⟨n,t⟩ := d _ i
  obtain ⟨r,p⟩ := approximate (G:=G) (a:=a) (c:=c) i n
  obtain ⟨f,g⟩ := approximate (G:=G) (a:=a) (c:=c) h n
  refine ⟨r+f,?_⟩
  intro x y hx hy bad
  obtain ⟨z,bz,_,zx⟩ := p x (lower_cutoff (Nat.le_add_right _ _) hx)
  obtain ⟨v,bv,yv,_⟩ := g y (lower_cutoff (Nat.le_add_left _ _) hy)
  exact t z v bz bv ((RelationalTail.split
    ((RelationalTail.split bad v).resolve_left yv) z).resolve_right zx)

open CutShape (IsCut)
theorem criterion :
    (Supply (readings G a c) ∧ IsCut (readings G a c)) ↔
    (Supply (ordinary G a c) ∧ IsCut (ordinary G a c)) := by
  constructor
  · rintro ⟨s,c'⟩
    have t := supply.mp s
    exact ⟨t,CleanCut.cut t ((cauchy t).mp (MixedCriterion.law c'))⟩
  rintro ⟨s,c'⟩
  have t := supply.mpr s
  exact ⟨t,CleanCut.cut t ((cauchy s).mpr (MixedCriterion.law c'))⟩

theorem tests (ac : lt a c) (d : Dense G a c) (e : Box G a c l u) (p : Value) :
    (Lower (readings G a c) p ↔ Lower (ordinary G a c) p) ∧
    (Upper (readings G a c) p ↔ Upper (ordinary G a c) p) := by
  obtain ⟨r,t⟩ := OrdinarySqueeze.tests ac d e p
  constructor
  · constructor
    · rintro ⟨k,hk,n,f⟩
      exact ⟨k,hk,n,fun x hx => f x (rational hx)⟩
    intro g
    obtain ⟨k,hk,n,f⟩ := r.mp g
    have i := mulPos (positive 1) hk
    obtain ⟨m,o⟩ := approximate (G:=G) (a:=a) (c:=c) i n
    refine ⟨_,i,m,?_⟩
    intro x hx
    obtain ⟨w,h,j,_⟩ := o x hx
    exact (RelationalTail.split (f w h) x).resolve_right j
  constructor
  · rintro ⟨k,hk,n,f⟩
    exact ⟨k,hk,n,fun x hx => f x (rational hx)⟩
  intro g
  obtain ⟨k,hk,n,f⟩ := t.mp g
  have i := mulPos (positive 1) hk
  obtain ⟨m,o⟩ := approximate (G:=G) (a:=a) (c:=c) i n
  refine ⟨_,i,m,?_⟩
  intro x hx
  obtain ⟨w,h,_,j⟩ := o x hx
  exact (RelationalTail.split (f w h) x).resolve_left j

theorem agreement (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c)) (p : Value) :
    (Lower (readings G a c) p ↔ Lower (ordinary G a c) p) ∧
    (Upper (readings G a c) p ↔ Upper (ordinary G a c) p) := by
  obtain ⟨ac,d⟩ := OrdinaryTag.supply.mp s
  obtain ⟨_,_,e⟩ := OrdinaryTag.bounded s (MixedCriterion.law h)
  exact tests ac d e p


-- Uniform over all sufficiently fine represented partitions. No single
-- depth of numerical evaluation is asserted to work for every tree.
theorem converge (s : Supply (ordinary G a c)) (h : Cauchy (ordinary G a c)) (hk : 0<k) :
    ∃ n, ∀ i, n≤i → ∀ S, Partition G a c (stage i) (rat a) (rat c) S →
      MetricChart.Close k S (base G a c) := by
  have p := mulPos (positive 1) hk
  obtain ⟨n,t⟩ := OrdinarySqueeze.near_cauchy s h _ p
  refine ⟨n,?_⟩
  intro i ni S g
  obtain ⟨m,r⟩ := (complete g).2 _ p
  obtain ⟨v,l,e⟩ := realize g m
  have b : Late (base G a c) n v := ⟨i,ni,e⟩
  refine ⟨n+m,?_⟩
  intro x y a' c'
  have x' := lower_cutoff (Nat.le_add_left _ _) a'
  have y' := lower_cutoff (Nat.le_add_right _ _) c'
  exact ⟨fun bad => (RelationalTail.split bad v).elim (r v x l x') (t y v y' b),
    fun bad => (RelationalTail.split bad v).elim (t v y b y') (r x v x' l)⟩

#print axioms possible
#print axioms ordered
#print axioms rational
#print axioms approximate
#print axioms supply
#print axioms cauchy
#print axioms criterion
#print axioms tests
#print axioms agreement
#print axioms converge
end GridReadout
