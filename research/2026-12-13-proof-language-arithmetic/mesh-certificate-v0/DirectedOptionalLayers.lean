import OptionalLayers
import OrdinaryDirectedUnion
import OrdinaryStripCover
import OrdinaryDenseEdits
set_option autoImplicit false
namespace DirectedOptionalLayers
open ModulusZone (Value)
open RationalDensity (Graph)
open OptionalLayers (Layer)
open OrdinaryTag (Sum ordinary)
open RelationalTail (Supply Late Cauchy Sep lower_cutoff)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open ConservativeTags (translate)
open MovingWindow (atom Near)
open EndpointMotion (add)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open NamedGraph (Agree)
variable {G J K : Graph} {a b x y z : Value}

def stage (G : Graph) (ds : Nat → Layer) : Nat → Graph
  | 0 => G
  | n+1 => translate (stage G ds n) (ds n).defect

def union (G : Graph) (ds : Nat → Layer) : Graph :=
  fun t v => ∃ n,stage G ds n t v

private theorem step (d : Layer) : ∀ t v, G t v → translate G d.defect t v := by
  intro t v p
  refine ⟨v,atom 0,p,d.zero t,?_⟩
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [zeroTimes,Int.add_zero,one,one]

theorem monotone (ds : Nat → Layer) {m n : Nat} (h : m≤n) :
    ∀ t v, stage G ds m t v → stage G ds n t v := by
  induction h with
  | refl => exact fun _ _ p=>p
  | @step n _ ih => exact fun t v p => step (ds n) t v (ih t v p)

private theorem map_sum (f : ∀ t v, G t v → J t v) {k : Int} (r : Sum G k x y z) :
    Sum J k x y z := by
  induction r with
  | leaf lt fine l r e => exact .leaf lt fine l r (f _ _ e)
  | join _ _ l r => exact .join l r

private theorem map_late (f : ∀ t v, G t v → J t v) {i : Nat} (r : Late (ordinary G a b) i z) :
    Late (ordinary J a b) i z := by
  obtain ⟨n,hi,u⟩ := r
  exact ⟨n,hi,map_sum f u⟩

theorem directed (ds : Nat → Layer) : OrdinaryDirectedUnion.Directed (stage G ds) :=
  fun m n=>⟨m+n,monotone ds (Nat.le_add_right _ _),monotone ds (Nat.le_add_left _ _)⟩

theorem extraction (ds : Nat → Layer) {k : Int} (r : Sum (union G ds) k x y z) :
    ∃ n, Sum (stage G ds n) k x y z :=
  (OrdinaryDirectedUnion.capture (stage G ds) (directed ds)).mp r

theorem late_equiv (ds : Nat → Layer) {i : Nat} :
    Late (ordinary (union G ds) a b) i z ↔ ∃ n, Late (ordinary (stage G ds n) a b) i z :=
  OrdinaryDirectedUnion.capture_late (stage G ds) (directed ds) i z

def UniformCauchy (G : Graph) (ds : Nat → Layer) (a b : Value) :=
  OrdinaryDirectedUnion.Uniform (stage G ds) a b

theorem cauchy_iff (ds : Nat → Layer) :
    Cauchy (ordinary (union G ds) a b) ↔ UniformCauchy G ds a b :=
  OrdinaryDirectedUnion.cauchy_iff (stage G ds) (directed ds)

theorem integrate_iff (g : Integrates G a b) (ds : Nat → Layer) :
    Integrates (union G ds) a b ↔ UniformCauchy G ds a b :=
  OrdinaryDirectedUnion.cut_iff (stage G ds) (directed ds) 0 g.1

theorem prefixes (g : Integrates G a b) (ds : Nat → Layer) (u : Integrates (union G ds) a b) (n : Nat) :
    Integrates (stage G ds n) a b := by
  have s : Supply (ordinary (stage G ds n) a b) := by
    intro i
    obtain ⟨v,p⟩ := g.1 i
    exact ⟨v,map_late (monotone ds (Nat.zero_le _)) p⟩
  have h := (integrate_iff g ds).mp u
  exact ⟨s,CleanCut.cut s (fun j hj=>let ⟨i,p⟩ := h j hj; ⟨i,p n⟩)⟩

def UniformBaseline (G : Graph) (ds : Nat → Layer) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ i : Nat, ∀ n v w,
    Late (ordinary (stage G ds n) a b) i v → Late (ordinary G a b) i w → Near j v w

theorem uniform_baseline (g : Integrates G a b) (ds : Nat → Layer) :
    UniformCauchy G ds a b ↔ UniformBaseline G ds a b := by
  constructor
  · intro h j hj
    obtain ⟨i,p⟩ := h j hj
    refine ⟨i,fun n v w hv hw=>?_⟩
    have q := map_late (monotone ds (Nat.zero_le n)) hw
    exact ⟨p n w v q hv,p n v w hv q⟩
  intro h j hj
  obtain ⟨i,p⟩ := h (2*j) (mulPos (show (0:Int)<2 from positive 1) hj)
  obtain ⟨v,hv⟩ := g.1 i
  refine ⟨i,fun n x y hx hy=>?_⟩
  have u := p n x v hx hv
  have w := p n y v hy hv
  exact (TubeAtlas.near_join w ⟨u.2,u.1⟩).1

theorem conservation (g : Integrates G a b) (ds : Nat → Layer) (u : Integrates (union G ds) a b) :
    SameTests G (union G ds) a b := by
  have p := (uniform_baseline g ds).mp ((integrate_iff g ds).mp u)
  have e : Agree (ordinary G a b) (ordinary (union G ds) a b) := by
    constructor <;> intro j hj <;> obtain ⟨i,f⟩ := p j hj <;> refine ⟨i,?_⟩
    · intro x y hx hy
      obtain ⟨n,h⟩ := (late_equiv ds).mp hy
      exact (f n y x h hx).1
    intro x y hx hy
    obtain ⟨n,h⟩ := (late_equiv ds).mp hx
    exact (f n x y h hy).2
  exact FixedSorted.both g.1 u.1 e

#print axioms monotone
#print axioms extraction
#print axioms late_equiv
#print axioms cauchy_iff
#print axioms integrate_iff
#print axioms prefixes
#print axioms uniform_baseline
#print axioms conservation

open OrdinaryFootprint (ink Vanishes)
open OrdinaryDenseEdits (site listed flat amended)
open OrdinaryStripCover (Head)

def rectangle (s : Nat → Int) (N L : Nat) (t : Value) :=
  ∃ d, d<N ∧ ∃ i, i<L ∧ Same t (site (s i) d)

theorem rectangle_vanishes (s : Nat → Int) (N L : Nat) :
    Vanishes (rectangle s N L) a b := by
  induction N with
  | zero =>
    apply OrdinaryStripCover.cover
    intro j hj
    exact ⟨1,positive 0,[],fun _ ⟨d,h,_⟩=>False.elim (Nat.not_lt_zero d h),
      fun e=>noLt (refl _) (RelationalTail.pos hj e)⟩
  | succ n ih =>
    apply OrdinaryStripCover.union ih (OrdinaryStripCover.head (fun i=>site (s i) n) L)
    rintro t ⟨d,hd,i,hi,e⟩
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with
    | inl h => exact .inr ⟨i,hi,h ▸ e⟩
    | inr h => exact .inl ⟨d,h,i,hi,e⟩

def signs (n : Nat) (t : Value) :=
  rectangle Int.ofNat (n+1) (n+1) t ∨ rectangle Int.negSucc (n+1) (n+1) t

theorem signs_vanishes (n : Nat) : Vanishes (signs n) a b :=
  OrdinaryStripCover.union (rectangle_vanishes Int.ofNat _ _) (rectangle_vanishes Int.negSucc _ _) (fun _ e=>e)

def marks (n : Nat) : Layer where
  defect := ink (signs n)
  zero := fun _=>.inl rfl

theorem marks_cover (t : Value) : ∃ n, signs n t := by
  obtain ⟨v,d,e⟩ := OrdinaryDenseEdits.rational_listed t
  cases v with
  | ofNat i =>
    refine ⟨d+i,.inl ⟨d,?_,i,?_,e⟩⟩
    · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
  | negSucc i =>
    refine ⟨d+i,.inr ⟨d,?_,i,?_,e⟩⟩
    · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

theorem all_prefixes_good (ab : CutAudit.lt a b) (g : Integrates G a b) (n : Nat) :
    Integrates (stage G marks n) a b := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have d := (OrdinaryFootprint.exact_criterion _ ab).mpr (signs_vanishes n)
    exact (ConservativeTags.sufficient (marks n).zero ih (MixedCriterion.law d)).1

private theorem neutralL (x : Value) : Same (add (atom 0) x) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  have one (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [zeroTimes,Int.one_mul,comm 0,Int.add_zero,one]

theorem includes_dense (t v : Value) (g : amended t v) : union (flat (atom 0)) marks t v := by
  cases g with
  | inl e => exact ⟨0,e⟩
  | inr h =>
    obtain ⟨n,ns⟩ := marks_cover t
    have p : stage (flat (atom 0)) marks n t (atom 0) := monotone marks (Nat.zero_le n) t (atom 0) rfl
    exact ⟨n+1,atom 0,atom 1,p,.inr ⟨ns,rfl⟩,AdjacentSplice.same_trans h.2 (neutralL (atom 1)).symm⟩

theorem counterexample :
    (∀ n, Integrates (stage (flat (atom 0)) marks n) (atom 0) (atom 1)) ∧
      ¬Integrates (union (flat (atom 0)) marks) (atom 0) (atom 1) := by
  have ab : CutAudit.lt (atom 0) (atom 1) := by change (0:Int)<1; decide
  have g : Integrates (flat (atom 0)) (atom 0) (atom 1) :=
    ⟨OrdinaryTag.supply.mpr ⟨ab,fun t p q l r u v=>⟨t,atom 0,l,r,u,v,rfl⟩⟩,OrdinaryDenseEdits.flat_cut⟩
  refine ⟨all_prefixes_good ab g,?_⟩
  intro h
  obtain ⟨s,cn⟩ := OrdinaryDenseEdits.dense_edits_destroy_cut
  have c := MixedCriterion.law h.2
  apply cn
  apply CleanCut.cut s
  intro j hj
  obtain ⟨m,f⟩ := c j hj
  exact ⟨m,fun x y hx hy=>f x y (map_late includes_dense hx) (map_late includes_dense hy)⟩

#print axioms rectangle_vanishes
#print axioms all_prefixes_good
#print axioms includes_dense
#print axioms counterexample
end DirectedOptionalLayers
