import FixedBox
set_option autoImplicit false
namespace FreeReflection
open FreeSeam
open RelationalTail (Sep)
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

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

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

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)


variable {G H J : Graph} {v w : Value} {n : Nat}
open PiecewiseMesh (pair assemble)
open FreePlan (Regular)
open RelationalTail (lower_cutoff)

-- Any dense graph on the full interval supplies a dense graph on a
-- positive-length subinterval if its open interior outputs are retained.
-- This does not require any particular value at the two boundaries.
theorem interior (d : Dense J a c) (ax : le a x) (xy : lt x y) (yc : le y c)
    (e : ∀ t v, lt x t → lt t y → J t v → G t v) : Dense G x y := by
  intro t p q xt ty pt tq
  obtain ⟨l,xl,pl,f⟩ : ∃ l, le x l ∧ le p l ∧ (l=x ∨ l=p) := by
    by_cases h : x.v*p.d<p.v*x.d
    · exact ⟨p,weak h,refl _,.inr rfl⟩
    exact ⟨x,refl _,order h,.inl rfl⟩
  obtain ⟨u,uy,uq,g⟩ := BoundedSeam.smaller y q
  have lu : lt l u := by
    rcases f with rfl|rfl <;> rcases g with rfl|rfl
    · exact xy
    · exact tl xt tq
    · exact tt pt ty
    exact tt pt (weak tq)
  obtain ⟨s,ls,su⟩ := (CutHost.rat u).core.left l lu
  obtain ⟨z,v,_,_,lz,zu,h⟩ := d s l u (trans ax (trans xl (weak ls)))
    (trans (weak su) (trans uy yc)) ls su
  have xz := tl xl lz
  have zy := tt zu uy
  exact ⟨z,v,weak xz,weak zy,tl pl lz,tt zu uq,e z v xz zy h⟩

theorem support (ab : lt a b) (bc : lt b c) (s : Supply (base (glue b G H) a c)) :
    Supply (base G a b) ∧ Supply (base H b c) := by
  have d := (MixedCriterion.support s).2
  have l : Dense G a b := by
    apply interior d (refl _) ab (weak bc)
    rintro x v _ xb (⟨_,h⟩|⟨bx,_⟩)
    · exact h
    exact False.elim (noLt bx xb)
  have r : Dense H b c := by
    apply interior d (weak ab) bc (refl _)
    rintro x v bx _ (⟨xb,_⟩|⟨_,h⟩)
    · exact False.elim (noLt xb bx)
    exact h
  have h := FreeAddition.exact (weak ab) (weak bc) l r
  exact ⟨fun n => let ⟨x,_,v,_⟩ := h n; ⟨x,v⟩,
    fun n => let ⟨_,y,_,v,_⟩ := h n; ⟨y,v⟩⟩

-- Keep exact rational tags and the subdivision, changing only its mesh certificate.
theorem weaken (hi : 0<i) (ik : i≤k) (e : Block G a c k x y v) :
    Block G a c i x y v := by
  obtain ⟨_,h⟩ := e
  induction h with
  | @leaf x y t xy fine tag =>
    obtain ⟨z,az,zc,g,w⟩ := tag
    refine ⟨.leaf xy (fun bad => fine (promote hi ik bad)),.leaf ⟨z,az,zc,g,?_⟩⟩
    intro p xp py
    obtain ⟨l,r⟩ := w p xp py
    exact ⟨fun bad => l (promote hi ik bad),fun bad => r (promote hi ik bad)⟩
  | join _ _ l r => exact FreeSeam.join l r

theorem flatten (ab : le a b) (bc : le b c)
    (e : Late (pair (base G a b) (base H b c)) n v) :
    base (glue b G H) a c n v := by
  obtain ⟨m,nm,x,y,⟨i,mi,p⟩,⟨j,mj,q⟩,rfl⟩ := e
  have g := stageLe (Nat.le_trans nm mi)
  have h := stageLe (Nat.le_trans nm mj)
  exact FreeSeam.join (embedL bc (weaken (positive n) g p))
    (embedR ab (weaken (positive n) h q))

theorem reflect (ab : lt a b) (bc : lt b c) (s : Supply (base (glue b G H) a c))
    (h : Cauchy (base (glue b G H) a c)) : Regular G a b ∧ Regular H b c := by
  obtain ⟨l,r⟩ := support ab bc s
  have both : Cauchy (pair (base G a b) (base H b c)) := by
    intro k hk
    obtain ⟨n,f⟩ := h k hk
    exact ⟨n,fun x y e g => f x y ⟨n,Nat.le_refl _,flatten (weak ab) (weak bc) e⟩
      ⟨n,Nat.le_refl _,flatten (weak ab) (weak bc) g⟩⟩
  obtain ⟨p,q⟩ := PiecewiseMesh.separate (PiecewiseMesh.supply.mpr ⟨l,r⟩) both
  exact ⟨FixedBox.regular.mpr ⟨ab,l,p⟩,FixedBox.regular.mpr ⟨bc,r,q⟩⟩

theorem criterion (ab : lt a b) (bc : lt b c) :
    Regular (glue b G H) a c ↔ Regular G a b ∧ Regular H b c :=
  ⟨fun h => reflect ab bc h.2.1 h.2.2.1,fun ⟨g,h⟩ => (FreePlan.join g h).1⟩

#print axioms interior
#print axioms support
#print axioms weaken
#print axioms flatten
#print axioms reflect
#print axioms criterion

open PiecewiseMesh (Plan Each Integrable)
open CutShape (IsCut)

-- The same finite plan, but ignoring its individual step corrections:
-- those change the integral, not existence. Every underlying graph is
-- now sampled on one global grid with no alignment requirements.
def graph : {x y : Value} → Plan x y → Graph
  | _,_,.leaf G _ => G
  | _,_,@Plan.join _ b _ P Q => glue b (graph P) (graph Q)

def Strict (P : Plan a c) := Each (fun _ x y => lt x y) P

theorem ordered (P : Plan a c) (h : Strict P) : lt a c := by
  induction P with
  | leaf _ _ => exact h
  | join _ _ l r => exact tt (l h.1) (weak (r h.2))

theorem tree (P : Plan a c) (h : Strict P) :
    Regular (graph P) a c ↔ Integrable P := by
  induction P with
  | leaf G F =>
    exact ⟨fun e => ⟨e.2.1,e.2.2.1⟩,
      fun ⟨s,c⟩ => FixedBox.regular.mpr ⟨h,s,c⟩⟩
  | join P Q l r =>
    exact (criterion (ordered P h.1) (ordered Q h.2)).trans (and_congr (l h.1) (r h.2))

-- F can be any finite global signed step correction. No pointwise
-- agreement of the two graphs at shared endpoints is required.
theorem unaligned (P : Plan a c) (h : Strict P) (F : Step a c) :
    (Supply (mixed (graph P) F) ∧ IsCut (mixed (graph P) F)) ↔ Integrable P := by
  apply MixedCriterion.cuts.trans
  apply Iff.trans _ (tree P h)
  exact ⟨fun ⟨s,d⟩ => FixedBox.by_cut.mpr ⟨ordered P h,s,d⟩,
    fun r => (FixedBox.by_cut.mp r).2⟩

theorem alignment (P : Plan a c) (h : Strict P) (F : Step a c) :
    (Supply (mixed (graph P) F) ∧ IsCut (mixed (graph P) F)) ↔
    (Supply (PiecewiseMesh.readout P) ∧ IsCut (PiecewiseMesh.readout P)) :=
  (unaligned P h F).trans (PiecewiseMesh.cuts P).symm

#print axioms ordered
#print axioms tree
#print axioms unaligned
#print axioms alignment
end FreeReflection
