import RationalProgramFTC
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}

open GaugeBalls (low high)
open WindowRate (rate secant)
private theorem shift {x y : Int} (g : x<y) (z : Int) : z+x<z+y := by
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
  exact (gap _ _).mp g

theorem nested (hk : 0<k) (v : Value) :
    lt (low v _ hk) (low v _ (mulPos (positive 1) hk)) ∧
    lt (high v _ (mulPos (positive 1) hk)) (high v _ hk) := by
  have j := ltScale (mulPos hk (mulPos v.pos v.pos)) (show (1:Int)<2 by decide)
  rw [timesComm _ 1,Int.one_mul,timesComm _ 2] at j
  have p : -(2*(k*(v.d*v.d)))< -(k*(v.d*v.d)) := by
    apply (gap _ _).mpr
    rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
    exact (gap _ _).mp j
  dsimp only [lt,low,high]
  rw [subTimes,subTimes,distributeLeft,distributeLeft,Int.sub_eq_add_neg,Int.sub_eq_add_neg]
  simp only [slide,switch,timesComm] at j p ⊢
  exact ⟨shift p _,shift j _⟩

def Bracket (k : Int) (hk : 0<k) (v : Value) (R : RelationalTail.Family) :=
  Lower R (low v k hk) ∧ Upper R (high v k hk)

theorem local_patch (g : Samples G a b f) (h : Safe a b f) (hk : 0<k)
    (e : In a b t) (l : lt p t) (r : lt t q) (small : ¬Sep (need a b f k) p q) :
    WindowRate.Patch G a b p q (low (eval f t) _ hk) (high (eval f t) _ hk) := by
  intro x v u w i j sample
  obtain ⟨d,m⟩ := modulus h hk
  have z : Near (need a b f k) x t :=
    ⟨fun s => small (CutMesh.left d (weak i) (CutMesh.right d (weak r) s)),
      fun s => small (CutMesh.left d (weak l) (CutMesh.right d (weak j) s))⟩
  obtain ⟨s,t'⟩ := (GaugeBalls.interval hk).mpr (m _ _ ⟨u,w⟩ e z)
  have y := g.2 _ _ ⟨u,w⟩ sample
  exact ⟨GaugeReplay.carryLe rfl y.symm (weak s),GaugeReplay.carryLe y.symm rfl (weak t')⟩

theorem bracket (ab : lt a b) (g : Samples G a b f) (h : Safe a b f)
    (hk : 0<k) (e : In a b t) (l : lt p t) (r : lt t q)
    (small : ¬Sep (need a b f (2*k)) p q) :
    ∀ X Y, Span a b X Y → X.L p → Y.U q →
      Bracket k hk (eval f t) (rate G a b X Y) ∧
      ∀ Z, Span a b Z X → Bracket k hk (eval f t) (secant G a b Z X Y) := by
  intro X Y u x y
  obtain ⟨s,c,_⟩ := arbitrary ab g h
  have w := local_patch g h (mulPos (positive 1) hk) e l r small
  obtain ⟨j,m⟩ := nested hk (eval f t)
  obtain ⟨i,o⟩ := WindowRate.bracket (WindowRate.restriction s c u) w x y j m
  exact ⟨⟨i,o⟩,fun Z z => ⟨(WindowRate.transport s c u z _).1.mp i,
    (WindowRate.transport s c u z _).2.mp o⟩⟩


theorem produce (ab : lt a b) (h : verify a b s f = true)
    (i : Inside a b T) (hk : 0<k) :
    ∃ p q t, T.L p ∧ T.U q ∧ In a b t ∧ lt p t ∧ lt t q ∧
      (¬Sep (need a b f (2*k)) p q) ∧
      ∀ X Y, Span a b X Y → X.L p → Y.U q →
        Bracket k hk (eval f t) (rate (graph f) a b X Y) ∧
        ∀ Z, Span a b Z X → Bracket k hk (eval f t) (secant (graph f) a b Z X Y) := by
  have v := sound h
  obtain ⟨_,l⟩ := T.left
  obtain ⟨_,r⟩ := T.right
  obtain ⟨p,q,u,w,d⟩ := CutMesh.narrow T.core l r (modulus v (mulPos (positive 1) hk)).1
  obtain ⟨t,m,n,x,y,_⟩ := IntrinsicCharts.common (weak ab) T.core i.1 i.2 u w u w
  exact ⟨p,q,t,u,w,⟨m,n⟩,x,y,d,bracket ab (full a b f) v hk ⟨m,n⟩ x y d⟩

#print axioms produce
#print axioms nested
#print axioms local_patch
#print axioms bracket
end RationalProgram
