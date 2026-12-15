import UniqueCellProducer2240
import DirectMonotoneCell2245
import QuadraticCanonical2245
import RootPanelRecode2240
import DoubleRootCompleted2245
import FiniteRootCardinality2235
set_option autoImplicit false
namespace CoefficientPole.QuadraticDispatch2245
open ModulusZone (Value)
open MasonGuardRational (read)
open MasonGeneralRationalABC (Row)
open BernsteinRawQuadratic (row)
open RawQuadraticVertex2210 (vertex)
open NamedRootUniquenessInterface2225 (Isolated)
open NamedRootPanel2235 (Panel stock)
open WindowSlope (le)

instance (a b : Value) : Decidable (le a b) := by unfold le; infer_instance

/-- Exactly one of the two inequalities for a contained vertex can fail.
    Ordered rational endpoints therefore determine the correct wing without
    comparing a completed root to the vertex. -/
def withVertexZero (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (atZero : le a (vertex l q N) → le (vertex l q N) b →
      (read (row c l q z Z) (vertex l q N)).v=0 → Isolated (row c l q z Z) a b) :
    Panel (row c l q z Z) a b :=
  if L : le a (vertex l q N) then
    if R : le (vertex l q N) b then
      if S : (read (row c l q z Z) (vertex l q N)).v=0 then .isolated O (atZero L R S)
      else UniqueCellProducer2240.splitAtNonzeroVertex c l q z Z N a b L R S
    else UniqueCellProducer2240.compile _ _ _ O
      (UniqueCellProducer2240.leftUnique c l q z Z N a b O (Int.le_of_lt (Int.lt_of_not_ge R)))
  else UniqueCellProducer2240.compile _ _ _ O
    (UniqueCellProducer2240.rightUnique c l q z Z N a b O (Int.le_of_lt (Int.lt_of_not_ge L)))

theorem boundWith (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (atZero : le a (vertex l q N) → le (vertex l q N) b →
      (read (row c l q z Z) (vertex l q N)).v=0 → Isolated (row c l q z Z) a b) :
    stock (withVertexZero c l q z Z N a b O atZero)≤2 := by
  unfold withVertexZero
  split
  · split
    · split
      · exact Nat.le_succ 1
      · simp only [UniqueCellProducer2240.splitAtNonzeroVertex,NamedRootPointPanel2235.pointSplit,
          NamedRootPanel2235.stock,UniqueCellProducer2240.compile]
        exact Nat.add_le_add (UniqueCellProducer2240.stockBound _ _ _ _ _ _)
          (UniqueCellProducer2240.stockBound _ _ _ _ _ _)
    · exact Nat.le_trans (UniqueCellProducer2240.stockBound _ _ _ _ _ _) (Nat.le_succ 1)
  · exact Nat.le_trans (UniqueCellProducer2240.stockBound _ _ _ _ _ _) (Nat.le_succ 1)

theorem isolateRepeated (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (L : le a (vertex l q N)) (R : le (vertex l q N) b) (D : l*l=4*q*c) :
    Isolated (row c l q z Z) a b :=
  NamedRootUniquenessInterface2225.isolatedOfRoot _ _ _
    ⟨_,DoubleRootAudit2240.double_root_present _ a b c l q rfl N D ⟨L,R⟩⟩
    (DoubleRootCompleted2245.unique c l q z N Z D a b O)

def withDiscriminant (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (H : (read (row c l q z Z) (vertex l q N)).v=0 → l*l=4*q*c) :
    Panel (row c l q z Z) a b :=
  withVertexZero c l q z Z N a b O (fun L R T => isolateRepeated c l q z Z N a b O L R (H T))

theorem repeatedCount (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (D : l*l=4*q*c) (L : le a (vertex l q N)) (R : le (vertex l q N) b)
    (H : (read (row c l q z Z) (vertex l q N)).v=0 → l*l=4*q*c) :
    stock (withDiscriminant c l q z Z N a b O H)=1 := by
  have F := DoubleRootAudit2240.every_rational_root_vertex (row c l q z Z) c l q rfl N D
    (vertex l q N)
  have E := F.mpr rfl
  unfold withDiscriminant withVertexZero
  rw [dif_pos L,dif_pos R,dif_pos E]
  rfl

def compile (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b) :
    Panel (row c l q z Z) a b :=
  letI : Decidable (PoleFixture.In a b (vertex l q N)) := by unfold PoleFixture.In le; infer_instance
  if D : l*l=4*q*c then
    if I : PoleFixture.In a b (vertex l q N) then
      .isolated O (isolateRepeated c l q z Z N a b O I.1 I.2 D)
    else .empty O (fun H => I ((DoubleRootCompleted2245.iffInside c l q z N Z D a b O).mp H))
  else
    if L : le a (vertex l q N) then
      if R : le (vertex l q N) b then
        DirectMonotoneCell2245.splitFast c l q z Z N a b L R (fun S =>
          D (Int.eq_of_sub_eq_zero ((QuadraticCanonical2245.vertex_zero_iff _ c l q rfl N).mp S)))
      else DirectMonotoneCell2245.direct _ a b O
        (DirectMonotoneCell2245.left c l q z Z N a b (Int.le_of_lt (Int.lt_of_not_ge R)))
    else DirectMonotoneCell2245.direct _ a b O
      (DirectMonotoneCell2245.right c l q z Z N a b (Int.le_of_lt (Int.lt_of_not_ge L)))

private theorem directBound (p : Row) (a b : Value) (O : le a b)
    (H : DirectMonotoneCell2245.Monotone p a b) :
    stock (DirectMonotoneCell2245.direct p a b O H)≤1 := by
  rw [DirectMonotoneCell2245.exactEndpointCount]
  split <;> decide

theorem stockBound (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b) :
    stock (compile c l q z Z N a b O)≤2 := by
  unfold compile
  split
  · split
    · exact Nat.le_succ 1
    · exact Nat.zero_le _
  · split
    · split
      · simp only [DirectMonotoneCell2245.splitFast,NamedRootPointPanel2235.pointSplit,stock]
        exact Nat.add_le_add (directBound _ _ _ _ _) (directBound _ _ _ _ _)
      · exact Nat.le_trans (directBound _ _ _ _ _) (Nat.le_succ 1)
    · exact Nat.le_trans (directBound _ _ _ _ _) (Nat.le_succ 1)

theorem doubleCount (c l q z : Int) (Z : 0<z) (N : q≠0) (a b : Value) (O : le a b)
    (D : l*l=4*q*c) :
    (stock (compile c l q z Z N a b O)=1 ↔ PoleFixture.In a b (vertex l q N)) ∧
    (stock (compile c l q z Z N a b O)=0 ↔ ¬ PoleFixture.In a b (vertex l q N)) := by
  unfold compile
  rw [dif_pos D]
  split <;> simp_all [stock]

def original (p : Row) (c l q : Int) (N : q≠0)
    (H : (CompactEagerFTC.compact p).num=[c,l,q]) (a b : Value) (O : le a b) : Panel p a b :=
  RootPanelRecode2240.recode (QuadraticCanonical2245.canonicalRead p c l q H)
    (compile c l q _ (CompactEagerFTC.positive p) N a b O)

theorem originalCount (p : Row) (c l q : Int) (N : q≠0)
    (H : (CompactEagerFTC.compact p).num=[c,l,q]) (a b : Value) (O : le a b) :
    stock (original p c l q N H a b O)≤2 ∧
      Nonempty (FiniteRootCardinality2235.Panel p a b (stock (original p c l q N H a b O))) := by
  refine ⟨?_,FiniteRootCardinality2235.fromTree _⟩
  unfold original
  rw [RootPanelRecode2240.stockEq]
  exact stockBound _ _ _ _ _ _ _ _ _

def dispatch (p : Row) (a b : Value) (O : le a b) : Option (Panel p a b) :=
  match H : (CompactEagerFTC.compact p).num with
  | [c,l,q] => if N : q≠0 then some (original p c l q N H a b O) else none
  | _ => none

theorem dispatchExact (p : Row) (a b : Value) (O : le a b) (c l q : Int)
    (N : q≠0) (H : (CompactEagerFTC.compact p).num=[c,l,q]) :
    dispatch p a b O = some (original p c l q N H a b O) := by
  unfold dispatch
  split
  · rename_i c' l' q' E
    have J := E.symm.trans H
    simp only [List.cons.injEq] at J
    obtain ⟨rfl,rfl,rfl,_⟩ := J
    rw [dif_pos N]
  · rename_i J
    exact (J c l q H).elim

theorem succeedsAtDegreeTwo (p : Row) (a b : Value) (O : le a b)
    (D : ListDegree.lastDegree p.num=some 2) :
    ∃ T : Panel p a b, dispatch p a b O=some T ∧ stock T≤2 := by
  obtain ⟨c,l,q,H,N⟩ := QuadraticCanonical2245.recognizes p D
  exact ⟨_,dispatchExact p a b O c l q N H,(originalCount p c l q N H a b O).1⟩

private def touch : Row := ⟨[1,-4,4,0,0],-3,by decide⟩
private def zero := MovingWindow.atom 0
private def half : Value := ⟨1,2,by decide⟩
theorem touchTests :
    (dispatch touch zero half (by decide)).map stock=some 1 ∧
    (dispatch touch zero zero (by decide)).map stock=some 0 := by decide

private def two : Row := ⟨[1,-8,8,0],1,by decide⟩
private def noneRow : Row := ⟨[1,0,1],1,by decide⟩
private def one := MovingWindow.atom 1
theorem simpleTests :
    (dispatch two zero one (by decide)).map stock=some 2 ∧
    (dispatch noneRow zero one (by decide)).map stock=some 0 := by decide

#print axioms succeedsAtDegreeTwo
#print axioms simpleTests
#print axioms compile
#print axioms originalCount
#print axioms doubleCount
#print axioms dispatchExact
#print axioms touchTests
#print axioms isolateRepeated
#print axioms withDiscriminant
#print axioms repeatedCount
#print axioms withVertexZero
#print axioms boundWith
end CoefficientPole.QuadraticDispatch2245
