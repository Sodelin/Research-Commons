import BisectionBadPath2155
import BernsteinNamedCompact2150
import BernsteinDyadicCenter2155
set_option autoImplicit false
namespace CoefficientPole.BernsteinClassicalCompact2155
open ModulusZone (Value)
open RelationalTail (Family mid)
open NamedContinuity (Center)
open MetricChart (Close)
open NamedGraph (constant)
open BernsteinNamedCompact2150 (PointApart Budget localBudget combine)
open BernsteinLocalMargin2140 (NamedAway named_away_iff)
open WindowSlope (le)
open MasonGeneralRationalABC (Row)

def Finite (Good : Family × Int → Prop) (a b : Value) : Prop :=
  ∃ L : List (Family × Int), (∀ B ∈ L, Good B) ∧
    ∀ t, PoleFixture.In a b t → ∃ B ∈ L, Close B.2 B.1 (constant t)

theorem merge (Good : Family × Int → Prop) (x y : Value)
    (L : Finite Good x (mid x y)) (R : Finite Good (mid x y) y) : Finite Good x y := by
  obtain ⟨L,GL,CL⟩ := L
  obtain ⟨R,GR,CR⟩ := R
  refine ⟨L++R,?_ ,?_⟩
  · intro B E
    exact (List.mem_append.mp E).elim (GL B) (GR B)
  · intro t I
    by_cases H : le t (mid x y)
    · obtain ⟨B,E,N⟩ := CL t ⟨I.1,H⟩
      exact ⟨B,List.mem_append.mpr (.inl E),N⟩
    · have H' : le (mid x y) t := by
        unfold le at H ⊢
        omega
      obtain ⟨B,E,N⟩ := CR t ⟨H',I.2⟩
      exact ⟨B,List.mem_append.mpr (.inr E),N⟩

theorem finite {a b : Value} (AB : le a b) (bar : GaugeBar.Bar a b)
    (Good : Family × Int → Prop)
    (h : ∀ X : Family, Center a b X → ∃ m : Int, 0<m ∧ Good (X,m)) :
    Finite Good a b := by
  apply bar (Finite Good) (merge Good)
  intro l r H
  let X := BernsteinDyadicCenter2155.name l r
  obtain ⟨m,M,G⟩ := h X (BernsteinDyadicCenter2155.center H AB)
  obtain ⟨i,I⟩ := BernsteinDyadicCenter2155.cell_close H AB M
  refine ⟨i,[(X,m)],?_ ,?_⟩
  · intro B E
    have eq : B=(X,m) := List.mem_singleton.mp E
    exact eq.symm ▸ G
  · intro t T
    exact ⟨(X,m),List.mem_cons_self,I t T⟩

theorem uniformWithBar (p : Row) {a b : Value} (AB : le a b) (bar : GaugeBar.Bar a b)
    (h : PointApart p a b) : ∃ k : Int, 0<k ∧ NamedAway p a b k := by
  obtain ⟨L,GL,CL⟩ := finite AB bar (Budget p a b) (fun X CX => by
    obtain ⟨m,M⟩ := localBudget p AB h CX
    exact ⟨m,M.2.1,M⟩)
  obtain ⟨k,K,U⟩ := combine p a b L GL
  refine ⟨k,K,(named_away_iff p a b k).mpr ?_⟩
  intro t I
  obtain ⟨B,E,N⟩ := CL t I
  exact U B E t I N

theorem uniform (p : Row) {a b : Value} (AB : le a b) (h : PointApart p a b) :
    ∃ k : Int, 0<k ∧ NamedAway p a b k :=
  uniformWithBar p AB (BisectionBadPath2155.classical_bar a b) h

theorem ordinary (p : Row) {a b : Value} (AB : le a b) (h : PointApart p a b)
    (cs : List Value) : RawPointFTC.Ordinary p a b cs := by
  obtain ⟨k,K,U⟩ := uniform p AB h
  exact BernsteinNamedFTC2145.ordinary K U AB cs

#print axioms finite
#print axioms uniformWithBar
#print axioms uniform
#print axioms ordinary
end CoefficientPole.BernsteinClassicalCompact2155
