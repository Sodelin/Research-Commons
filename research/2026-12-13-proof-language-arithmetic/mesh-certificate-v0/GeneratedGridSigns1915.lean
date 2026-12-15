import FixedScaleGuardScan1910
import RationalSignTransport1910
set_option autoImplicit false
namespace GeneratedGridSigns
open ModulusZone (Value)
open WindowSlope (le)
open PoleFixture (In)
open MovingWindow (Near)
open RelationalTail (Sep)
open RationalProgram (Form Safe Away eval need modulus)
open StepMesh (Grid ordered)
open FixedScaleGuardScan (sample sample_inside)
open SignedOrderCore PairArithmetic
variable {a b x y z : Value} {m k : Int} {f : Form}

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have w := scale x.pos q
  apply unscale y.pos
  simp only [slide,switch,timesComm] at v w ⊢
  exact tri v w

theorem nearby (g : Grid m a b) (M : 0<m) (X : In a b x) :
    ∃ t, t ∈ sample g ∧ Near m x t := by
  induction g with
  | @leaf a b ab small =>
    exact ⟨a,.head _,⟨fun q => noLt X.1 (RelationalTail.pos M q),
      fun q => small (CutMesh.right M X.2 q)⟩⟩
  | @join a b c L R ihL ihR =>
    by_cases H : x.v*b.d<b.v*x.d
    · obtain ⟨t,T,N⟩ := ihL ⟨X.1,weak H⟩
      exact ⟨t,List.mem_append.mpr (.inl T),N⟩
    obtain ⟨t,T,N⟩ := ihR ⟨order H,X.2⟩
    exact ⟨t,List.mem_append.mpr (.inr T),N⟩

theorem sample_opposed (h : Safe a b f) (K : 0<k)
    (g : Grid (need a b f k) a b)
    (X : In a b x) (Y : In a b y)
    (xn : (eval f x).d ≤ k*(-(eval f x).v)) (yp : (eval f y).d ≤ k*(eval f y).v) :
    ∃ u v, u ∈ sample g ∧ v ∈ sample g ∧
      In a b u ∧ In a b v ∧ (eval f u).v < 0 ∧ 0 < (eval f v).v := by
  have ⟨M,H⟩ := modulus h K
  obtain ⟨u,U,A⟩ := nearby g M X
  obtain ⟨v,V,B⟩ := nearby g M Y
  have hu := sample_inside g U
  have hv := sample_inside g V
  have ⟨N,P⟩ := RationalSignTransport.opposed K xn yp (H _ _ X hu A) (H _ _ Y hv B)
  exact ⟨u,v,U,V,hu,hv,N,P⟩

def detects (f : Form) {a b : Value} (g : Grid m a b) : Bool :=
  (sample g).any (fun x => decide ((eval f x).v<0)) &&
  (sample g).any (fun x => decide (0<(eval f x).v))

theorem observed (h : Safe a b f) (K : 0<k)
    (g : Grid (need a b f k) a b)
    (X : In a b x) (Y : In a b y)
    (xn : (eval f x).d ≤ k*(-(eval f x).v)) (yp : (eval f y).d ≤ k*(eval f y).v) :
    detects f g = true := by
  obtain ⟨u,v,U,V,_,_,N,P⟩ := sample_opposed h K g X Y xn yp
  unfold detects
  rw [List.any_eq_true.mpr ⟨u,U,decide_eq_true N⟩,
    List.any_eq_true.mpr ⟨v,V,decide_eq_true P⟩]
  rfl

theorem generated (ab : le a b) (h : Safe a b f) (K : 0<k)
    (X : In a b x) (Y : In a b y)
    (xn : (eval f x).d ≤ k*(-(eval f x).v)) (yp : (eval f y).d ≤ k*(eval f y).v) :
    ∃ g : Grid (need a b f k) a b, detects f g = true := by
  obtain ⟨g⟩ := StepMesh.supply ab (need a b f k)
  exact ⟨g,observed h K g X Y xn yp⟩

/-- A zero at a leaf endpoint or an opposite-sign bracket inside one leaf. -/
def leafEvent (f : Form) : {a b : Value} → Grid m a b → Prop
  | a,b,.leaf _ _ =>
    (eval f a).v = 0 ∨ (eval f b).v = 0 ∨
    ((eval f a).v < 0 ∧ 0 < (eval f b).v) ∨
    (0 < (eval f a).v ∧ (eval f b).v < 0)
  | _,_,.join l r => leafEvent f l ∨ leafEvent f r

private def allSide (f : Form) (P : Int → Prop) {a b : Value} (g : Grid m a b) : Prop :=
  P (eval f a).v ∧ P (eval f b).v ∧ ∀ x ∈ sample g, P (eval f x).v

theorem trichotomy (g : Grid m a b) :
    leafEvent f g ∨ allSide f (· < 0) g ∨ allSide f (0 < ·) g := by
  induction g with
  | @leaf a b e F =>
    rcases Int.lt_trichotomy (eval f a).v 0 with A|A|A <;>
      rcases Int.lt_trichotomy (eval f b).v 0 with B|B|B
    · exact .inr (.inl ⟨A,B,fun t T => by
        cases T with
        | head => exact A
        | tail _ Q => exact False.elim (List.not_mem_nil Q)⟩)
    · exact .inl (.inr (.inl B))
    · exact .inl (.inr (.inr (.inl ⟨A,B⟩)))
    · exact .inl (.inl A)
    · exact .inl (.inl A)
    · exact .inl (.inl A)
    · exact .inl (.inr (.inr (.inr ⟨A,B⟩)))
    · exact .inl (.inr (.inl B))
    exact .inr (.inr ⟨A,B,fun t T => by
      cases T with
      | head => exact A
      | tail _ Q => exact False.elim (List.not_mem_nil Q)⟩)
  | @join a b c L R i j =>
    have merge (P : Int → Prop) (U : allSide f P L) (V : allSide f P R) :
        allSide f P (.join L R) := by
      refine ⟨U.1,V.2.1,?_⟩
      intro t T
      rcases List.mem_append.mp T with T|T
      · exact U.2.2 t T
      exact V.2.2 t T
    rcases i with i|i|i
    · exact .inl (.inl i)
    · rcases j with j|j|j
      · exact .inl (.inr j)
      · exact .inr (.inl (merge _ i j))
      exact False.elim (noLt (weak i.2.1) j.1)
    rcases j with j|j|j
    · exact .inl (.inr j)
    · exact False.elim (noLt (weak j.1) i.2.1)
    exact .inr (.inr (merge _ i j))

theorem bracket_or_zero (h : Safe a b f) (K : 0<k)
    (g : Grid (need a b f k) a b)
    (X : In a b x) (Y : In a b y)
    (xn : (eval f x).d ≤ k*(-(eval f x).v)) (yp : (eval f y).d ≤ k*(eval f y).v) :
    leafEvent f g := by
  obtain ⟨u,v,U,V,_,_,N,P⟩ := sample_opposed h K g X Y xn yp
  rcases trichotomy (f:=f) g with E|A|B
  · exact E
  · exact False.elim (noLt (weak (A.2.2 v V)) P)
  exact False.elim (noLt (weak N) (B.2.2 u U))

#print axioms nearby
#print axioms sample_opposed
#print axioms observed
#print axioms generated
#print axioms bracket_or_zero
end GeneratedGridSigns
