import TurnFlux
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive)
open ChartChord (Site SameSite)
open CircleChart (Vertex)
open RealTurn (Circle Sample)
open TurnPair (Raw det)
variable {P Q R S : Site} {p q r s : Raw} {i j k d : Bool} {n m a b : Int}

open CircleTransition (At)
open CircleCover (Axis)
open CutHost (Point less)
open MovingWindow (atom)
variable {A B C D : Point} {I J : Axis} {U V W : Site}

theorem actual (c : At P.x P.y I A) : Circle P := by
  apply RealTurn.circle
  intro k h
  obtain ⟨R,r⟩ := ChartChord.supply (P:=P) ⟨I,A,c⟩ h
  refine ⟨R,?_,ChartChord.world h r⟩
  obtain ⟨_,_,rfl⟩ := r
  exact CircleChart.vertex_unit _ _

/-- No sign for any internal diagonal is assumed. Leaf angles increase in
one signed hemisphere chart. Every vertex has a strict side at the chosen
reference diameter S; no exact quadrant oracle is invoked. -/
inductive Run (S : Site) (I : Axis) : Site → Point → Site → Point → Int → Prop where
  | edge {P Q : Site} {A B : Point} {i j : Bool} :
      At P.x P.y I A → At Q.x Q.y I B → less A B →
      Side S P i → Side S Q j → Run S I P A Q B (carry i j)
  | join {P Q R : Site} {A B C : Point} {a b : Int} :
      Run S I P A Q B a → Run S I Q B R C b → Run S I P A R C (a+b)

theorem endpoints (t : Run S I P A Q B a) :
    At P.x P.y I A ∧ At Q.x Q.y I B ∧ less A B := by
  induction t with
  | edge c d e _ _ => exact ⟨c,d,e⟩
  | join _ _ h g => exact ⟨h.1,g.2.1,CutHost.trans h.2.2 g.2.2⟩

private theorem lower (d : CircleSigned.Domain A) (e : less A B) : B.L (atom (-1)) := by
  obtain ⟨p,u,l⟩ := e
  exact CutAudit.down B.core (weak (d.1.2 p u)) l

private theorem upper (d : CircleSigned.Domain B) (e : less A B) : A.U (atom 1) := by
  obtain ⟨p,u,l⟩ := e
  exact CutAudit.up A.core (weak (d.2.1 p l)) u

theorem collapse (s : Circle S) (t : Run S I P A Q B a) (h : Positive P Q) :
    ∃ i j, Side S P i ∧ Side S Q j ∧ a=carry i j := by
  induction t with
  | edge _ _ _ x y => exact ⟨_,_,x,y,rfl⟩
  | @join P Q R A B C a b l r f g =>
    obtain ⟨c,d,e⟩ := endpoints l
    obtain ⟨_,m,w⟩ := endpoints r
    have p := actual c
    have q := actual d
    have u := actual m
    have x := ChartOrder.positive_of c d ⟨e,.inr (upper m.1 w)⟩
    have y := ChartOrder.positive_of d m ⟨w,.inl (lower c.1 e)⟩
    obtain ⟨i,j,xx,jj,rfl⟩ := f x
    obtain ⟨v,k,vv,zz,rfl⟩ := g y
    have z := exclusive s q jj vv
    cases z
    exact ⟨i,k,xx,zz,(criterion s p q u x y xx jj zz (d:=true) h).mpr h⟩

theorem move (u : SameSite S U) (v : SameSite P V) (x : Side S P i) : Side U V i := by
  cases i
  · exact ChartOrder.recode v u x
  exact ChartOrder.recode u v x

/-- Distinct charts, tree shapes, internal sites, and coordinate recodings.
The only endpoint guard beyond the run evidence is a short positive arc. -/
theorem triangulations (s : Circle S) (f : Run S I P A Q B a)
    (g : Run U J V C W D b) (h : Positive P Q)
    (u : SameSite S U) (v : SameSite P V) (w : SameSite Q W) : a=b := by
  obtain ⟨i,j,x,y,rfl⟩ := collapse s f h
  have su : Circle U := by
    apply RealTurn.circle
    intro k hk
    obtain ⟨Z,z,c,d⟩ := RealTurn.dense s k hk
    exact ⟨Z,z,ChartChord.copy u.1 c,ChartChord.copy u.2 d⟩
  obtain ⟨k,l,z,t,rfl⟩ := collapse su g (ChartOrder.recode v w h)
  rw [exclusive su (actual (endpoints g).1) (move u v x) z,
    exclusive su (actual (endpoints g).2.1) (move u w y) t]

theorem replace (s : Circle S) (f : Run S I P A Q B a)
    (g : Run S J P C Q D b) (h : Positive P Q) (left right : Int) :
    left+(a+right)=(left+b)+right := by
  have r (X : Site) : SameSite X X := ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  rw [triangulations s f g h (r _) (r _) (r _),asc]

#print axioms actual
#print axioms endpoints
#print axioms collapse
#print axioms move
#print axioms triangulations
#print axioms replace
end TurnFlux
