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

open RealTurn (embed fix one)
open CircleChart (UnitVertex)
variable {A B : Vertex}

/-- The rational chart-free determinant test is complete for embedded vertices. -/
theorem inject (a : UnitVertex A) (b : UnitVertex B) (h : 0<det A.num B.num) :
    Positive (embed A) (embed B) := by
  have d := mulPos A.pos B.pos
  obtain ⟨x,y⟩ := (fix a (ChartOrder.prec d)).2
  obtain ⟨u,v⟩ := (fix b (ChartOrder.prec d)).2
  refine ⟨_,d,_,_,_,_,x,y,u,v,?_⟩
  change A.den*B.den*(A.den*B.den)≤A.den*B.den*(_*(A.den*B.den)-_*(A.den*B.den))
  rw [←subTimes]
  apply scale d
  have t := rightScale d (show 1≤det A.num B.num from h)
  rw [Int.one_mul] at t
  exact t

theorem test (a : UnitVertex A) (b : UnitVertex B) :
    Positive (embed A) (embed B) ↔ 0<det A.num B.num := by
  refine ⟨?_,inject a b⟩
  intro h
  obtain ⟨k,hk,g⟩ := ChartOrder.replay h
  obtain ⟨x,y⟩ := (fix a (ChartOrder.prec hk)).2
  obtain ⟨u,v⟩ := (fix b (ChartOrder.prec hk)).2
  have f := RelationalTail.pos (mulPos (positive 1) (mulPos (positive 1) hk)) (g _ _ _ _ x y u v)
  change A.num.2*B.num.1*(A.den*B.den)<A.num.1*B.num.2*(A.den*B.den) at f
  rw [timesComm _ (A.den*B.den),timesComm _ (A.den*B.den)] at f
  exact (gap _ _).mp (ltUnscale (mulPos A.pos B.pos) f)

def p0 : Vertex := ⟨(3,-4),5,positive 4⟩
def q0 : Vertex := ⟨(3,4),5,positive 4⟩
def r0 : Vertex := ⟨(-4,-3),5,positive 4⟩

theorem cycle : Positive (embed p0) (embed q0) ∧ Positive (embed q0) (embed r0) ∧
    Positive (embed r0) (embed p0) ∧ Side (embed one) (embed p0) false ∧
    Side (embed one) (embed q0) true ∧ Side (embed one) (embed r0) false :=
  ⟨inject rfl rfl (by decide),inject rfl rfl (by decide),inject rfl rfl (by decide),
    inject (A:=p0) (B:=one) rfl rfl (by decide),inject (A:=one) (B:=q0) rfl rfl (by decide),
    inject (A:=r0) (B:=one) rfl rfl (by decide)⟩

theorem defect :
    carry false true + carry true false = crossing false false false + 1 ∧
    ¬Positive (embed p0) (embed r0) := by
  obtain ⟨h,g,t,x,y,z⟩ := cycle
  have p := RealTurn.embedded (A:=p0) rfl
  have r := RealTurn.embedded (A:=r0) rfl
  refine ⟨balance (RealTurn.embedded (A:=one) rfl) p (RealTurn.embedded (A:=q0) rfl) r
    h g x y z (d:=false) t,?_⟩
  intro a
  exact Bool.noConfusion (exclusive p r (i:=false) (j:=true) t a)

#print axioms inject
#print axioms test
#print axioms cycle
#print axioms defect
end TurnFlux
