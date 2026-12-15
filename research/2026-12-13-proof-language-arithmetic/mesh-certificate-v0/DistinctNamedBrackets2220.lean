import TwoIrrationalFixture2215
set_option autoImplicit false
namespace CoefficientPole.DistinctNamedBrackets2220
open ModulusZone (Value)
open RelationalTail (Family Supply Late Sep Upper Lower)
open NamedGraph (Agree)
open NamedContinuity (Center)

theorem separated {X Y : Family} {q r : Value} (SX : Supply X) (SY : Supply Y)
    (U : Upper X q) (L : Lower Y r) (Q : CutAudit.lt q r) : ¬Agree X Y := by
  have K : 0<q.d*r.d := Int.mul_pos q.pos r.pos
  let k := q.d*r.d
  have S : Sep k q r := by
    unfold RelationalTail.Sep
    have T : 1≤r.v*q.d-q.v*r.d := by
      change q.v*r.d<r.v*q.d at Q
      omega
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left T (Int.le_of_lt K)
  intro E
  obtain ⟨u,U0,i,A⟩ := U
  obtain ⟨l,L0,j,B⟩ := L
  have K2 : 0<2*k := Int.mul_pos (by decide) K
  have K4 : 0<2*(2*k) := Int.mul_pos (by decide) K2
  obtain ⟨n,C⟩ := E.2 _ K4
  let N := i+(j+n)
  obtain ⟨x,Xn⟩ := SX N
  obtain ⟨y,Yn⟩ := SY N
  have AX := A x (RelationalTail.lower_cutoff (show i≤N by dsimp [N]; omega) Xn)
  have BY := B y (RelationalTail.lower_cutoff (show j≤N by dsimp [N]; omega) Yn)
  have xr : Sep (2*k) x r := by
    rcases RelationalTail.split S x with H|H
    · have A' := RelationalTail.pos U0 AX
      have H' := RelationalTail.pos K2 H
      exact False.elim (Int.not_le_of_gt A' (Int.le_of_lt H'))
    · exact H
  have xy : Sep (2*(2*k)) x y := by
    rcases RelationalTail.split xr y with H|H
    · exact H
    · have B' := RelationalTail.pos L0 BY
      have H' := RelationalTail.pos K4 H
      exact False.elim (Int.not_le_of_gt B' (Int.le_of_lt H'))
  exact C y x (RelationalTail.lower_cutoff (show n≤N by dsimp [N]; omega) Yn)
    (RelationalTail.lower_cutoff (show n≤N by dsimp [N]; omega) Xn) xy

open TwoIrrationalFixture2215 (p l r)
open MovingWindow (atom)
def q : Value := ⟨1,3,by decide⟩
def s : Value := ⟨2,3,by decide⟩
theorem twoRoots :
    ∃ X Y : Family, Center (atom 0) l X ∧ Center r (atom 1) Y ∧
      Agree (BernsteinLocalMargin2140.namedImage p (atom 0) l X) (NamedGraph.constant (atom 0)) ∧
      Agree (BernsteinLocalMargin2140.namedImage p r (atom 1) Y) (NamedGraph.constant (atom 0)) ∧
      ¬Agree X Y := by
  obtain ⟨⟨X,CX,A⟩,⟨Y,CY,B⟩⟩ := TwoIrrationalFixture2215.disjointBrackets
  have L : CutAudit.lt l q := by change (1:Int)*3<1*4; decide
  have R : CutAudit.lt s r := by change (2:Int)*4<3*3; decide
  have E : CutAudit.lt q s := by change (1:Int)*3<2*3; decide
  exact ⟨X,Y,CX,CY,A,B,separated CX.1 CY.1 (CX.2.2.2 q L) (CY.2.2.1 s R) E⟩

#print axioms separated
#print axioms twoRoots
end CoefficientPole.DistinctNamedBrackets2220
