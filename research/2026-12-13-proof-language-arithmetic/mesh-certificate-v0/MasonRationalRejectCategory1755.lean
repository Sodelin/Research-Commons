import MasonRationalDiagnostic1750
import MasonRationalFirstAlias1750
set_option autoImplicit false
namespace CoefficientPole.MasonRationalRejectCategory
open MasonGeneralRationalABC
open MasonGeneralRationalAlias (Same RowSame)
open MasonRationalDiagnostic (Reject explain)
open MasonRationalExecutableGate (test)
open MasonCertificateCheck (sameRows sameRows_exact)
open IntegerRowArithmetic (plus)
open ListDegree (lastDegree)
open MasonStripScale (Rel)
open MasonStripRunScale (source_scan)

inductive Kind where
  | sum | zeroA | zeroB | zeroC | constants | shared

def kind {T : Triple} : Reject T → Kind
  | .sum _ => .sum
  | .zeroA _ => .zeroA
  | .zeroB _ => .zeroB
  | .zeroC _ => .zeroC
  | .constants _ _ => .constants
  | .shared _ => .shared

/-- The deterministic rejection route, applicable only after rejection.
    Its last default case means the two live, positive-degree summands
    must share a factor when the original gate is known false. -/
def route (T : Triple) : Kind :=
  if sameRows (C T) (plus (A T) (B T))=true then
    match lastDegree T.a.num with
    | none => .zeroA
    | some i =>
      match lastDegree T.b.num with
      | none => .zeroB
      | some j =>
        match lastDegree T.c.num with
        | none => .zeroC
        | some _ => if 0<i+j then .shared else .constants
  else .sum

theorem explain_route (T : Triple) (H : test T=false) :
    kind (explain T H)=route T := by
  unfold explain route
  by_cases Z : sameRows (C T) (plus (A T) (B T))=true
  · rw [dif_pos Z,if_pos Z]
    split
    · rename_i ai
      conv => rhs; rw [ai]
      rfl
    · rename_i i ai
      conv => rhs; rw [ai]
      split
      · rename_i bj
        conv => rhs; rw [bj]
        rfl
      · rename_i j bj
        conv => rhs; rw [bj]
        split
        · rename_i ck
          conv => rhs; rw [ck]
          rfl
        · rename_i k ck
          conv => rhs; rw [ck]
          change _ = (if 0<i+j then Kind.shared else Kind.constants)
          by_cases P : 0<i+j
          · rw [dif_pos P,if_pos P]
            rfl
          · rw [dif_neg P,if_neg P]
            rfl
  · rw [dif_neg Z,if_neg Z]
    rfl

private theorem boolEq (a b : Bool) (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact H.mpr rfl
  · exact (H.mp rfl).symm
  · rfl

def numeratorRel {a b : Row} (S : RowSame a b) : Rel a.num b.num :=
  ⟨b.den,a.den,b.live,a.live,S⟩

theorem same_sum_test {T U : Triple} (S : Same T U) :
    sameRows (C T) (plus (A T) (B T))=sameRows (C U) (plus (A U) (B U)) := by
  apply boolEq
  rw [sameRows_exact,sameRows_exact]
  exact ⟨fun H k=>(MasonRationalFirstAlias.atIndex S k).mp (H k),
    fun H k=>(MasonRationalFirstAlias.atIndex S k).mpr (H k)⟩

theorem route_stable {T U : Triple} (S : Same T U) : route T=route U := by
  unfold route
  rw [same_sum_test S,source_scan (numeratorRel S.a),source_scan (numeratorRel S.b),source_scan (numeratorRel S.c)]

theorem explain_kind {T U : Triple} (S : Same T U) (H : test T=false) (K : test U=false) :
    kind (explain T H)=kind (explain U K) := by
  rw [explain_route,explain_route,route_stable S]

#print axioms explain_route
#print axioms same_sum_test
#print axioms explain_kind
end CoefficientPole.MasonRationalRejectCategory
