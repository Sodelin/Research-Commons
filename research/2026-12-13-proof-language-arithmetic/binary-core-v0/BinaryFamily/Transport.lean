import BinaryFamily.Body
import BinaryFamily.Binary
import BinaryFamily.Contract

namespace BinaryFamily
open FreeProofAction FamilyBinary

def bodyValue : Body → Nat
  | .x => 0
  | .app u => Nat.succ (bodyValue u)

theorem bodyValue_inj (x y : Body) (h : bodyValue x=bodyValue y) : x=y := by
  induction x generalizing y with
  | x => cases y <;> cases h <;> rfl
  | app x ih =>
    cases y with
    | x => cases h
    | app y =>
      exact congrArg Body.app (ih y (Nat.succ.inj h))

theorem body_splice_value (a b : Body) : bodyValue (splice a b)=bodyValue a+bodyValue b := by
  induction a with
  | x => exact (Nat.zero_add _).symm
  | app a ih =>
    change Nat.succ (bodyValue (splice a b))=Nat.succ (bodyValue a)+bodyValue b
    rw [ih,Nat.succ_add]

theorem body_substitution_value (a b : Body) :
    bodyValue (substituteArrow a b)=bodyValue a*bodyValue b := by
  induction a with
  | x => exact (Nat.zero_mul _).symm
  | app a ih =>
    change bodyValue (splice b (substituteArrow a b))=(bodyValue a+1)*bodyValue b
    rw [body_splice_value,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- Structural transcode: the old proof bodies are not serialized as counts. -/
def toBinary : Body → Bin
  | .x => .zero
  | .app b => (toBinary b).inc

theorem toBinary_value (b : Body) : (toBinary b).value=bodyValue b := by
  induction b with
  | x => rfl
  | app b ih =>
    change (toBinary b).inc.value=bodyValue b+1
    rw [Bin.inc_value,ih]

def positiveToBody : Pos → Body
  | .one => .app .x
  | .even p => let b:=positiveToBody p; splice b b
  | .odd p => let b:=positiveToBody p; .app (splice b b)

def toBody : Bin → Body
  | .zero => .x
  | .pos p => positiveToBody p

theorem positiveToBody_value (p : Pos) : bodyValue (positiveToBody p)=p.value := by
  induction p with
  | one => rfl
  | even p ih =>
    change bodyValue (splice (positiveToBody p) (positiveToBody p))=2*p.value
    rw [body_splice_value,ih]
    omega
  | odd p ih =>
    change bodyValue (splice (positiveToBody p) (positiveToBody p))+1=2*p.value+1
    rw [body_splice_value,ih]
    omega

theorem toBody_value (b : Bin) : bodyValue (toBody b)=b.value := by
  cases b with
  | zero => rfl
  | pos p => exact positiveToBody_value p

theorem unary_roundtrip (b : Body) : toBody (toBinary b)=b :=
  bodyValue_inj _ _ ((toBody_value _).trans (toBinary_value _))

theorem binary_roundtrip (b : Bin) : toBinary (toBody b)=b :=
  Bin.value_inj _ _ ((toBinary_value _).trans (toBody_value _))

theorem preserves_splice (a b : Body) :
    toBinary (splice a b)=(toBinary a).add (toBinary b) := by
  apply Bin.value_inj
  rw [toBinary_value,body_splice_value,Bin.add_value,toBinary_value,toBinary_value]

theorem preserves_substitution (a b : Body) :
    toBinary (substituteArrow a b)=(toBinary a).mul (toBinary b) := by
  apply Bin.value_inj
  rw [toBinary_value,body_substitution_value,Bin.mul_value,toBinary_value,toBinary_value]

/-- Same division contract, but inputs enter through the canonical binary wire. -/
def replay (n d q r : List Bool) : Option Bool := do
  let n₀ ← Bin.parse n
  let d₀ ← Bin.parse d
  let q₀ ← Bin.parse q
  let r₀ ← Bin.parse r
  return SourceDiv.accept n₀.value d₀.value ⟨q₀.value,r₀.value⟩

theorem replay_body (n d q r : Body) :
    replay (toBinary n).bits (toBinary d).bits (toBinary q).bits (toBinary r).bits=some true ↔
    SourceDiv.Valid (bodyValue n) (bodyValue d) ⟨bodyValue q,bodyValue r⟩ := by
  simp [replay,Bin.parse_bits,toBinary_value,SourceDiv.accept_iff]

theorem replay_split (n dPred : Body) :
    let t := split dPred n
    replay (toBinary n).bits (toBinary (.app dPred)).bits
      (toBinary t.q).bits (toBinary t.r).bits = some true := by
  dsimp only
  apply (replay_body _ _ _ _).mpr
  obtain ⟨hr,he⟩ := split_ok dPred n
  have R := congrArg bodyValue hr
  have E := congrArg bodyValue he
  rw [body_splice_value] at R
  rw [body_splice_value,body_substitution_value,Nat.mul_comm] at E
  refine ⟨Nat.zero_lt_succ _, E, ?_⟩
  change bodyValue (split dPred n).left + 1 + bodyValue (split dPred n).r =
    bodyValue dPred+1 at R
  change bodyValue (split dPred n).r<bodyValue dPred+1
  omega

#print axioms unary_roundtrip
#print axioms binary_roundtrip
#print axioms preserves_splice
#print axioms preserves_substitution
#print axioms replay_body
#print axioms replay_split
end BinaryFamily
