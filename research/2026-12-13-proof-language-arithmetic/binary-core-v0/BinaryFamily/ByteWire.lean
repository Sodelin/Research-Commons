import BinaryFamily.Transport

namespace BinaryFamily.ByteWire
open FamilyBinary

def charBit (b : Bool) : UInt8 := if b then 49 else 48
def lexical (bytes : List UInt8) : Option (List Bool) :=
  match bytes with
  | [] => some []
  | h::t =>
    let bit := if h=48 then some false else if h=49 then some true else none
    match bit,lexical t with
    | some a,some b => some (a::b)
    | _,_ => none

theorem lex_print (bs : List Bool) : lexical (bs.map charBit)=some bs := by
  induction bs with
  | nil => rfl
  | cons h bs ih => cases h <;> simp [lexical,charBit,ih]

theorem print_of_lex (xs : List UInt8) (bs : List Bool) (h : lexical xs=some bs) :
    bs.map charBit=xs := by
  induction xs generalizing bs with
  | nil =>
    have e : []=bs := Option.some.inj h
    subst bs
    rfl
  | cons x xs ih =>
    by_cases zx : x=48
    · subst x
      cases hx : lexical xs with
      | none => simp [lexical,hx] at h
      | some bs₀ =>
        have e : false::bs₀=bs := by
          apply Option.some.inj
          simpa [lexical,hx] using h
        subst bs
        simp [charBit,ih bs₀ hx]
    · by_cases ox : x=49
      · subst x
        cases hx : lexical xs with
        | none => simp [lexical,hx] at h
        | some bs₀ =>
          have e : true::bs₀=bs := by
            apply Option.some.inj
            simpa [lexical,hx] using h
          subst bs
          simp [charBit,ih bs₀ hx]
      · cases hx : lexical xs <;> simp [lexical,zx,ox,hx] at h

def print (x : Bin) : List UInt8 := x.bits.map charBit
def decode (xs : List UInt8) : Option Bin := (lexical xs).bind Bin.parse

theorem decode_print (x : Bin) : decode (print x)=some x := by
  simp [decode,print,lex_print,Bin.parse_bits]

theorem print_of_decode (xs : List UInt8) (x : Bin) (h : decode xs=some x) : print x=xs := by
  unfold decode at h
  cases e : lexical xs with
  | none => simp [e] at h
  | some bs =>
    have v : Bin.parse bs=some x := by simpa [e] using h
    unfold print
    rw [Bin.bits_of_parse bs x v]
    exact print_of_lex xs bs e

def verify (n d q r : List UInt8) : Option Bool := do
  let n₀ ← decode n
  let d₀ ← decode d
  let q₀ ← decode q
  let r₀ ← decode r
  return SourceDiv.accept n₀.value d₀.value ⟨q₀.value,r₀.value⟩

theorem verify_correct (n d q r : Bin) :
    verify (print n) (print d) (print q) (print r)=some true ↔
      SourceDiv.Valid n.value d.value ⟨q.value,r.value⟩ := by
  simp [verify,decode_print,SourceDiv.accept_iff]

example : decode [48,49]=none := by decide
example : decode [49,10]=none := by decide
example : decode [48]=some .zero := by decide
example : verify [49,48,48,49,48,49] [49,48,49] [49,49,49] [49,48]=some true := by decide

#print axioms decode_print
#print axioms print_of_decode
#print axioms verify_correct
end BinaryFamily.ByteWire
