import Cross
namespace LabBits
abbrev Bits := List Bool
def inc : Bits → Bits
| [] => [true]
| false :: t => true :: t
| true :: t => false :: inc t
def dbl : Bits → Bits
| [] => []
| b :: t => false :: b :: t
def add : Bits → Bits → Bits
| [], y => y
| b::s, [] => b::s
| b::s,c::t =>
  let d := dbl (add s t)
  let u := if b then inc d else d
  if c then inc u else u
def enc : Nat → Bits
| 0 => []
| n+1 => inc (enc n)
def num : Bits → Nat
| [] => 0
| b::t => 2*num t + if b then 1 else 0
theorem ni (x) : num (inc x) = num x + 1 := by
  induction x with
  | nil => rfl
  | cons b l h => cases b <;> simp [num,inc,h] <;> omega
theorem ne (n) : num (enc n) = n := by
  induction n with
  | zero => rfl
  | succ n h => rw [enc,ni,h]
theorem de (n) : dbl (enc n) = enc (2*n) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Nat.mul_succ,enc,enc,enc,←h]
    cases enc n with
    | nil => rfl
    | cons b l => cases b <;> rfl
def Good (x) := enc (num x) = x
theorem tailG {b t} (h : Good (b::t)) : Good t := by
  unfold Good at *
  cases b with
  | false =>
    change enc (2*num t + 0) = _ at h
    rw [Nat.add_zero,←de] at h
    cases f : enc (num t) <;> rw [f] at h
    · contradiction
    · exact (List.cons.inj h).2
  | true =>
    change enc (2*num t + 1) = _ at h
    rw [enc,←de] at h
    cases f : enc (num t) <;> rw [f] at h <;> exact (List.cons.inj h).2
theorem step (n) : inc (enc n) = enc (n+1) := rfl
theorem plus (x y : Bits) (hx : Good x) (hy : Good y) : add x y = enc (num x + num y) := by
  induction x generalizing y with
  | nil => rw [add,num,Nat.zero_add]; exact hy.symm
  | cons b s h =>
    cases y with
    | nil => rw [add,num,Nat.add_zero]; exact hx.symm
    | cons c t =>
      rw [add,h t (tailG hx) (tailG hy),de]
      cases b <;> cases c <;> simp only [num,if_true,Bool.false_eq_true,if_false,step]
      all_goals congr 1 <;> omega
open BlindK7Q3
open BlindK7Q3.Open (rank inj rjoin)
def compute : Term → Bits
| .Z => []
| .S x => inc (compute x)
| .A x y => add (compute x) (compute y)
theorem canonical (n) : Good (enc n) := by unfold Good; rw [ne]
theorem faithful (t) : compute t = enc (rank (value t)) := by
  induction t with
  | Z => rfl
  | S _ h => exact congrArg inc h
  | A a b h k => rw [compute,h,k,plus _ _ (canonical _) (canonical _),ne,ne,value,rjoin]
theorem binary (a b) : J a b ↔ compute a = compute b := by
  rw [classify,faithful,faithful]
  constructor
  · intro h; rw [h]
  · intro h; apply inj; have p := congrArg num h; rw [ne,ne] at p; exact p
theorem binaryB (a b) : BlindB9T5.J a b ↔ compute (BlindB9T5.readT a) = compute (BlindB9T5.readT b) :=
  (BlindB9T5.bridge a b).trans (binary _ _)
#check binary
#print axioms binary
#check binaryB
#print axioms binaryB
end LabBits
