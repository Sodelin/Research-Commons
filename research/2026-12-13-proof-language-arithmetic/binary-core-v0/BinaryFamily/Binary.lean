import Init

namespace FamilyBinary

inductive Pos where
  | one
  | even (hi : Pos)
  | odd (hi : Pos)
  deriving Repr, DecidableEq

inductive Bin where
  | zero
  | pos (p : Pos)
  deriving Repr, DecidableEq

def Pos.value : Pos → Nat
  | .one => 1
  | .even x => 2*x.value
  | .odd x => 2*x.value+1

def Bin.value : Bin → Nat
  | .zero => 0
  | .pos x => x.value

theorem Pos.positive (x : Pos) : 0<x.value := by
  induction x with
  | one => decide
  | even x ih => change 0<2*x.value; omega
  | odd x ih => change 0<2*x.value+1; omega

theorem Pos.value_inj (x y : Pos) (h : x.value=y.value) : x=y := by
  induction x generalizing y with
  | one =>
    cases y with
    | one => rfl
    | even y =>
      have p := y.positive
      change 1=2*y.value at h
      omega
    | odd y =>
      have p := y.positive
      change 1=2*y.value+1 at h
      omega
  | even x ih =>
    cases y with
    | one =>
      change 2*x.value=1 at h
      omega
    | even y =>
      change 2*x.value=2*y.value at h
      exact congrArg Pos.even (ih y (by omega))
    | odd y =>
      change 2*x.value=2*y.value+1 at h
      omega
  | odd x ih =>
    cases y with
    | one =>
      have p := x.positive
      change 2*x.value+1=1 at h
      omega
    | even y =>
      change 2*x.value+1=2*y.value at h
      omega
    | odd y =>
      change 2*x.value+1=2*y.value+1 at h
      exact congrArg Pos.odd (ih y (by omega))

theorem Bin.value_inj (x y : Bin) (h : x.value=y.value) : x=y := by
  cases x <;> cases y
  · rfl
  · rename_i y
    have p := y.positive
    change 0=y.value at h
    omega
  · rename_i x
    have p := x.positive
    change x.value=0 at h
    omega
  · rename_i x y
    exact congrArg Bin.pos (Pos.value_inj x y h)

def Pos.inc : Pos → Pos
  | .one => .even .one
  | .even x => .odd x
  | .odd x => .even x.inc

theorem Pos.inc_value (x : Pos) : x.inc.value=x.value+1 := by
  induction x with
  | one => rfl
  | even x => rfl
  | odd x ih =>
    change 2*x.inc.value=(2*x.value+1)+1
    rw [ih]
    omega

def Bin.inc : Bin → Bin
  | .zero => .pos .one
  | .pos p => .pos p.inc

theorem Bin.inc_value (x : Bin) : x.inc.value=x.value+1 := by
  cases x with
  | zero => rfl
  | pos p => exact p.inc_value

def Pos.add : Pos → Pos → Pos
  | .one, y => y.inc
  | x, .one => x.inc
  | .even x, .even y => .even (x.add y)
  | .even x, .odd y => .odd (x.add y)
  | .odd x, .even y => .odd (x.add y)
  | .odd x, .odd y => .even ((x.add y).inc)

theorem Pos.add_value (x y : Pos) : (x.add y).value=x.value+y.value := by
  induction x generalizing y with
  | one =>
    simp [add,inc_value,value,Nat.add_comm]
  | even x ih =>
    cases y <;> simp [add,inc_value,value,ih] <;> omega
  | odd x ih =>
    cases y <;> simp [add,inc_value,value,ih] <;> omega

def Pos.mul : Pos → Pos → Pos
  | .one, y => y
  | .even x, y => .even (x.mul y)
  | .odd x, y => (Pos.even (x.mul y)).add y

theorem Pos.mul_value (x y : Pos) : (x.mul y).value=x.value*y.value := by
  induction x with
  | one => simp [mul,value]
  | even x ih =>
    simp only [mul,value,ih,Nat.mul_assoc]
  | odd x ih =>
    rw [Pos.mul,Pos.add_value]
    simp only [value,ih,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]

def Bin.add : Bin → Bin → Bin
  | .zero, y => y
  | x, .zero => x
  | .pos x, .pos y => .pos (x.add y)

def Bin.mul : Bin → Bin → Bin
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos x, .pos y => .pos (x.mul y)

theorem Bin.add_value (x y : Bin) : (x.add y).value=x.value+y.value := by
  cases x <;> cases y <;> simp [add,value,Pos.add_value]

theorem Bin.mul_value (x y : Bin) : (x.mul y).value=x.value*y.value := by
  cases x <;> cases y <;> simp [mul,value,Pos.mul_value]

/-- Slow specification bridge; the binary arithmetic above does not use it. -/
def Bin.fromUnaryCount : Nat → Bin
  | 0 => .zero
  | n+1 => (Bin.fromUnaryCount n).inc

theorem Bin.fromUnaryCount_value (n : Nat) : (Bin.fromUnaryCount n).value=n := by
  induction n with
  | zero => rfl
  | succ n ih => change (Bin.fromUnaryCount n).inc.value=n+1; rw [Bin.inc_value,ih]

theorem Bin.fromUnaryCount_roundtrip (x : Bin) : Bin.fromUnaryCount x.value=x :=
  Bin.value_inj _ _ (Bin.fromUnaryCount_value _)

#print axioms Pos.value_inj
#print axioms Bin.value_inj
#print axioms Bin.add_value
#print axioms Bin.mul_value
#print axioms Bin.fromUnaryCount_roundtrip
end FamilyBinary

namespace FamilyBinary

def Pos.push (p : Pos) (b : Bool) : Pos := if b then .odd p else .even p

def Pos.tailBits : Pos → List Bool
  | .one => []
  | .even p => p.tailBits ++ [false]
  | .odd p => p.tailBits ++ [true]

theorem Pos.push_tailBits (p : Pos) (b : Bool) :
    (p.push b).tailBits=p.tailBits++[b] := by cases b <;> rfl

theorem Pos.fold_tailBits (p : Pos) :
    p.tailBits.foldl Pos.push .one=p := by
  induction p with
  | one => rfl
  | even p ih => simp [tailBits,List.foldl_append,ih,push]
  | odd p ih => simp [tailBits,List.foldl_append,ih,push]

theorem Pos.tailBits_fold (p : Pos) (bs : List Bool) :
    (bs.foldl Pos.push p).tailBits=p.tailBits++bs := by
  induction bs generalizing p with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,ih,Pos.push_tailBits,List.append_assoc]
    rfl

def Bin.bits : Bin → List Bool
  | .zero => [false]
  | .pos p => true::p.tailBits

/-- A finite MSB-first wire with no alternative leading-zero spelling. -/
def Bin.parse : List Bool → Option Bin
  | [false] => some .zero
  | true::bs => some (.pos (bs.foldl Pos.push .one))
  | _ => none

theorem Bin.parse_bits (x : Bin) : Bin.parse x.bits=some x := by
  cases x with
  | zero => rfl
  | pos p => simp [parse,bits,p.fold_tailBits]

theorem Bin.bits_of_parse (bs : List Bool) (x : Bin) (h : Bin.parse bs=some x) :
    x.bits=bs := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    cases b
    · cases bs with
      | nil =>
        have e : Bin.zero=x := Option.some.inj h
        subst x
        rfl
      | cons k ks => contradiction
    · have e : Bin.pos (bs.foldl Pos.push .one)=x := Option.some.inj h
      rw [←e]
      change true::(bs.foldl Pos.push .one).tailBits=true::bs
      rw [Pos.tailBits_fold]
      rfl

theorem Pos.bit_bounds (p : Pos) :
    2^p.tailBits.length ≤ p.value ∧ p.value < 2^(p.tailBits.length+1) := by
  induction p with
  | one => decide
  | even p ih =>
    change (2 ^ (p.tailBits ++ [false]).length ≤ 2*p.value) ∧
      (2*p.value < 2^((p.tailBits ++ [false]).length+1))
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ]
    constructor <;> omega
  | odd p ih =>
    change (2 ^ (p.tailBits ++ [true]).length ≤ 2*p.value+1) ∧
      (2*p.value+1 < 2^((p.tailBits ++ [true]).length+1))
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ]
    constructor <;> omega

#print axioms Bin.parse_bits
#print axioms Bin.bits_of_parse
#print axioms Pos.bit_bounds
end FamilyBinary
