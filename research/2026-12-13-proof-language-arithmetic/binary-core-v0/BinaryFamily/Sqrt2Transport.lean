import BinaryFamily.Sqrt2Body
import BinaryFamily.Sqrt2Wire

namespace BodyDyadicReadback
open FreeProofAction ProofBodySqrtTwo

def read : Body → Nat
  | .x => 0
  | .app t => Nat.succ (read t)

def write : Nat → Body
  | 0 => .x
  | n+1 => .app (write n)

theorem read_write (n : Nat) : read (write n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem read_splice (a b : Body) : read (splice a b)=read a+read b := by
  induction a with
  | x => exact (Nat.zero_add _).symm
  | app a ih =>
    change Nat.succ (read (splice a b))=Nat.succ (read a)+read b
    rw [ih,Nat.succ_add]

theorem read_scale (a b : Body) : read (substituteArrow a b)=read a*read b := by
  induction a with
  | x => exact (Nat.zero_mul _).symm
  | app a ih =>
    change read (splice b (substituteArrow a b))=(read a+1)*read b
    rw [read_splice,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem read_square (a : Body) : read (rootSquare a)=read a * read a := read_scale _ _

theorem read_twice (a : Body) : read (rootTwice a)=2*read a := by
  unfold rootTwice
  rw [read_scale]
  change read a*2=2*read a
  exact Nat.mul_comm _ _

theorem read_target (a : Body) : read (rootTarget a)=2*(read a*read a) := by
  unfold rootTarget
  rw [read_twice,read_square]

theorem read_den (t : Body) : read (rootDyadicDenom t)=DyadicRootReplay.den (read t) := by
  induction t with
  | x => rfl
  | app t ih =>
    change read (rootTwice (rootDyadicDenom t))=2^(read t+1)
    rw [read_twice, ih, DyadicRootReplay.den, Nat.pow_succ,Nat.mul_comm 2]

theorem read_prefix {a b : Body} (h : PrefixLE a b) : read a≤read b := by
  obtain ⟨t,h⟩ := h
  rw [←h,read_splice]
  exact Nat.le_add_right _ _

theorem read_lt {a b : Body} (h : RootLT a b) : read a<read b := by
  have H := read_prefix ((rootLT_iff_succ a b).mp h)
  exact H

theorem read_canonical (t : Body) :
    read (rootBracketAt t).low=DyadicRootReplay.generate (read t) := by
  let R := rootBracketAt t
  have hl := read_prefix R.low_valid
  have hu := read_lt R.upper_valid
  rw [read_square,read_target,read_den] at hl
  rw [read_target,read_den,read_square] at hu
  exact DyadicRootReplay.good_unique (d:=DyadicRootReplay.den (read t)) ⟨hl,hu⟩
    (DyadicRootReplay.generate_valid (read t))

def emit (depth accuracy : Nat) : List Nat :=
  [depth,read (rootBracketAt (write depth)).low,accuracy]

theorem emit_matches (j p : Nat) : emit j p = DyadicRootReplay.encode (DyadicRootReplay.emit j p) := by
  unfold emit
  rw [read_canonical,read_write]
  rfl
end BodyDyadicReadback

#print axioms BodyDyadicReadback.read_canonical
#print axioms BodyDyadicReadback.emit_matches
