import BodyArithmetic
import SourceDiv

namespace BodyDivTransport
open FreeProofAction

def read : Body → Nat
  | .x => 0
  | .app u => Nat.succ (read u)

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

def produce (dPred n : Body) : SourceDiv.QR :=
  let result := split dPred n
  ⟨read result.q,read result.r⟩

theorem produce_valid (dPred n : Body) :
    SourceDiv.Valid (read n) (read (.app dPred)) (produce dPred n) := by
  obtain ⟨space,identity⟩ := split_ok dPred n
  have eq := congrArg read identity
  rw [read_splice,read_scale,Nat.mul_comm] at eq
  have rem := congrArg read space
  rw [read_splice] at rem
  change 0<Nat.succ (read dPred) ∧
    Nat.succ (read dPred)*read (split dPred n).q+read (split dPred n).r=read n ∧
    read (split dPred n).r<Nat.succ (read dPred)
  refine ⟨Nat.zero_lt_succ _,eq,?_⟩
  change Nat.succ (read (split dPred n).left)+read (split dPred n).r =
    Nat.succ (read dPred) at rem
  omega

theorem agrees (dPred n : Body) :
    produce dPred n=SourceDiv.library (read n) (read (.app dPred)) :=
  SourceDiv.unique (produce_valid dPred n) (SourceDiv.library_valid _ _ (Nat.zero_lt_succ _))

theorem trace_free (dPred n : Body) : SourceDiv.accept
    (read n) (read (.app dPred)) (produce dPred n)=true :=
  (SourceDiv.accept_iff _ _ _).mpr (produce_valid dPred n)

end BodyDivTransport
#print axioms BodyDivTransport.produce_valid
#print axioms BodyDivTransport.agrees
#print axioms BodyDivTransport.trace_free
