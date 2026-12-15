import BernsteinWindow2015
import RawDyadicProbe2010
set_option autoImplicit false
namespace CoefficientPole.NonunitWindowAudit
open ModulusZone (Value)
open BernsteinWindow (stock low high controls)
open BernsteinMidpoint2005 (Controls)
open BernsteinRawQuadratic (row)
open MasonGeneralRationalABC (Row)
open ExecutableRawDecision (Result)

def a : Value := ⟨-2,3,by decide⟩
def b : Value := ⟨7,6,by decide⟩
def a' : Value := ⟨-4,6,by decide⟩
def b' : Value := ⟨14,12,by decide⟩
def atWindow (a b : Value) (offset : Int) : Controls :=
  controls (65536+offset) (-524288) 1048576 (stock a b) (low a b) (high a b)
def m (a b : Value) : Int := 2*stock a b*stock a b

theorem normalized_margin :
    m a b = 648 ∧ m a' b' = 10368 := ⟨rfl,rfl⟩
theorem near :
    BernsteinRecursive2010.run (m a b) (atWindow a b 1) 0=false ∧
    BernsteinRecursive2010.run (m a b) (atWindow a b 1) 1=true ∧
    BernsteinRecursive2010.run (m a' b') (atWindow a' b' 1) 0=false ∧
    BernsteinRecursive2010.run (m a' b') (atWindow a' b' 1) 1=true :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem below :
    BernsteinRecursive2010.run 0 (atWindow a b (-1)) 1=false ∧
    BernsteinRecursive2010.run 0 (atWindow a' b' (-1)) 1=false :=
  ⟨rfl,rfl⟩

def off : Row := ⟨[25,240,576],-7,by decide⟩
def kind (a b : Value) (ab : WindowSlope.le a b) (depth : Nat) : Option String :=
  (RawDyadicProbe.search off a b ab depth).map (fun r=>RawDyadicProbe.kind r.val)
theorem raw : kind a b (by decide) 1=none ∧ kind a b (by decide) 2=some "-5/24" :=
  ⟨rfl,rfl⟩
theorem rawAlias : kind a' b' (by decide) 1=none ∧ kind a' b' (by decide) 2=some "-5/24" :=
  ⟨rfl,rfl⟩

def lower := row 65535 (-524288) 1048576 1048576 (by decide)
def r₁ : Value := ⟨255,1024,by decide⟩
def r₂ : Value := ⟨257,1024,by decide⟩
theorem roots :
    (MasonGuardRational.read lower r₁).v=0 ∧
    (MasonGuardRational.read lower r₂).v=0 := ⟨rfl,rfl⟩

#eval (atWindow a b 1,atWindow a' b' 1)
#eval (kind a b (by decide) 1,kind a' b' (by decide) 2)
#print axioms near
#print axioms below
#print axioms rawAlias
#print axioms roots
end CoefficientPole.NonunitWindowAudit
