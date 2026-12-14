import SuffixWitness
set_option autoImplicit false
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixWitness (Accept)
open RadixPhase (Letter)

def Separates {r d : Body} {j k : Nat} (s : Ready r d j)
    (p : Fin k → List (Letter r)) :=
  ∀ i a : Label r d j, (∀ v, Accept s i (p v) ↔ Accept s a (p v)) → i=a

#print axioms Separates
end FreeProofAction.SuffixPanel
