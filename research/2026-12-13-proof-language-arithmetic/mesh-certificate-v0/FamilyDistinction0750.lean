import CommonReplayFlatIntegration0738
import Lean.Util.CollectAxioms

namespace FamilyDistinction0750

/-- This is an explicitly chosen common theorem view, not a canonical partition. -/
structure Family (Index : Type) where
  theoremAt : Index → Prop

/-- Exact only on the declared scope. No assertion is made outside it. -/
structure ExactEdge {Index : Type} (source target : Family Index)
    (scope : Index → Prop) : Prop where
  preserve : ∀ i, scope i → source.theoremAt i → target.theoremAt i
  reflect : ∀ i, scope i → target.theoremAt i → source.theoremAt i

theorem exactEdge_iff {Index : Type} (s t : Family Index) (scope : Index → Prop) :
    ExactEdge s t scope ↔ ∀ i, scope i → (s.theoremAt i ↔ t.theoremAt i) :=
  ⟨fun h i hi => ⟨h.preserve i hi,h.reflect i hi⟩,
   fun h => ⟨fun i hi => (h i hi).mp,fun i hi => (h i hi).mpr⟩⟩

theorem composeEdge {Index : Type} {a b c : Family Index} {u v : Index → Prop}
    (ab : ExactEdge a b u) (bc : ExactEdge b c v) :
    ExactEdge a c (fun i => u i ∧ v i) :=
  ⟨fun i hi e => bc.preserve i hi.2 (ab.preserve i hi.1 e),
   fun i hi e => ab.reflect i hi.1 (bc.reflect i hi.2 e)⟩

theorem distinctionBlocks {Index : Type} {a b : Family Index} {u : Index → Prop}
    (i : Index) (hi : u i) (ha : a.theoremAt i) (hb : ¬ b.theoremAt i) :
    ¬ ExactEdge a b u := fun h => hb (h.preserve i hi ha)

abbrev ClosedQuestions := BlindB9T5.Tree × BlindB9T5.Tree

def rewriting : Family ClosedQuestions :=
  ⟨fun t => BlindB9T5.J t.1 t.2⟩

def evaluation : Family ClosedQuestions :=
  ⟨fun t => BlindK7Q3.J (BlindB9T5.readT t.1) (BlindB9T5.readT t.2)⟩

def binary : Family ClosedQuestions :=
  ⟨fun t => LabBits.compute (BlindB9T5.readT t.1) = LabBits.compute (BlindB9T5.readT t.2)⟩

theorem rewritingToEvaluation : ExactEdge rewriting evaluation (fun _ => True) :=
  (exactEdge_iff _ _ _).mpr (fun t _ => BlindB9T5.bridge t.1 t.2)

theorem evaluationToBinary : ExactEdge evaluation binary (fun _ => True) :=
  (exactEdge_iff _ _ _).mpr (fun t _ => LabBits.binary (BlindB9T5.readT t.1) (BlindB9T5.readT t.2))

theorem derivedBinaryRoute : ExactEdge rewriting binary (fun _ => True) :=
  (exactEdge_iff _ _ _).mpr (fun t _ =>
    (exactEdge_iff _ _ _).mp (composeEdge rewritingToEvaluation evaluationToBinary) t ⟨trivial,trivial⟩)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  logInfo m!"FAMILY-INDEX imported modules (toolchain + local): {env.allImportedModuleNames.size}"
  for (role, n) in [
    ("exact closed edge", `BlindB9T5.bridge),
    ("exact closed representation", `LabBits.binary),
    ("distinct open scope", `RewriteTransport0720.proof_and_refusal),
    ("bare open decision", `BlindB9T5.Open.classify),
    ("strengthened open decision", `BlindK7Q3.Open.symbolic),
    ("recipient rule-license transport", `CommonReplay0738.source_replay)] do
    if !env.contains n then throwError "Family certificate not found: {n}"
    let idx := env.getModuleIdxFor? n
    let mod := idx.bind (fun i => env.allImportedModuleNames[i.toNat]?)
    let ax ← collectAxioms n
    if ax.contains `sorryAx then throwError "Family certificate has a sorry dependency: {n}"
    logInfo m!"FAMILY | {role} | {n} | module {mod} | axioms {ax}"

#print axioms composeEdge
#print axioms distinctionBlocks
#print axioms derivedBinaryRoute
end FamilyDistinction0750
