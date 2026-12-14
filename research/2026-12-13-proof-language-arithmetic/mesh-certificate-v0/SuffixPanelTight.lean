import SuffixPanelBound
set_option autoImplicit false

/- Equality case for *every* tight panel, not just the constructive one.
   When the state count fills the bound, every code must be used.
   The deterministic tie convention is that of SuffixPanel.choose. -/
namespace FreeProofAction.SuffixPanel
variable {k n : Nat}

theorem full (encode : Fin n → Option (Fin k))
    (inj : ∀ a b, encode a = encode b → a=b) (tight : n = k+1)
    (o : Option (Fin k)) : ∃ a, encode a = o := by
  let g (i : Nat) := if h : i<n then encode ⟨i,h⟩ else o
  obtain ⟨i,j,l,b,e⟩ := PrimeOrbit.pigeon n (fun i => number (g i))
    (fun _ _ => tight.symm ▸ number_bound _)
  have hit := number_unique (g i) (g j) e
  have a := Nat.lt_of_lt_of_le l b
  unfold g at hit
  rw [dif_pos a] at hit
  rcases Nat.eq_or_lt_of_le b with q|q
  · rw [dif_neg (Nat.not_lt_of_ge (Nat.le_of_eq q.symm))] at hit
    exact ⟨⟨i,a⟩,hit⟩
  rw [dif_pos q] at hit
  exact False.elim (Nat.ne_of_lt l (congrArg Fin.val (inj _ _ hit)))

theorem saturated (hit : Fin n → Fin k → Prop)
    (test : ∀ a i, Decidable (hit a i)) (cost : Fin k → Nat)
    (lock : Locked hit cost) (sep : ∀ a b, (∀ v, hit a v ↔ hit b v) → a=b)
    (tight : n = k+1) (o : Option (Fin k)) :
    ∃ a, code (hit a) (test a) cost = o ∧ Winner (hit a) cost k o ∧
      ∀ b, code (hit b) (test b) cost = o → b=a := by
  have inj := code_injective hit test cost lock sep
  obtain ⟨a,ha⟩ := full (fun a => code (hit a) (test a) cost) inj tight o
  have g := code_spec (hit a) (test a) cost
  rw [ha] at g
  exact ⟨a,ha,g,fun b hb => inj b a (hb.trans ha.symm)⟩

open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixWitness (Accept)
open RadixPhase (Letter)
open SuffixCount (count)
variable {r d : Body} {j : Nat}

theorem all_miss (s : Ready r d j) (p : Fin k → List (Letter r))
    (sep : Separates s p) (tight : count r d 0 j = k+1) :
    ∃ a : Label r d j, (∀ v, ¬ Accept s a (p v)) ∧
      ∀ b, (∀ v, ¬ Accept s b (p v)) → b=a := by
  obtain ⟨a,_,g,_⟩ := saturated _ (fun a v => testLabel s a (p v))
    _ (locked s p) sep tight none
  have miss (v : Fin k) : ¬ Accept s a (p v) := g v v.isLt
  exact ⟨a,miss,fun b h => sep b a (fun v =>
    ⟨fun t => False.elim (h v t),fun t => False.elim (miss v t)⟩)⟩

def panelCode (s : Ready r d j) (p : Fin k → List (Letter r)) (a : Label r d j) :=
  code (fun v => Accept s a (p v)) (fun v => testLabel s a (p v))
    (fun v => (p v).length)

theorem every_slot (s : Ready r d j) (p : Fin k → List (Letter r))
    (sep : Separates s p) (tight : count r d 0 j = k+1) (u : Fin k) :
    ∃ a, panelCode s p a = some u ∧ Accept s a (p u) ∧
      (∀ v, Accept s a (p v) → (p u).length ≤ (p v).length) ∧
      ∀ b, panelCode s p b = some u → b=a := by
  obtain ⟨a,ha,g,hb⟩ := saturated _ (fun a v => testLabel s a (p v))
    _ (locked s p) sep tight (some u)
  exact ⟨a,ha,g.1,fun v => g.2 v v.isLt,hb⟩

#print axioms full
#print axioms saturated
#print axioms all_miss
#print axioms panelCode
#print axioms every_slot
end FreeProofAction.SuffixPanel
