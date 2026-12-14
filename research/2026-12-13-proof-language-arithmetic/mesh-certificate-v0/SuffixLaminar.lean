import SuffixCoprime
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- An extended check that is itself a physical suffix is much more
   restrictive than an appended, computed parity bit. -/
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open SuffixCount (count computed)
open SuffixWitness (Accept)
open RadixPhase (Letter)
open VisibleSuffix (forward reflect_hit)
variable {r d : Body} {j k : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (sep : Separates s p) (tight : count r d 0 j=k+1)
variable (w : List (Letter r))

theorem passes (a : Label r d j) : flag s w a=true ↔ Accept s a w := positive ..

theorem extends_hit (v : List (Letter r)) (a b : Label r d j)
    (l : v.length≤w.length) (va : Accept s a v) (vb : Accept s b v)
    (wa : Accept s a w) : Accept s b w := by
  have e := reflect_hit (computed ..) v rfl ((reads s a v).mp va) ((reads s b v).mp vb)
  exact (reads s b _).mpr ((forward (computed ..) e w l).mp ((reads s a w).mp wa))

-- If two hit sets meet, one of them contains the other.
theorem nested_hits (v : List (Letter r)) (a : Label r d j)
    (wa : Accept s a w) (va : Accept s a v) :
    (∀ b, Accept s b w → Accept s b v) ∨ (∀ c, Accept s c v → Accept s c w) := by
  rcases Nat.le_total w.length v.length with z|z
  · exact .inl (fun b h=>extends_hit s v w a b z wa h va)
  exact .inr (fun c h=>extends_hit s w v a c z va h wa)

include sep tight in
theorem has_code (a : Label r d j) (l : 1≤weight s p a) :
    ∃ u, panelCode s p a=some u := by
  cases e : panelCode s p a with
  | some u => exact ⟨_,rfl⟩
  | none =>
    have z := (code_owner s p sep tight a).symm.trans (congrArg (owner s p sep tight) e)
    rw [(root_iff s p sep tight a).mp z] at l
    exact False.elim (Nat.not_lt_zero _ l)

include sep tight in
theorem down (a : Label r d j) {n : Nat} (l : n+1≤weight s p a) :
    n≤weight s p (parent s p sep tight a) := by
  obtain ⟨u,e⟩ := has_code s p sep tight a (Nat.le_trans (Nat.succ_pos _) l)
  rw [decreases s p sep tight a u e] at l
  exact Nat.le_of_succ_le_succ l

-- If A (grandchild) hit the check, C (grandparent) would also hit it,
-- but B would miss. The existing column erased on B→C hits A and B,
-- missing C. This is a forbidden crossing.
include sep tight in
theorem depth_two_miss (h : Protects s p (flag s w)) (a : Label r d j)
    (l : 2≤weight s p a) : flag s w a=false := by
  let b := parent s p sep tight a
  let c := parent s p sep tight b
  obtain ⟨u,e⟩ := has_code s p sep tight a (Nat.le_trans (Nat.succ_pos 1) l)
  obtain ⟨v,f⟩ := has_code s p sep tight b (down s p sep tight a l)
  have g : flag s w a= !(flag s w b) := color s p sep tight _ h a u e
  have i : flag s w b= !(flag s w c) := color s p sep tight _ h b v f
  have av := (inspect_iff ..).mp (step s p sep tight a u e).2.1
  obtain ⟨bv,t,_⟩ := step s p sep tight b v f
  have hit : Accept s a (p v) := ((erase_yes s p a u v).mp ((av v).symm.trans bv)).2
  cases m : flag s w a with
  | false => rfl
  | true =>
    have cm : flag s w c=true := by rw [i,Bool.not_not] at g; exact g.symm.trans m
    rcases nested_hits s w (p v) a ((passes ..).mp m) hit with z|z
    · have bad := (positive ..).mpr (z c ((passes ..).mp cm))
      have y := (inspect_iff ..).mp t v
      change bits s p c v= _ at y
      rw [y,erase,if_pos rfl] at bad
      nomatch bad
    have bad := (passes ..).mpr (z b ((positive ..).mp bv))
    rw [bad,m] at g
    nomatch g

include sep tight in
theorem depth_obstruction (a : Label r d j) (l : 3≤weight s p a) :
    ¬ Protects s p (flag s w) := by
  intro h
  obtain ⟨u,e⟩ := has_code s p sep tight a (Nat.le_trans (Nat.succ_pos 2) l)
  have g := color s p sep tight _ h a u e
  rw [depth_two_miss s p sep tight w h a (Nat.le_of_succ_le l),
    depth_two_miss s p sep tight w h _ (down s p sep tight a l)] at g
  nomatch g

#print axioms passes
#print axioms extends_hit
#print axioms nested_hits
#print axioms has_code
#print axioms down
#print axioms depth_two_miss
#print axioms depth_obstruction

-- Binary division by eight gives a concrete failure, checked by the kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem binary_eight (v : List (Letter .x)) :
    ¬ Protects (compiled .x (PrimeOrbit.body 7)) (roster .x (PrimeOrbit.body 7))
      (flag (compiled .x (PrimeOrbit.body 7)) v) :=
  depth_obstruction _ _ (separates _) rfl v
    (SuffixSharp.machine (compiled .x (PrimeOrbit.body 7))).accept (Nat.le_refl 3)

#print axioms binary_eight
#eval readRoster .x (PrimeOrbit.body 7)
#eval weight (compiled .x (PrimeOrbit.body 7)) (roster .x (PrimeOrbit.body 7))
    (SuffixSharp.machine (compiled .x (PrimeOrbit.body 7))).accept
end FreeProofAction.SuffixPanel
