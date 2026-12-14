import PanelDistinct
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
namespace FreeProofAction.PanelDesign
open SuffixPanel (flag bits passes panel positive total seek)
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixWitness (Accept)
open RadixPhase (Letter base run digit)
open SuffixCount (count computed core)
open PowerPanel (distance diff different Apart tally)
variable {r d : Body} {n j k : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))
theorem interpreted (x : Body) (w : List (Letter r)) :
    Accept s (SuffixCache.classify r d 0 j x) w ↔ FactorsInto (.app d) (run digit x w) := by
  change run (SuffixDecode.edge r d j) _ w = SuffixCache.classify r d 0 j .x ↔ _
  rw [SuffixSharp.walk s]
  exact SuffixSharp.accepts s _

-- D and the radix are not coprime. Zero and the one-step reduced
-- modulus disagree before any digit, but never after a digit.
theorem isolated (bad : ¬RadixReader.Coprime r d) :
    ∃ a b : Label r d j, Accept s a [] ∧ ¬Accept s b [] ∧
      ∀ w : List (Letter r),w≠[] → (Accept s a w ↔ Accept s b w) := by
  let x := (core r d 1).app
  have pos : x ≠ .x := by unfold x;intro g;nomatch g
  have g : ¬FactorsInto (.app d) x := by
    intro u
    have t := (computed r d 1).modulus
    rw [VisibleSuffix.width,VisibleSuffix.width,mul_unit_right] at t
    have m : FactorsInto x (.app d) := ⟨_,(scale_comm ..).trans t⟩
    have eq := prefix_antisymm (factor_prefix_of_nonzero m (fun e=>nomatch e))
      (factor_prefix_of_nonzero u pos)
    exact bad (scale_cancel_positive (m:=x) pos
      (t.trans (eq.symm.trans ((scale_comm unit _).trans (mul_unit_right _)).symm)))
  have z : ActionPrimes.state (core r d 1) .x=ActionPrimes.state (core r d 1) x :=
    ((BinaryPhase.difference .x x).mpr (factors_refl_body _)).symm
  refine ⟨_,_,(interpreted s .x _).mpr (factor_zero_body _),
    fun h=>g ((interpreted s x _).mp h),?_⟩
  intro w e
  have l : 1≤w.length := by cases w with
    | nil => exact False.elim (e rfl)
    | cons _ _ => exact Nat.succ_pos _
  exact (interpreted ..).trans ((VisibleSuffix.forward (computed ..) z w l).trans (interpreted ..).symm)

theorem tally_zero (c : Mask k) : tally c=0 ↔ ∀ i,c i≠true := by
  constructor
  · intro h i g
    have t := SuffixPanel.remove_one c (SuffixPanel.erase c i) i g (fun _=>rfl) k (Nat.le_refl _) i.isLt
    have q := t.symm.trans h;nomatch q
  intro g
  apply Eq.trans _ (empty k)
  apply SuffixPanel.tally_eq _ _ _ _
  intro i _
  cases e : c i with
  | false => rfl
  | true => exact False.elim (g i e)

theorem singleton_bound (c : Mask k) (u : ∀ i j,c i=true → c j=true → i=j) : tally c≤1 := by
  cases seek (fun i=>c i=true) (fun _=>inferInstance) with
  | mk o h =>
    cases o with
    | none => exact Nat.le_trans (Nat.le_of_eq ((tally_zero c).mpr (fun i=>h i i.isLt))) (Nat.zero_le _)
    | some i =>
      have t := SuffixPanel.remove_one c (SuffixPanel.erase c i) i h.1 (fun _=>rfl) k (Nat.le_refl _) i.isLt
      apply Nat.le_of_eq
      apply t.trans
      apply congrArg Nat.succ
      apply (tally_zero _).mpr
      intro j g
      rw [SuffixPanel.erase] at g
      split at g
      · nomatch g
      · next e => exact e (u _ _ g h.1)

theorem shared_limit (bad : ¬RadixReader.Coprime r d) {h : Nat} (g : UniquePlan s p h) : h≤1 := by
  obtain ⟨a,b,t,f,u⟩ := isolated s bad
  have z (i) (l : diff (bits s p a) (bits s p b) i=true) : p i=[] := by
    cases e : p i with
    | nil => rfl
    | cons x w =>
      have ne : p i≠[] := fun q=>by rw [e] at q;nomatch q
      exact False.elim ((different ..).mp l
        (SuffixPanel.sameBool ((positive ..).trans ((u _ ne).trans (positive ..).symm))))
  exact Nat.le_trans (g.2 a b (fun e=>f (e ▸ t))) (singleton_bound _
    (fun i j l m=>g.1 i j ((z i l).trans (z j m).symm)))

theorem no_distinct (bad : ¬RadixReader.Coprime r d) {h : Nat} (l : 1<h) :
    distinctWidth s h=none :=
  (infeasible ..).mpr (fun _ p g=>Nat.not_lt_of_ge (shared_limit s p bad g) l)

theorem zero_cost : distinctWidth s 0=some 0 :=
  (feasible ..).mpr ⟨⟨(fun i=>nomatch i),(fun i=>nomatch i),fun _ _ _=>Nat.zero_le _⟩,
    fun _ _ _=>Nat.zero_le _⟩

theorem unit_cost : distinctWidth s 1=some (count r d 0 j - 1) := by
  apply (feasible ..).mpr
  constructor
  · refine ⟨panel s,fun _ _=>SuffixPanel.unique s,?_⟩
    intro a b ne
    apply Nat.pos_of_ne_zero
    intro g
    apply ne
    apply SuffixPanel.separates s a b
    intro i
    have e : bits s (panel s) a i=bits s (panel s) b i :=
      Decidable.byContradiction (fun t=>(tally_zero _).mp g i ((different ..).mpr t))
    apply Iff.trans (positive ..).symm
    rw [e]
    exact positive ..
  intro m q g
  have sep : SuffixPanel.Separates s q := by
    intro a b h
    by_cases e : a=b
    · exact e
    have f : distance (bits s q a) (bits s q b)=0 := by
      apply (tally_zero _).mpr
      intro i z
      exact (different ..).mp z (SuffixPanel.sameBool
        ((positive ..).trans ((h i).trans (positive ..).symm)))
    exact False.elim (Nat.ne_of_gt (g.2 a b e) f)
  have l := SuffixPanel.lower s q sep
  cases e : count r d 0 j with
  | zero => exact Nat.zero_le _
  | succ n => rw [e] at l;exact Nat.le_of_succ_le_succ l

#print axioms interpreted
#print axioms isolated
#print axioms tally_zero
#print axioms singleton_bound
#print axioms shared_limit
#print axioms no_distinct
#print axioms zero_cost
#print axioms unit_cost
end FreeProofAction.PanelDesign
