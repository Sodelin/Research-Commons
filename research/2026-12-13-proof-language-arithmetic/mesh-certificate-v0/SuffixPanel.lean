import PanelSpec
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- A single nonadaptive test panel suffices for the entire minimal machine.
   Keep a shortest accepted word for each label except one with maximal
   first acceptance length. The omitted label need not be unique. -/
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open SuffixWitness (Accept Hit answer)
open RadixPhase (Letter)
open SuffixCount (count)
open SuffixDecode (decode)
variable {r d : Body} {j n k : Nat}

-- Direct bounded argmax. No nonempty-domain oracle: take the initial
-- state as seed and scan successively longer prefixes of the label set.
def best {n : Nat} (seed : Fin n) (f : Fin n → Nat) :
    (m : Nat) → m ≤ n → {a : Fin n // ∀ i : Fin n, i.val < m → f i ≤ f a}
  | 0,_ => ⟨seed,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | m+1,h =>
    let b := best seed f m (Nat.le_of_succ_le h)
    let c : Fin n := ⟨m,h⟩
    if g : f b.val ≤ f c then
      ⟨c,fun i hi=> by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
        · exact Nat.le_of_eq (congrArg f (Fin.ext e))
        exact Nat.le_trans (b.property i e) g⟩
    else
      ⟨b.val,fun i hi=> by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
        · exact Nat.le_trans (Nat.le_of_eq (congrArg f (show i=c from Fin.ext e)))
            (Nat.le_of_lt (Nat.lt_of_not_ge g))
        exact b.property i e⟩

-- Swap the removed index with the last index, then drop the last.
def skip : {n : Nat} → Fin n → Fin (n-1) → Fin n
  | 0,z,_ => nomatch z
  | n+1,z,u => if u.val=z.val then ⟨n,Nat.lt_succ_self n⟩ else ⟨u.val,Nat.lt_succ_of_lt u.isLt⟩

theorem omitted (z : Fin n) (u : Fin (n-1)) : skip z u ≠ z := by
  cases n with
  | zero => exact nomatch z
  | succ n =>
    rw [skip]
    split
    · next h =>
      intro e
      have g : n=z.val := congrArg Fin.val e
      exact Nat.ne_of_lt u.isLt (h.trans g.symm)
    · next h => exact fun e=>h (congrArg Fin.val e)

theorem present (z i : Fin n) (e : i≠z) : ∃ u, skip z u=i := by
  cases n with
  | zero => exact nomatch z
  | succ n =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with h|h
    · have l : z.val<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z.isLt)
        (fun g=>e (Fin.ext (h.trans g.symm)))
      refine ⟨⟨z.val,l⟩,?_⟩
      rw [skip,if_pos rfl]; exact Fin.ext h.symm
    refine ⟨⟨i.val,h⟩,?_⟩
    rw [skip,if_neg (show i.val≠z.val from fun g=>e (Fin.ext g))]

def probe (_s : Ready r d j) (i : Label r d j) : List (Letter r) :=
  let x := decode r d j i
  answer r d x x

theorem first_hit (s : Ready r d j) (i : Label r d j) :
    Accept s i (probe s i) ∧
    ∀ w, Accept s i w → (probe s i).length ≤ w.length := by
  let x := decode r d j i
  have h := (SuffixWitness.spec r d x x).2
  exact ⟨(reads s i _).mpr (h.1.elim id id),
    fun w g=>(h.2 w (.inl ((reads s i w).mp g))).1⟩

#print axioms best
#print axioms omitted
#print axioms present
#print axioms first_hit

theorem decides (s : Ready r d j) (i a : Label r d j)
    (l : (probe s i).length ≤ (probe s a).length)
    (u : Accept s a (probe s i)) : i=a := by
  obtain ⟨g,h⟩ := first_hit s i
  have e := VisibleSuffix.reflect_hit (SuffixCount.computed r d (probe s i).length)
    _ rfl ((reads s i _).mp g) ((reads s a _).mp u)
  apply (SuffixRelabel.identity s i).symm.trans
  apply (SuffixRelabel.unique s s i a).mp
  intro w
  rcases Nat.lt_or_ge w.length (probe s i).length with z|z
  · exact ⟨fun k=>False.elim (Nat.not_le_of_lt z (h w k)),
      fun k=>False.elim (Nat.not_le_of_lt z (Nat.le_trans l ((first_hit s a).2 w k)))⟩
  exact (reads s i w).trans ((VisibleSuffix.forward (SuffixCount.computed ..) e w z).trans
    (reads s a w).symm)

def last (s : Ready r d j) : Label r d j :=
  (best (SuffixSharp.machine s).accept (fun i=>(probe s i).length)
    (count r d 0 j) (Nat.le_refl _)).val

theorem longest (s : Ready r d j) (i : Label r d j) :
    (probe s i).length ≤ (probe s (last s)).length :=
  (best (SuffixSharp.machine s).accept (fun a=>(probe s a).length) _ (Nat.le_refl _)).property i i.isLt

def panel (s : Ready r d j) (u : Fin (count r d 0 j - 1)) :=
  probe s (skip (last s) u)

theorem covers (s : Ready r d j) (i : Label r d j) (e : i ≠ last s) :
    ∃ u, panel s u = probe s i := by
  obtain ⟨u,g⟩ := present _ _ e
  exact ⟨u,congrArg (probe s) g⟩

theorem separates (s : Ready r d j) : Separates s (panel s) := by
  have f (i a : Label r d j) (e : i≠last s) (l : (probe s i).length ≤ (probe s a).length)
      (g : ∀ v, Accept s i (panel s v) → Accept s a (panel s v)) : i=a := by
    obtain ⟨u,z⟩ := covers s i e
    have k := g u
    rw [z] at k
    exact decides s i a l (k (first_hit s i).1)
  intro i a e
  by_cases b : i=last s
  · by_cases c : a=last s
    · exact b.trans c.symm
    exact (f a i c (by rw [b];exact longest s a) (fun v=>(e v).mpr)).symm
  by_cases c : a=last s
  · exact f i a b (by rw [c];exact longest s i) (fun v=>(e v).mp)
  rcases Nat.le_total (probe s i).length (probe s a).length with h|h
  · exact f i a b h (fun v=>(e v).mp)
  exact (f a i c h (fun v=>(e v).mpr)).symm

theorem horizon (s : Ready r d j) (u : Fin (count r d 0 j - 1)) :
    (panel s u).length ≤ SuffixHorizon.length r d := by
  let i := skip (last s) u
  have b := omitted (last s) u
  rcases Nat.le_total (panel s u).length (SuffixHorizon.length r d) with l|l
  · exact l
  rcases Nat.eq_or_lt_of_le l with g|g
  · exact Nat.le_of_eq g.symm
  apply False.elim
  apply b
  apply (SuffixHorizon.least s _).mp (Nat.le_refl _)
  intro z h
  have k : z.length < (probe s i).length := Nat.lt_of_le_of_lt h g
  exact ⟨fun e=>False.elim (Nat.not_le_of_lt k ((first_hit s i).2 _ e)),
    fun e=>False.elim (Nat.not_le_of_lt k (Nat.le_trans (longest s i) ((first_hit s _).2 _ e)))⟩

-- The maximum length of this specific panel is optimal, even against
-- larger separating panels, with the degenerate empty panel allowed.
theorem height (s : Ready r d j) (p : Fin k → List (Letter r)) (h : Separates s p)
    (m : Nat) (q : ∀ u, (p u).length ≤ m) : SuffixHorizon.length r d ≤ m :=
  (SuffixHorizon.least s _).mpr fun i a e=>h i a (fun u=>e (p u) (q u))

theorem exact_height (s : Ready r d j) (m : Nat) :
    (∀ u, (panel s u).length ≤ m) ↔ SuffixHorizon.length r d ≤ m :=
  ⟨height s _ (separates s) m,fun h u=>Nat.le_trans (horizon s u) h⟩

#print axioms decides
#print axioms last
#print axioms longest
#print axioms panel
#print axioms covers
#print axioms separates
#print axioms horizon
#print axioms height
#print axioms exact_height

theorem probe_unique (s : Ready r d j) (i a : Label r d j)
    (e : probe s i=probe s a) : i=a :=
  decides s i a (Nat.le_of_eq (congrArg List.length e)) (e.symm ▸ (first_hit s a).1)

theorem inject {z : Fin n} {u v : Fin (n-1)} (e : skip z u=skip z v) : u=v := by
  cases n with
  | zero => exact nomatch z
  | succ n =>
    rw [skip,skip] at e
    split at e
    · next h =>
      split at e
      · next g => exact Fin.ext (h.trans g.symm)
      exact False.elim (Nat.ne_of_lt v.isLt (congrArg Fin.val e.symm))
    split at e
    · exact False.elim (Nat.ne_of_lt u.isLt (congrArg Fin.val e))
    exact Fin.ext (congrArg (@Fin.val (n+1)) e)

theorem unique (s : Ready r d j) {u v : Fin (count r d 0 j - 1)}
    (e : panel s u = panel s v) : u=v := inject (probe_unique s _ _ e)

-- No readiness proof or deletion index needs to be supplied by caller.
theorem compiled (r d : Body) : Ready r d (SuffixSharp.depth r d) :=
  SuffixSharp.necessary ((SuffixSharp.least r d _).mp (Nat.le_refl _))

def roster (r d : Body) := panel (compiled r d)

theorem correct (r d : Body) :
    Separates (compiled r d) (roster r d) ∧
    (∀ u v, roster r d u = roster r d v → u=v) ∧
    (∀ m, (∀ u, (roster r d u).length ≤ m) ↔ SuffixHorizon.length r d ≤ m) :=
  ⟨separates _,fun _ _=>unique _,exact_height _⟩

#print axioms probe_unique
#print axioms inject
#print axioms unique
#print axioms roster
#print axioms correct

def readRoster (r d : Body) :=
  (List.finRange (count r d 0 (SuffixSharp.depth r d) - 1)).map
    fun i=>(roster r d i).reverse.map (fun a=>ActionPrimes.rank a.val)
#eval readRoster (PrimeOrbit.body 8) (PrimeOrbit.body 15)
#eval readRoster (PrimeOrbit.body 8) .x
end FreeProofAction.SuffixPanel
