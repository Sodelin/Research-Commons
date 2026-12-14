import SuffixPhysical
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- A fixed minimum-width panel is retained. Extras are physical suffix
   queries, indexed with multiplicity. Detection concerns one flipped
   transmitted reply, not an adversarially faulty shared oracle. -/
namespace FreeProofAction.SuffixPanel
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter)
open ActionPrimes (rank)
variable {r d : Body} {j k m : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (sep : Separates s p) (tight : count r d 0 j=k+1)
variable (q : Fin m → List (Letter r))

-- Any single-bit change to a payload that is itself another legal
-- payload must disagree in some additional check. A flipped check
-- alone is detected automatically: the unchanged payload is injective.
def Detects : Prop :=
  ∀ a c u, ValidBits s p c (toggle (bits s p a) u) →
    ∃ i, flag s (q i) c ≠ flag s (q i) a

def Crosses (sep : Separates s p) (tight : count r d 0 j=k+1)
    (u : Fin k) (w : List (Letter r)) :=
  flag s w (anchors s p sep tight u false) ≠ flag s w (anchors s p sep tight u true)

def EdgeCover (sep : Separates s p) (tight : count r d 0 j=k+1)
    (q : Fin m → List (Letter r)) :=
  ∀ u, ∃ i, Crosses s p sep tight u (q i)

include sep tight in
theorem adjacent_pair (u : Fin k) :
    ValidBits s p (anchors s p sep tight u false)
      (toggle (bits s p (anchors s p sep tight u true)) u) := by
  let a := owner s p sep tight (some u)
  obtain ⟨g,l,_⟩ := step s p sep tight a u (owner_code ..)
  have b := (inspect_iff ..).mp l
  exact fun v=>(b v).trans (toggle_down g v).symm

include sep tight in
theorem oriented (a c : Label r d j) (u : Fin k)
    (h : bits s p a u=true) (e : ValidBits s p c (erase (bits s p a) u)) :
    a=anchors s p sep tight u true ∧ c=anchors s p sep tight u false := by
  obtain ⟨g,t⟩ := (unique_step s p sep tight a c u ((positive ..).mp h)).mp e
  have l := (code_owner s p sep tight a).symm.trans (congrArg (owner s p sep tight) g)
  exact ⟨l,t.trans (congrArg (parent s p sep tight) l)⟩

include sep tight in
theorem edge_iff : Detects s p q ↔ EdgeCover s p sep tight q := by
  constructor
  · exact fun h u=>h _ _ u (adjacent_pair s p sep tight u)
  intro h a c u e
  obtain ⟨i,l⟩ := h u
  refine ⟨i,?_⟩
  cases w : bits s p a u with
  | true =>
    obtain ⟨ha,hc⟩ := oriented s p sep tight a c u w (fun v=>(e v).trans (toggle_down w v))
    rw [ha,hc]
    exact l
  | false =>
    obtain ⟨t,g⟩ := toggle_up w
    have f : ValidBits s p a (erase (bits s p c) u) := by
      intro v
      rw [g v,erase,erase,e v]
    obtain ⟨hc,ha⟩ := oriented s p sep tight c a u ((e u).trans t) f
    rw [ha,hc]
    exact Ne.symm l

-- A surviving family missing an edge exhibits two genuine signatures
-- identical except at exactly that payload position.
include sep tight in
theorem uncovered (u : Fin k) (h : ∀ i, ¬ Crosses s p sep tight u (q i)) :
    ∃ a c, a≠c ∧ ValidBits s p c (toggle (bits s p a) u) ∧
      ∀ i, flag s (q i) c = flag s (q i) a := by
  have l := step s p sep tight (owner s p sep tight (some u)) u (owner_code ..)
  refine ⟨_,_,Ne.symm l.2.2,adjacent_pair s p sep tight u,?_⟩
  intro i
  by_cases e : flag s (q i) (anchors s p sep tight u false) =
      flag s (q i) (anchors s p sep tight u true)
  · exact e
  exact False.elim (h i e)

theorem twice : Detects s p p := by
  intro a c u e
  refine ⟨u,?_⟩
  change bits s p c u ≠ bits s p a u
  rw [e u,toggle,if_pos rfl]
  exact fun q=>(Bool.eq_not_self _).mp q.symm

include sep tight in
theorem own_column (u v : Fin k) : Crosses s p sep tight u (p v) ↔ v=u := by
  change bits s p (anchors s p sep tight u false) v ≠ bits s p (anchors s p sep tight u true) v ↔ _
  rw [adjacent_pair s p sep tight u v,toggle]
  by_cases h : v=u
  · rw [if_pos h]
    exact ⟨fun _=>h,fun _ e=>(Bool.eq_not_self _).mp e.symm⟩
  rw [if_neg h]
  exact ⟨fun e=>False.elim (e rfl),fun g=>False.elim (h g)⟩

include sep tight in
theorem repeats_iff (f : Fin m → Fin k) :
    Detects s p (fun i=>p (f i)) ↔ ∀ u, ∃ i, f i=u := by
  apply (edge_iff s p sep tight _).trans
  exact ⟨fun h u=>(h u).elim (fun i l=>⟨i,(own_column s p sep tight u (f i)).mp l⟩),
    fun h u=>(h u).elim (fun i l=>⟨i,(own_column s p sep tight u (f i)).mpr l⟩)⟩

#print axioms adjacent_pair
#print axioms oriented
#print axioms edge_iff
#print axioms uncovered
#print axioms twice
#print axioms own_column
#print axioms repeats_iff

-- In the repeated-original-only model the exact extra width is k.
include sep tight in
theorem repeated_minimum (f : Fin m → Fin k)
    (h : Detects s p (fun i=>p (f i))) : k≤m := by
  have g := (repeats_iff s p sep tight f).mp h
  have z : Separates s (fun i=>p (f i)) := by
    intro a b e
    apply sep a b
    intro u
    obtain ⟨i,t⟩ := g u
    rw [←t]
    exact e i
  have l := lower s _ z
  rw [tight] at l
  exact Nat.le_of_succ_le_succ l

-- Inspect exactly k original owner edges, not all pairs of states.
def checker (sep : Separates s p) (tight : count r d 0 j=k+1)
    (q : Fin m → List (Letter r)) : Bool :=
  @decide _ (allCheck (fun u=>∃ i, Crosses s p sep tight u (q i))
    (fun u=>match seek (fun i=>Crosses s p sep tight u (q i))
      (fun _=>by unfold Crosses;infer_instance) with
    | ⟨none,g⟩ => .isFalse (fun l=>l.elim (fun i h=>g i i.isLt h))
    | ⟨some i,g⟩ => .isTrue ⟨i,g.1⟩))

theorem bool_ok {A : Prop} (inst : Decidable A) :
    @decide A inst=true ↔ A := by
  cases inst with
  | isTrue h => exact ⟨fun _=>h,fun _=>rfl⟩
  | isFalse h => exact ⟨fun e=>(nomatch e),fun e=>False.elim (h e)⟩

include sep tight in
theorem checker_ok : checker s p sep tight q=true ↔ Detects s p q :=
  Iff.trans (bool_ok _) (edge_iff s p sep tight q).symm

#print axioms repeated_minimum
#print axioms checker
#print axioms checker_ok

-- All physically useful columns can be replaced by a bounded catalogue.
-- If nobody accepts w, any replacement is safe; it covered no edge.
abbrev Ticket (r d : Body) (j : Nat) :=
  Label r d j × Fin (rank d+1)

def emit (c : Ticket r d j) :=
  candidate s c.1 c.2.val

def pack (w : List (Letter r)) : Ticket r d j :=
  match seek (fun a=>flag s w a=true) (fun _=>by infer_instance) with
  | ⟨none,_⟩ => ⟨(SuffixSharp.machine s).accept,⟨0,Nat.succ_pos _⟩⟩
  | ⟨some a,h⟩ =>
    ⟨a,(find (fun n : Fin (rank d+1)=>∀ c, flag s (candidate s a n.val) c=flag s w c)
      (fun _=>allCheck _ (fun _=>by infer_instance))
      (physical_reduce s a w ((passes ..).mp h.1))).val⟩

theorem preserve (w : List (Letter r)) (a b : Label r d j)
    (g : flag s w a ≠ flag s w b) :
    ∀ c, flag s (emit s (pack s w)) c=flag s w c := by
  unfold pack
  split
  · next l _ =>
    have f (z : Label r d j) : flag s w z=false := by
      cases e : flag s w z with
      | false => rfl
      | true => exact False.elim (l z z.isLt e)
    exact False.elim (g ((f a).trans (f b).symm))
  · next i h _ =>
    exact (find (fun n : Fin (rank d+1)=>∀ c, flag s (candidate s i n.val) c=flag s w c)
      (fun _=>allCheck _ (fun _=>by infer_instance))
      (physical_reduce s i w ((passes ..).mp h.1))).property

theorem compress (h : Detects s p q) :
    Detects s p (fun i=>emit s (pack s (q i))) := by
  intro a c u v
  obtain ⟨i,g⟩ := h a c u v
  have l := preserve s (q i) c a g
  exact ⟨i,by rw [l,l];exact g⟩

-- No theorem here that the emitted queries are distinct: repetitions
-- count as separately transmitted replies, even to the same word.
include sep tight in
theorem budget (n : Nat) :
    (∃ q : Fin n → List (Letter r), Detects s p q) ↔
    ∃ t : Fin n → Ticket r d j, checker s p sep tight (fun i=>emit s (t i))=true := by
  constructor
  · rintro ⟨q,g⟩
    exact ⟨fun i=>pack s (q i),(checker_ok ..).mpr (compress s p q g)⟩
  rintro ⟨t,g⟩
  exact ⟨_,(checker_ok ..).mp g⟩

#print axioms pack
#print axioms preserve
#print axioms compress
#print axioms budget

#eval let s := compiled .x (PrimeOrbit.body 7)
      let t := panel s
      (checker s t (separates s) rfl t,
       checker s t (separates s) rfl (fun _ : Fin 3=>[]))
end FreeProofAction.SuffixPanel
