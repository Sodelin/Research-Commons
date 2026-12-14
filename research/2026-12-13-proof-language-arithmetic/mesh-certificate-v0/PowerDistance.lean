import PowerPanel
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- No retention or tightness premise. Arbitrary physical suffixes
   with multiplicity, Hamming distance on the transmitted responses. -/
namespace FreeProofAction.PowerPanel
open SuffixPanel (bits flag passes total positive seek tally_le)
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open RadixPhase (Letter)
open VisibleSuffix (width)
variable {r d : Body} {j k n m : Nat}
variable (s : Ready r d j) (power : Body.app d = width r n)
variable (p : Fin k → List (Letter r))

def tally (b : Fin k → Bool) := total b k (Nat.le_refl _)
def diff (b c : Fin k → Bool) (i : Fin k) := if b i=c i then false else true
def distance (b c : Fin k → Bool) := tally (diff b c)
def SameWord (v w : List (Letter r)) : Bool :=
  letI : DecidableEq Body := bodyEq
  letI : DecidableEq (Letter r) := by unfold Letter ActionPrimes.Slot;infer_instance
  if v=w then true else false
def occurrence (m : Nat) (i : Fin k) := SameWord (p i) (zeros r m)
def copies (m : Nat) := tally (occurrence p m)
def Apart (h : Nat) := ∀ a b : Label r d j, a≠b → h≤distance (bits s p a) (bits s p b)

theorem same (v w : List (Letter r)) : SameWord v w=true ↔ v=w := by
  unfold SameWord
  split
  · next e => exact ⟨fun _=>e,fun _=>rfl⟩
  · next e => exact ⟨fun h=>(nomatch h),fun h=>False.elim (e h)⟩

theorem different (b c : Fin k → Bool) (i : Fin k) :
    diff b c i=true ↔ b i≠c i := by
  unfold diff
  split
  · next e => exact ⟨fun h=>(nomatch h),fun h=>False.elim (h e)⟩
  · next e => exact ⟨fun _=>e,fun _=>rfl⟩

theorem mono (b c : Fin k → Bool) (v : ∀ i, b i=true → c i=true) :
    tally b≤tally c := by
  have g (m) (l : m≤k) : total b m l≤total c m l := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      rw [total,total]
      split
      · next e =>
        rw [if_pos (v _ e)]
        exact Nat.succ_le_succ (ih _)
      split
      · exact Nat.le_succ_of_le (ih _)
      exact ih _
  exact g _ _

-- Each adjacent-prefix pair realizes exactly the corresponding
-- multiplicity, including zero if a required suffix was omitted.
include power in
theorem realized (m : Nat) (l : m<n) :
    ∃ a b, a≠b ∧ distance (bits s p a) (bits s p b)=copies p m := by
  obtain ⟨a,b,ha,hb,g⟩ := crucial s power m l
  refine ⟨a,b,fun e=>hb (e ▸ ha),?_⟩
  apply SuffixPanel.tally_eq _ _ _ _ 
  intro i _
  apply SuffixPanel.sameBool
  apply Iff.trans (different ..)
  apply Iff.trans _ (same ..).symm
  constructor
  · intro h
    have q := same (p i) (zeros r m)
    cases e : SameWord (p i) (zeros r m) with
    | true => exact q.mp e
    | false =>
      have z : p i≠zeros r m := fun t=>by have y := q.mpr t;rw [e] at y;nomatch y
      exact False.elim (h (SuffixPanel.sameBool ((positive ..).trans
        ((g _ z).trans (positive ..).symm))))
  intro e h
  have y := (positive s p a i).mpr (e.symm ▸ ha)
  exact hb (e ▸ (positive s p b i).mp (h.symm.trans y))

include power in
theorem distance_iff (h : Nat) :
    Apart s p h ↔ ∀ m, m<n → h≤copies p m := by
  constructor
  · intro g m l
    obtain ⟨a,b,e,t⟩ := realized s power p m l
    exact t ▸ g a b e
  intro g a b ne
  have separated := (complete s power (fun i : Fin n=>zeros r i.val)).mpr
    (fun m l=>⟨⟨m,l⟩,rfl⟩)
  cases seek (fun i : Fin n=>flag s (zeros r i.val) a≠flag s (zeros r i.val) b)
      (fun _=>by infer_instance) with
  | mk o z =>
    cases o with
    | none =>
      apply False.elim
      apply ne
      apply separated a b
      intro i
      apply Iff.trans (passes ..).symm
      apply Iff.trans _ (passes ..)
      have e : flag s (zeros r i.val) a=flag s (zeros r i.val) b :=
        Decidable.byContradiction (z i i.isLt)
      rw [e]
    | some i =>
      apply Nat.le_trans (g i.val i.isLt)
      apply mono
      intro u t
      have e := (same ..).mp t
      apply (different ..).mpr
      change flag s (p u) a≠flag s (p u) b
      rw [e]
      exact z.1

#print axioms same
#print axioms different
#print axioms mono
#print axioms realized
#print axioms distance_iff

theorem lengths (r : Body) (m : Nat) : (zeros r m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

def short (n : Nat) (i : Fin k) := decide ((p i).length<n)

theorem budget_step (m : Nat) :
    tally (short p m)+copies p m ≤ tally (short p (m+1)) := by
  have g (t) (l : t≤k) : total (short p m) t l + total (occurrence p m) t l ≤
      total (short p (m+1)) t l := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih =>
      let i : Fin k := ⟨t,l⟩
      have a : short p m i=true → short p (m+1) i=true :=
        fun h=>decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h))
      have b : occurrence p m i=true → (p i).length=m :=
        fun h=>(congrArg List.length ((same ..).mp h)).trans (lengths r m)
      rw [total,total,total]
      split
      · next e =>
        rw [if_pos (a e),if_neg (show ¬occurrence p m i=true from
          fun v=>Nat.ne_of_lt (of_decide_eq_true e) (b v)),Nat.succ_add]
        exact Nat.succ_le_succ (ih _)
      split
      · next e =>
        have z : short p (m+1) i=true := decide_eq_true (Nat.lt_succ_of_le (Nat.le_of_eq (b e)))
        rw [if_pos z,Nat.add_succ]
        exact Nat.succ_le_succ (ih _)
      split
      · exact Nat.le_succ_of_le (ih _)
      exact ih _
  exact g _ _

include power in
theorem lower_distance {h : Nat} (q : Apart s p h) : h*n≤k := by
  have e := (distance_iff s power p h).mp q
  have f (m) (l : m≤n) : h*m ≤ tally (short p m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [Nat.mul_succ]
      exact Nat.le_trans (Nat.add_le_add (ih (Nat.le_of_succ_le l)) (e m l)) (budget_step p m)
  exact Nat.le_trans (f n (Nat.le_refl _)) (tally_le ..)

-- Extend a roster by h copies of a chosen physical word.
def extend (v : List (Letter r)) (h : Nat) (i : Fin (k+h)) :=
  if l : i.val<k then p ⟨i.val,l⟩ else v

theorem stretch (v : List (Letter r)) (h m : Nat) :
    copies (extend p v h) m =
      copies p m + if SameWord v (zeros r m) then h else 0 := by
  let t := occurrence (extend p v h) m
  have a (z) (l : z≤k) (b : z≤k+h) :
      total t z b=total (occurrence p m) z l := by
    induction z with
    | zero => rfl
    | succ z ih =>
      rw [total,total,ih _ _]
      have e : t ⟨z,b⟩ = occurrence p m ⟨z,l⟩ := by
        unfold t occurrence extend
        rw [dif_pos (show z<k from l)]
      rw [e]
  have c (z) (l : k+z≤k+h) : total t (k+z) l =
      copies p m + if SameWord v (zeros r m) then z else 0 := by
    induction z with
    | zero =>
      change total t k l = _
      rw [a _ (Nat.le_refl _)]
      split <;> rfl
    | succ z ih =>
      have e : t ⟨k+z,l⟩ = SameWord v (zeros r m) := by
        unfold t occurrence extend
        rw [dif_neg (Nat.not_lt_of_ge (Nat.le_add_right k z))]
      change total t ((k+z)+1) l = _
      rw [total,ih _,e]
      split <;> rfl
  exact c _ _

def blocks (r : Body) (h : Nat) : (n : Nat) → Fin (h*n) → List (Letter r)
  | 0 => fun i=>False.elim (Nat.not_lt_zero _ i.isLt)
  | n+1 => extend (blocks r h n) (zeros r n) h

theorem enough_blocks (r : Body) (h n m : Nat) (l : m<n) :
    h≤copies (blocks r h n) m := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    rw [blocks,stretch]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with z|z
    · rw [if_pos ((same ..).mpr (congrArg (zeros r) z.symm))]
      exact Nat.le_add_left _ _
    exact Nat.le_trans (ih z) (Nat.le_add_right _ _)

include s power in
theorem sharp (h : Nat) : Apart s (blocks r h n) h ∧
    ∀ k, ∀ q : Fin k → List (Letter r), Apart s q h → h*n≤k :=
  ⟨(distance_iff s power _ h).mpr (enough_blocks r h n),
    fun _ q g=>lower_distance s power q g⟩

#print axioms lengths
#print axioms budget_step
#print axioms lower_distance
#print axioms stretch
#print axioms blocks
#print axioms enough_blocks
#print axioms sharp
end FreeProofAction.PowerPanel
