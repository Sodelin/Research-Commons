import SuffixPrune
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Preserve *all* column responses, including constant all-negative
   ones. The extra ticket emits the single digit one, needed only
   when modulus and radix share a nontrivial divisor. -/
namespace FreeProofAction.PanelDesign
open SuffixPanel (panel separates flag passes bits positive seek Ticket emit)
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open RadixPhase (Letter base digit run)
open SuffixCount (count computed)
open PowerPanel (distance diff Apart extend)
variable {n k j : Nat} {r d : Body}
variable (s : Ready r d j) (p : Fin k → List (Letter r))

theorem coprime_of_one (a : Label r d j)
    (g : flag s [RadixReader.one r] a=true) : RadixReader.Coprime r d := by
  let x := SuffixDecode.decode r d j a
  have z : FactorsInto (.app d) (splice unit (substituteArrow (base r) x)) :=
    (reads ..).mp ((passes ..).mp g)
  have t := factors_trans (bodyGCD_dvd_left _ (base r)) z
  have f := factor_scale_right_body (bodyGCD_dvd_right (.app d) (base r)) x
  have h := factor_suffix_body (splice_comm _ unit) f t
  have b := bodyGCD_ne_zero_left (a:=Body.app d) (b:=base r) (fun e=>nomatch e)
  apply prefix_antisymm (factor_prefix_of_nonzero h (fun e=>nomatch e))
  cases e : bodyGCD (.app d) (base r) with
  | x => exact False.elim (b e)
  | app v => exact ⟨v,rfl⟩

theorem all_hit (g : RadixReader.Coprime r d) (w : List (Letter r)) :
    ∃ a, flag s w a=true := by
  have p := computed r d w.length
  rw [(SuffixStop.stationary (SuffixStop.coprime g) (Nat.zero_le w.length)).1,
    SuffixStop.zeroth] at p
  have t := p.modulus
  have z : bodyGCD (.app d) (VisibleSuffix.width r w.length)=unit :=
    scale_cancel_positive (m:=.app d) (fun e=>nomatch e)
      (t.trans ((scale_comm unit _).trans (mul_unit_right _)).symm)
  have e := p.stretch
  rw [z,scale_comm,mul_unit_right] at e
  rw [e] at p
  let x := (SuffixEuclid.solve d (VisibleSuffix.width r w.length) (VisibleSuffix.offset w)).val
  refine ⟨SuffixCache.classify r d 0 j x,(passes ..).mpr ?_⟩
  change run (SuffixDecode.edge r d j) _ w = SuffixCache.classify r d 0 j .x
  rw [SuffixSharp.walk s]
  apply (SuffixSharp.accepts s _).mpr
  rw [VisibleSuffix.formula]
  exact SuffixEuclid.solve_ok p _

abbrev Token (r d : Body) (j : Nat) := Option (Ticket r d j)

def unpack : Token r d j → List (Letter r)
  | none => [RadixReader.one r]
  | some u => emit s u

def pack (w : List (Letter r)) : Token r d j :=
  match seek (fun a=>flag s w a=true) (fun _=>inferInstance) with
  | ⟨none,_⟩ => none
  | ⟨some a,h⟩ =>
    some ⟨a,(SuffixPanel.find (fun n : Fin (ActionPrimes.rank d+1)=>
      ∀ c, flag s (SuffixPanel.candidate s a n.val) c=flag s w c)
      (fun _=>SuffixPanel.allCheck _ (fun _=>by infer_instance))
      (SuffixPanel.physical_reduce s a w ((passes ..).mp h.1))).val⟩

theorem packed (w : List (Letter r)) (a : Label r d j) :
    flag s (unpack s (pack s w)) a=flag s w a := by
  unfold pack
  split
  · next l _ =>
    apply SuffixPanel.sameBool
    refine ⟨?_,fun g=>False.elim (l a a.isLt g)⟩
    intro t
    obtain ⟨b,g⟩ := all_hit s (coprime_of_one s a t) w
    exact False.elim (l b b.isLt g)
  · next i h _ =>
    exact (SuffixPanel.find (fun n : Fin (ActionPrimes.rank d+1)=>
      ∀ c, flag s (SuffixPanel.candidate s i n.val) c=flag s w c)
      (fun _=>SuffixPanel.allCheck _ (fun _=>by infer_instance))
      (SuffixPanel.physical_reduce s i w ((passes ..).mp h.1))).property a

def render (z : Fin k → Token r d j) (i : Fin k) := unpack s (z i)

theorem congruent (p q : Fin k → List (Letter r))
    (g : ∀ i a, flag s (q i) a=flag s (p i) a) (a b : Label r d j) :
    distance (bits s q a) (bits s q b)=distance (bits s p a) (bits s p b) := by
  apply SuffixPanel.tally_eq _ _ _ _
  intro i _
  rw [diff,diff]
  change (if flag s (q i) a=flag s (q i) b then _ else _)=
    (if flag s (p i) a=flag s (p i) b then _ else _)
  rw [g,g]

theorem exact_pack (a b : Label r d j) :
    distance (bits s (render s (fun i=>pack s (p i))) a)
      (bits s (render s (fun i=>pack s (p i))) b)=
    distance (bits s p a) (bits s p b) :=
  congruent s p _ (fun i=>packed s (p i)) a b

#print axioms coprime_of_one
#print axioms all_hit
#print axioms pack
#print axioms packed
#print axioms congruent
#print axioms exact_pack

-- h copies of each original word; preserve order and track exact cost.
def repeatAll (h : Nat) : (n : Nat) → (Fin n → List (Letter r)) →
    Fin (h*n) → List (Letter r)
  | 0,_ => fun i=>False.elim (Nat.not_lt_zero _ i.isLt)
  | n+1,u => extend (repeatAll h n (fun i=>u ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩))
      (u ⟨n,Nat.lt_succ_self _⟩) h

theorem stretch (w : List (Letter r)) (h : Nat) (a b : Label r d j) :
    distance (bits s (extend p w h) a) (bits s (extend p w h) b)=
    distance (bits s p a) (bits s p b) + if flag s w a=flag s w b then 0 else h := by
  let t := diff (bits s (extend p w h) a) (bits s (extend p w h) b)
  let u := diff (bits s p a) (bits s p b)
  have q (m) (l : m≤k) (g : m≤k+h) :
      SuffixPanel.total t m g=SuffixPanel.total u m l := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [SuffixPanel.total,SuffixPanel.total,ih _ _]
      have e : t ⟨m,g⟩=u ⟨m,l⟩ := by
        change (if flag s (extend p w h ⟨m,g⟩) a=flag s (extend p w h ⟨m,g⟩) b
          then false else true) = _
        rw [extend,dif_pos (show m<k from l)]
        rfl
      rw [e]
  have z (m) (l : k+m≤k+h) :
      SuffixPanel.total t (k+m) l=PowerPanel.tally u + if flag s w a=flag s w b then 0 else m := by
    induction m with
    | zero =>
      change SuffixPanel.total t k l=_
      rw [q _ (Nat.le_refl _)]
      split <;> rfl
    | succ m ih =>
      have e : t ⟨k+m,l⟩=(if flag s w a=flag s w b then false else true) := by
        change (if flag s (extend p w h ⟨k+m,l⟩) a=flag s (extend p w h ⟨k+m,l⟩) b
          then false else true) = _
        rw [extend,dif_neg (Nat.not_lt_of_ge (Nat.le_add_right k m))]
      change SuffixPanel.total t ((k+m)+1) l=_
      rw [SuffixPanel.total,ih _,e]
      split <;> rfl
  exact z _ _

theorem boost (h : Nat) (a b : Label r d j) (i : Fin k)
    (e : flag s (p i) a≠flag s (p i) b) :
    h≤distance (bits s (repeatAll h k p) a) (bits s (repeatAll h k p) b) := by
  induction k with
  | zero => exact nomatch i
  | succ k ih =>
    rw [repeatAll,stretch]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with l|l
    · have f : (⟨k,Nat.lt_succ_self _⟩ : Fin (k+1))=i := Fin.ext l.symm
      rw [f,if_neg e]
      exact Nat.le_add_left _ _
    exact Nat.le_trans (ih _ ⟨i.val,l⟩ e) (Nat.le_add_right _ _)

def limit (h : Nat) := h*(count r d 0 j - 1)
def seed (h : Nat) := repeatAll h _ (panel s)

theorem supplies (h : Nat) : Apart s (seed s h) h := by
  intro a b ne
  cases seek (fun i=>flag s (panel s i) a≠flag s (panel s i) b) (fun _=>inferInstance) with
  | mk o g =>
    cases o with
    | none =>
      apply False.elim
      apply ne
      apply separates s a b
      intro i
      apply Iff.trans (passes ..).symm
      apply Iff.trans _ (passes ..)
      have t : flag s (panel s i) a=flag s (panel s i) b :=
        Decidable.byContradiction (g i i.isLt)
      rw [t]
    | some i => exact boost s _ h a b i g.1

#print axioms repeatAll
#print axioms stretch
#print axioms boost
#print axioms supplies
end FreeProofAction.PanelDesign
