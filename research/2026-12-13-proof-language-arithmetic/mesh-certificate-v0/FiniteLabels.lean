import ActionPrimes
set_option autoImplicit false
namespace FreeProofAction.ActionPrimes

-- Exactly the prefixes strictly below the positive divisor .app d.
def Slot (d : Body) := {r : Body // PrefixLE r d}

variable {d u v n : Body}

def home (d : Body) : Slot d := ⟨.x,zero_prefix d⟩

-- Neither quotient nor remainder nor numeric length is stored or
-- consulted. Test whether another free head fits. Wrap if it does not.
def advance (d r : Body) : Body :=
  match cut r d with
  | some (.app _) => .app r
  | _ => .x

theorem fits (d r : Body) : PrefixLE (advance d r) d := by
  unfold advance
  cases h : cut r d with
  | none => exact zero_prefix _
  | some t =>
    cases t with
    | x => exact zero_prefix _
    | app t => exact ⟨t,(splice_right_app r t).symm.trans ((cut_iff_splice _ _ _).mp h)⟩

def tick (s : Slot d) : Slot d := ⟨advance d s.val,fits _ _⟩
def state (d n : Body) : Slot d := interpret tick (home d) n
def marked (s : Slot d) := s.val=Body.x

private theorem step (d n : Body) :
    advance d (split d n).r = (split d (.app n)).r := by
  have h := Body.app.inj (split_ok d n).1
  have w := (cut_iff_splice (split d n).r d (split d n).left).mpr
    ((splice_comm _ _).trans h)
  rw [advance,w,split]
  generalize split d n = s
  cases s with
  | mk q r l => cases l <;> rfl

theorem position (d n : Body) : (state d n).val=(split d n).r := by
  induction n with
  | x => rfl
  | app n ih =>
    change advance d (state d n).val = _
    rw [ih,step]

theorem observe (d n : Body) : marked (state d n) ↔ Entails (.app d) n := by
  unfold marked
  rw [position]
  exact (test d n).symm

theorem reaches (s : Slot d) : state d s.val=s := by
  apply Subtype.ext
  rw [position]
  obtain ⟨l,p⟩ := s.property
  have ok : SplitOK d s.val ⟨.x,s.val,l⟩ :=
    ⟨congrArg Body.app ((splice_comm l s.val).trans p),rfl⟩
  exact (split_unique ok).2.symm

theorem period (s : Slot d) : interpret tick s (.app d)=s := by
  have h : state d (.app d)=home d := by
    apply Subtype.ext
    exact (observe _ _).mpr (propagate (factors_refl_body _))
  calc
    _ = interpret tick (state d s.val) (.app d) := congrArg (fun y => interpret tick y (.app d)) (reaches s).symm
    _ = interpret tick (home d) (splice (.app d) s.val) := (interpret_splice ..).symm
    _ = interpret tick (home d) (splice s.val (.app d)) := by rw [splice_comm]
    _ = interpret tick (state d (.app d)) s.val := interpret_splice ..
    _ = s := by rw [h];exact reaches s

-- The single concrete observer reflects the full invariant implication.
theorem finite_iff (d n : Body) :
    Preserves (tick (d:=d)) marked n ↔ Entails (.app d) n :=
  ⟨fun h => (observe _ _).mp (h (home d) rfl), fun h =>
    h _ tick marked (fun s e => by rw [period];exact e)⟩

-- Exact contextual distinguishability. In a comparable pair, append the
-- missing suffix of the longer state to both. The shorter cannot return.
private theorem distinguish (h : PrefixLE u v) (hv : PrefixLE v d)
    (e : ∀ t, Entails (.app d) (splice t v) → Entails (.app d) (splice t u)) : u=v := by
  obtain ⟨l,p⟩ := hv
  have m : splice (.app l) v = .app d := congrArg Body.app ((splice_comm l v).trans p)
  have g := e (.app l) (by rw [m]; exact propagate (factors_refl_body _))
  have k := factor_prefix_of_nonzero ((entails_iff _ _).mp g) (fun q => by cases q)
  obtain ⟨a,f⟩ := h
  have j : PrefixLE (splice (.app l) u) (.app d) :=
    ⟨a,by rw [splice_assoc,f,m]⟩
  exact suffix_unique (prefix_antisymm j k) m

theorem distinguish_slots (s t : Slot d)
    (e : ∀ a, Entails (.app d) (splice a s.val) ↔ Entails (.app d) (splice a t.val)) : s=t := by
  apply Subtype.ext
  rcases cut_compare s.val t.val with ⟨l,h⟩|⟨l,h⟩
  · exact distinguish ⟨l,(cut_iff_splice _ _ _).mp h⟩ t.property (fun a => (e a).mpr)
  · exact (distinguish ⟨l,(cut_iff_splice _ _ _).mp h⟩ s.property (fun a => (e a).mp)).symm

theorem sharp {A : Type} (f : A → A) (x : A) (P : A → Prop)
    (exactly : ∀ n, P (interpret f x n) ↔ Entails (.app d) n)
    (s t : Slot d) (e : interpret f x s.val=interpret f x t.val) : s=t := by
  apply distinguish_slots s t
  intro a
  apply (exactly _).symm.trans
  apply Iff.trans _ (exactly _)
  rw [interpret_splice,interpret_splice,e]

#print axioms fits
#print axioms position
#print axioms observe
#print axioms reaches
#print axioms period
#print axioms finite_iff
#print axioms distinguish_slots
#print axioms sharp
end FreeProofAction.ActionPrimes
