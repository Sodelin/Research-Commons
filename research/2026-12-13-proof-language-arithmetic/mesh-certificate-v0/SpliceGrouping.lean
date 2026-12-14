import AdmittedSplice
set_option autoImplicit false

/- Nolan Downard's proof-language project. Exact grouping criteria for
   AdmittedSplice (Research-Commons 3232da3893838aee9cecfa9a4b171cc9cf7d859e).
   Relations are compared pointwise. "Greatest" means greatest by inclusion,
   not merely maximal. No assumption of finiteness, isolation or choice. -/
namespace AdmittedSplice.Grouping
universe u v w t
variable {I : Type u} {Y : Type v} {X : Type w} {M : Type t}
variable (read : I → Y → Prop) (enter : X → M → Prop) (offer : M → Y → Prop)

def Sub (R S : M → M → Prop) : Prop := ∀ a b, R a b → S a b

-- A grouping is judged by the original observations, not by the criterion.
def Sound (E : M → M → Prop) : Prop :=
  Equivalence E ∧
  ∀ x, Same read (pooled enter offer E x) (direct enter offer x)

def Mutual (a b : M) : Prop :=
  Safe read enter offer a b ∧ Safe read enter offer b a

theorem sound_iff (E : M → M → Prop) :
    Sound read enter offer E ↔ Equivalence E ∧ Sub E (Mutual read enter offer) := by
  constructor
  · rintro ⟨eqv,h⟩
    have k := (preserve_iff read enter offer E eqv.refl).mp h
    exact ⟨eqv,fun a b e => ⟨k a b e,k b a (eqv.symm e)⟩⟩
  · rintro ⟨eqv,h⟩
    exact ⟨eqv,(preserve_iff read enter offer E eqv.refl).mpr
      (fun a b e => (h a b e).1)⟩

theorem self (a : M) : Mutual read enter offer a a := by
  have h : Safe read enter offer a a :=
    local_safe read enter offer (mono read (fun _ p => p))
  exact ⟨h,h⟩

-- Simultaneous requests need not themselves be symmetric or reflexive.
-- Walk is their least equivalence closure; it does not enumerate paths.
inductive Walk (R : M → M → Prop) : M → M → Prop
  | stay (a : M) : Walk R a a
  | edge {a b : M} : R a b → Walk R a b
  | back {a b : M} : Walk R a b → Walk R b a
  | join {a b c : M} : Walk R a b → Walk R b c → Walk R a c

theorem walk_equiv (R : M → M → Prop) : Equivalence (Walk R) :=
  ⟨Walk.stay, Walk.back, Walk.join⟩

theorem least {R E : M → M → Prop} (e : Equivalence E) (h : Sub R E) :
    Sub (Walk R) E := by
  intro a b p
  induction p with
  | stay a => exact e.refl a
  | edge q => exact h _ _ q
  | back _ ih => exact e.symm ih
  | join _ _ ih jk => exact e.trans ih jk

-- For any indexed family F, take R a b := ∃ i, F i a b.
-- All requested identifications fit in one sound grouping iff every
-- connected pair is safe. In that event Walk R itself is the least one.
theorem compatible_iff (R : M → M → Prop) :
    (∃ E, Sound read enter offer E ∧ Sub R E) ↔
      Sub (Walk R) (Safe read enter offer) := by
  constructor
  · rintro ⟨E,h,k⟩
    have e := (sound_iff read enter offer E).mp h
    exact fun a b p => (e.2 a b (least e.1 k a b p)).1
  · intro h
    exact ⟨Walk R, ⟨walk_equiv R,
      (preserve_iff read enter offer _ (Walk.stay (R := R))).mpr h⟩,
      fun _ _ p => .edge p⟩

-- Each mutually safe pair can actually be merged on its own. This
-- realization is what makes transitivity necessary, not just sufficient.
def Pair (a b x y : M) : Prop :=
  x = y ∨ ((x = a ∨ x = b) ∧ (y = a ∨ y = b))

theorem pair_equiv (a b : M) : Equivalence (Pair a b) := by
  constructor
  · exact fun _ => .inl rfl
  · exact fun h => h.elim (fun e => .inl e.symm) (fun p => .inr ⟨p.2,p.1⟩)
  · intro x y z h k
    rcases h with rfl | p
    · exact k
    rcases k with rfl | q
    · exact .inr p
    exact .inr ⟨p.1,q.2⟩

theorem realizable_iff (a b : M) :
    (∃ E, Sound read enter offer E ∧ E a b) ↔ Mutual read enter offer a b := by
  constructor
  · exact fun ⟨E,h,e⟩ => ((sound_iff read enter offer E).mp h).2 a b e
  · intro h
    refine ⟨Pair a b, ⟨pair_equiv a b,
      (preserve_iff read enter offer _ (pair_equiv a b).refl).mpr ?_⟩,
      .inr ⟨.inl rfl,.inr rfl⟩⟩
    intro x y p
    rcases p with rfl | ⟨p,q⟩
    · exact (self read enter offer _).1
    rcases p with rfl | rfl <;> rcases q with rfl | rfl
    · exact (self read enter offer _).1
    · exact h.1
    · exact h.2
    · exact (self read enter offer _).1

def Triangle : Prop :=
  ∀ a b c, Mutual read enter offer a b → Mutual read enter offer b c →
    Mutual read enter offer a c

def Greatest (E : M → M → Prop) : Prop :=
  Sound read enter offer E ∧ ∀ F, Sound read enter offer F → Sub F E

def PairwiseCompatible : Prop :=
  ∀ E F, Sound read enter offer E → Sound read enter offer F →
    ∃ G, Sound read enter offer G ∧ Sub E G ∧ Sub F G

theorem greatest_of_triangle (h : Triangle read enter offer) :
    Greatest read enter offer (Mutual read enter offer) :=
  ⟨(sound_iff read enter offer _).mpr
    ⟨⟨self read enter offer,fun p => ⟨p.2,p.1⟩,fun p q => h _ _ _ p q⟩,
      fun _ _ p => p⟩,
   fun F k => ((sound_iff read enter offer F).mp k).2⟩

theorem triangle_of_pairwise (h : PairwiseCompatible read enter offer) :
    Triangle read enter offer := by
  intro a b c ab bc
  obtain ⟨E,e,l⟩ := (realizable_iff read enter offer a b).mpr ab
  obtain ⟨F,f,r⟩ := (realizable_iff read enter offer b c).mpr bc
  obtain ⟨G,g,p,q⟩ := h E F e f
  exact (realizable_iff read enter offer a c).mp
    ⟨G,g,g.1.trans (p a b l) (q b c r)⟩

theorem greatest_iff_pairwise :
    (∃ E, Greatest read enter offer E) ↔ PairwiseCompatible read enter offer :=
  ⟨fun ⟨E,h⟩ F G f g => ⟨E,h.1,h.2 F f,h.2 G g⟩,
   fun k => ⟨_,greatest_of_triangle read enter offer
     (triangle_of_pairwise read enter offer k)⟩⟩

theorem greatest_iff_triangle :
    (∃ E, Greatest read enter offer E) ↔ Triangle read enter offer :=
  ⟨fun h => triangle_of_pairwise read enter offer
     ((greatest_iff_pairwise read enter offer).mp h),
   fun k => ⟨_,greatest_of_triangle read enter offer k⟩⟩

theorem triangle_of_isolation (h : Isolates read enter offer) :
    Triangle read enter offer := by
  intro a b c p q
  have k := local_iff read enter offer h
  exact ⟨(k a c).mpr (chain read ((k b c).mp q.1) ((k a b).mp p.1)),
         (k c a).mpr (chain read ((k b a).mp p.2) ((k c b).mp q.2))⟩

-- Strict weakening. Take the previous masking example, but open every
-- inlet to every state. All states remain reachable and productive;
-- no merge can introduce an output, yet left cannot be isolated.
namespace OpenInlet
open Masking Masking.Tag
def allIn (_ _ : Tag) : Prop := True

theorem strict :
    Triangle hit allIn emit ∧ ¬ Isolates hit allIn emit := by
  have k : ∀ a b, Safe hit allIn emit a b :=
    fun _ b _ _ => (below_iff hit).mp (mono hit (fun _ p => ⟨b,True.intro,p⟩))
  refine ⟨fun a _ c _ _ => ⟨k a c,k c a⟩,?_⟩
  intro h
  obtain ⟨_,_,p⟩ := h left
  obtain ⟨y,e,r⟩ := p.may () ⟨right,⟨right,True.intro,.inl rfl⟩,rfl⟩
  exact e.elim (fun q => Tag.noConfusion (q.symm.trans r))
    (fun q => Tag.noConfusion (q.symm.trans r))
end OpenInlet

#print axioms sound_iff
#print axioms self
#print axioms walk_equiv
#print axioms least
#print axioms compatible_iff
#print axioms pair_equiv
#print axioms realizable_iff
#print axioms greatest_of_triangle
#print axioms triangle_of_pairwise
#print axioms greatest_iff_pairwise
#print axioms greatest_iff_triangle
#print axioms triangle_of_isolation
#print axioms OpenInlet.strict
end AdmittedSplice.Grouping
