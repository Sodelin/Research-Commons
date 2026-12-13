import BinaryFamily.Agreement
import BinaryFamily.LocalArithmetic

namespace FreeProofAction
namespace LocalOrbit

inductive Mixed where
  | named : Body → Mixed
  | stray : Mixed

def seed : Mixed := .named .x
def next : Mixed → Mixed
  | .named u => .named (.app u)
  | .stray => .stray

/-- Passing on written phrases names only the arithmetic region. -/
def Names (c : Body) (x : Mixed) : Prop := ∃ out, Pass c .x out ∧ x = .named out

theorem everyPhraseRealized (c : Body) : ∃ x, Names c x :=
  ⟨.named (splice c .x), splice c .x, passSplice c .x, rfl⟩

theorem passAtEmpty (c : Body) : Pass c .x c := by
  induction c with
  | x => exact .stop
  | app c h => exact .next h

theorem routeEveryNamed (c : Body) : LocalArithmetic.Covered Names (.named c) :=
  ⟨c, c, passAtEmpty c, rfl⟩

theorem strayNotNamed : ¬ LocalArithmetic.Covered Names .stray := by
  rintro ⟨_, _, _, eq⟩
  cases eq

theorem addExistsOnTheNamed (a b : Body) :
    ∃ x, LocalArithmetic.Covered Names x ∧
      LocalArithmetic.Lift Names Pass (.named a) (.named b) x :=
  LocalArithmetic.totalForCovered Names Pass everyPhraseRealized
    (fun u v => ⟨splice u v, passSplice u v⟩)
    (routeEveryNamed a) (routeEveryNamed b)

/-- Names cannot overlap just because two uses of passing share a seed. -/
theorem passAtEmptyExact {c o : Body} (h : Pass c .x o) : c = o :=
  (match_eq_iff c o).mp (passRespects (matchSelf c) (matchSelf .x) (passAtEmpty c) h)

theorem addAtUnchangedCarrier (a b : Body) (out : Mixed) :
    LocalArithmetic.Lift Names Pass (.named a) (.named b) out ↔
      out = .named (splice a b) := by
  constructor
  · rintro ⟨leftName, rightName, resultName, ⟨u,hx,hu⟩, ⟨v,hy,hv⟩, hp, ⟨w,hz,hw⟩⟩
    cases passAtEmptyExact hx
    cases passAtEmptyExact hy
    cases passAtEmptyExact hz
    cases hu
    cases hv
    have hr := passRespects (matchSelf a) (matchSelf b) hp (passSplice a b)
    rw [(match_eq_iff _ _).mp hr] at hw
    exact hw
  · intro h
    cases h
    exact ⟨a,b,splice a b,⟨a,passAtEmpty a,rfl⟩,⟨b,passAtEmpty b,rfl⟩,
      passSplice a b,splice a b,passAtEmpty (splice a b),rfl⟩

/-- The ambient carrier still has a nontrivial successor-closed region. -/
theorem noAmbientInduction :
    ¬ (∀ p : Mixed → Prop, p seed → (∀ a, p a → p (next a)) → ∀ a, p a) := by
  intro ind
  let p : Mixed → Prop := fun a => match a with | .named _ => True | .stray => False
  exact ind p True.intro (by intro a h; cases a <;> exact h) .stray

#print axioms routeEveryNamed
#print axioms addExistsOnTheNamed
#print axioms addAtUnchangedCarrier
#print axioms strayNotNamed
#print axioms noAmbientInduction
end LocalOrbit
end FreeProofAction
