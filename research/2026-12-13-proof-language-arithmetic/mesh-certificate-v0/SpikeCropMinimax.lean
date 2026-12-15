import SpikeCropSensitivity
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same


namespace Low
open SignedOrderCore PairArithmetic

private theorem swap (X Y Z : Point) : ((X ⊞ Y) ⊞ Z) ≡ₚ ((X ⊞ Z) ⊞ Y) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity X) (commute Y Z)) (back (plus_assoc _ _ _)))

private theorem gap_guard {E A B : Point} :
    ¬less E (reflect A ⊞ B) ↔ ¬less (A ⊞ E) B := by
  have j : ((reflect A ⊞ B) ⊞ A) ≡ₚ B :=
    via (swap (reflect A) B A) (via (plus_congr (rev_add (back (plus_zero A))) (identity _))
      (zero_plus _))
  constructor
  · intro h y
    exact h (cancel_strict_right ((replace_order (commute _ _) (back j)).mp y))
  intro h y
  exact h ((replace_order (commute _ _) j).mp (raise_left y (fun g=>CutHost.asymm g g)))

def keepGap (c : Low) (k : Nat) := reflect c.tip ⊞ threshold k
def skipGap (c : Low) (k : Nat) := reflect (threshold k) ⊞ c.tip

def Safe (c : Low) (k : Nat) (P : Point) :=
  ∀ d : Division origin c.tip, cutCount d ≤ k+1 → ¬less P (variation d c.full)

private theorem translate {A B C : Point} : less (A ⊞ C) (B ⊞ C) ↔ less A B :=
  ⟨cancel_strict_right,fun h=>raise_left h (fun g=>CutHost.asymm g g)⟩

private theorem margin_keep (c : Low) (k : Nat) (E : Point) :
    ¬less (variation (c.keep k) c.full ⊞ E) (variation (c.skip k) c.full) ↔
      ¬less (c.tip ⊞ E) (threshold k) := by
  have p := via (swap (variation (c.keep k) c.full) E (threshold k))
    (via (plus_congr (c.gap_balance k) (identity E)) (plus_assoc _ _ _))
  constructor
  · intro g h
    apply g
    exact translate.mp ((replace_order (via p (commute _ _)) (commute _ _)).mpr (translate.mpr h))
  intro g h
  exact g (translate.mp ((replace_order (via p (commute _ _)) (commute _ _)).mp (translate.mpr h)))

private theorem margin_skip (c : Low) (k : Nat) (E : Point) :
    ¬less (variation (c.skip k) c.full ⊞ E) (variation (c.keep k) c.full) ↔
      ¬less (threshold k ⊞ E) c.tip := by
  have p := via (swap (variation (c.skip k) c.full) E c.tip)
    (via (plus_congr (back (c.gap_balance k)) (identity E)) (plus_assoc _ _ _))
  constructor
  · intro g h
    apply g
    exact translate.mp ((replace_order (via p (commute _ _)) (commute _ _)).mpr (translate.mpr h))
  intro g h
  exact g (translate.mp ((replace_order (via p (commute _ _)) (commute _ _)).mp (translate.mpr h)))

theorem exact_keep (c : Low) (k : Nat) (E : Point) (e : ¬less E origin) :
    c.Safe k (variation (c.keep k) c.full ⊞ E) ↔ ¬less E (c.keepGap k) :=
  ⟨fun h=>gap_guard.mpr ((margin_keep c k E).mp (h _ (Nat.le_of_eq (c.skip_count k)))),
   fun h=>c.envelopes k (fun z=>grow_sum (fun a=>CutHost.asymm a a) e
      ((replace_order (identity _) (back (plus_zero _))).mp z))
      ((margin_keep c k E).mpr (gap_guard.mp h))⟩

theorem exact_skip (c : Low) (k : Nat) (E : Point) (e : ¬less E origin) :
    c.Safe k (variation (c.skip k) c.full ⊞ E) ↔ ¬less E (c.skipGap k) :=
  ⟨fun h=>gap_guard.mpr ((margin_skip c k E).mp (h _ (Nat.le_of_eq (c.keep_count k)))),
   fun h=>c.envelopes k ((margin_skip c k E).mpr (gap_guard.mp h))
      (fun z=>grow_sum (fun a=>CutHost.asymm a a) e
      ((replace_order (identity _) (back (plus_zero _))).mp z))⟩

structure Box where
  lo : Low
  hi : Low
  order : ¬less hi.tip lo.tip

def InBox (B : Box) (c : Low) :=
  ¬less c.tip B.lo.tip ∧ ¬less B.hi.tip c.tip

def keepRisk (B : Box) (k : Nat) := sup origin (B.lo.keepGap k)
def skipRisk (B : Box) (k : Nat) := sup origin (B.hi.skipGap k)
def risk (B : Box) (k : Nat) (keep : Bool) :=
  if keep then keepRisk B k else skipRisk B k

def price (c : Low) (k : Nat) : Bool → Point
  | true => variation (c.keep k) c.full
  | false => variation (c.skip k) c.full

private theorem max_guard {E X Y : Point} :
    ¬less E (sup X Y) ↔ ¬less E X ∧ ¬less E Y :=
  ⟨fun h=>⟨fun ⟨p,u,l⟩=>h ⟨p,u,Or.inl l⟩,fun ⟨p,u,l⟩=>h ⟨p,u,Or.inr l⟩⟩,
  fun h ⟨p,u,l⟩=>l.elim (fun a=>h.1 ⟨p,u,a⟩) (fun a=>h.2 ⟨p,u,a⟩)⟩

theorem box_exact (B : Box) (k : Nat) (b : Bool) (E : Point) (e : ¬less E origin) :
    (∀ c, InBox B c → c.Safe k (c.price k b ⊞ E)) ↔ ¬less E (risk B k b) := by
  cases b with
  | true =>
    exact ⟨fun h=>max_guard.mpr ⟨e,(B.lo.exact_keep k E e).mp
      (h B.lo ⟨fun g=>CutHost.asymm g g,B.order⟩)⟩,
      fun h c a=>(c.exact_keep k E e).mpr (fun z=>
        (CutHost.cotrans z _).elim (max_guard.mp h).2
          (grow_sum (reflect_order a.1) (fun g=>CutHost.asymm g g)))⟩
  | false =>
    exact ⟨fun h=>max_guard.mpr ⟨e,(B.hi.exact_skip k E e).mp
      (h B.hi ⟨B.order,fun g=>CutHost.asymm g g⟩)⟩,
      fun h c a=>(c.exact_skip k E e).mpr (fun z=>
        (CutHost.cotrans z _).elim (max_guard.mp h).2
          (grow_sum (fun g=>CutHost.asymm g g) a.2))⟩

theorem risk_nonnegative (B : Box) (k : Nat) (b : Bool) : ¬less (risk B k b) origin := by
  cases b
  · exact Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.above _ _
  · exact Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.above _ _

theorem risk_attains (B : Box) (k : Nat) (b : Bool) :
    ∀ c, InBox B c → c.Safe k (c.price k b ⊞ risk B k b) :=
  (box_exact B k b _ (risk_nonnegative B k b)).mpr (fun e=>CutHost.asymm e e)

theorem risk_minimal (B : Box) (k : Nat) (b : Bool) (E : Point) (e : ¬less E origin)
    (h : ∀ c, InBox B c → c.Safe k (c.price k b ⊞ E)) :
    ¬less E (risk B k b) := (box_exact B k b E e).mp h

#print axioms exact_keep
#print axioms exact_skip
#print axioms box_exact
#print axioms risk_attains
#print axioms risk_minimal
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
