import SpikeLadderCrop
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same



theorem aligned_size (L : PeakLadder) (i k : Nat) : cutCount (L.alignedFrom i k) = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (i+1))

namespace Segment
variable {L : PeakLadder} (c : Segment L)
def K (k : Nat) := variation (c.keep k) c.full
def S (k : Nat) := variation (c.skip k) c.full
theorem keep_count (k : Nat) : cutCount (c.keep k) = k+1 :=
  congrArg Nat.succ (L.aligned_size 1 k)
theorem skip_count (k : Nat) : cutCount (c.skip k) = k+1 :=
  congrArg Nat.succ (L.aligned_size 2 k)

private theorem swap (X Y Z : Point) : ((X ⊞ Y) ⊞ Z) ≡ₚ ((X ⊞ Z) ⊞ Y) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity X) (commute Y Z)) (back (plus_assoc _ _ _)))

theorem keep_paid (k : Nat) : (c.K k ⊞ c.m) ≡ₚ ((c.m ⊞ c.m) ⊞ L.score 1 k) :=
  via (plus_assoc (L.score 1 k) c.m c.m) (commute _ _)

theorem skip_paid (k : Nat) (a : L.reading 1 ≡ₚ (c.m ⊞ c.z)) :
    (c.S k ⊞ c.m) ≡ₚ (L.bonus (k+2) ⊞ L.score 1 k) := by
  have h := L.price_step 1 k
  rw [Nat.add_comm 1 k] at h
  have g := via (plus_congr (c.skip_sharp a) (identity c.m)) (via (plus_assoc (L.reading 2) c.z c.m)
    (via (plus_congr (identity _) (via (commute _ _) (back a))) (back (L.shell_norm_sum 1))))
  exact via (plus_assoc (L.score 2 k) _ _) (via (plus_congr (identity _) g) h)

theorem deep (k : Nat) : less (L.reading (k+2)) (L.reading 1) :=
  (CutHost.cotrans (L.smaller 1) _).resolve_left (L.seam_norm_antitone (Nat.le_add_left 2 k))

theorem high (k : Nat) (a : c.m ≡ₚ (L.reading 1 ⊞ c.z)) :
    less (c.S k) (c.K k) ∧ less (L.reading (k+2)) c.m := by
  have x := L.price_step 1 k
  rw [Nat.add_comm 1 k] at x
  have y := (replace_order (back x) (identity _)).mp
    (raise_left (raise_left (deep (L:=L) k) (CutHost.asymm (deep (L:=L) k)))
      (show ¬less (L.score 1 k) (L.score 1 k) from fun e=>CutHost.asymm e e))
  have u := edge_norm (integral_sum c.full (L.prefixReady 2) c.second)
  have v : ¬less (L.reading 2 ⊞ c.z) (absolute (integral c.second)) :=
    fun g=>u ((replace_order (plus_congr (back (L.prefix_norm 2)) (identity _)) (identity _)).mp g)
  have p : ((L.score 2 k ⊞ (L.reading 2 ⊞ c.z)) ⊞ L.reading 1) ≡ₚ (L.score 1 (k+1) ⊞ c.z) :=
    via (plus_assoc _ _ _) (via (plus_congr (identity _)
      (via (swap _ _ _) (plus_congr (back (L.shell_norm_sum 1)) (identity _)))) (back (plus_assoc _ _ _)))
  have r : (c.K k ⊞ L.reading 1) ≡ₚ ((L.bonus 1 ⊞ L.score 1 k) ⊞ c.z) :=
    via (plus_assoc (L.score 1 k) c.m _) (via (plus_congr (identity _)
      (via (plus_congr a (identity _)) (swap _ _ _)))
      (via (back (plus_assoc _ _ _)) (plus_congr (commute _ _) (identity _))))
  have j := (replace_order (back p) (back r)).mp (raise_left y (fun g=>CutHost.asymm g g))
  have g : ¬less (L.score 2 k ⊞ (L.reading 2 ⊞ c.z)) (c.S k) :=
    grow_sum (fun f=>CutHost.asymm f f) v
  exact ⟨(CutHost.cotrans (cancel_strict_right j) _).resolve_left g,
    (replace_order (plus_zero _) (back a)).mp
      (raise_left (deep (L:=L) k) (fun e=>nonnegative _ (CutHost.right.mp e)))⟩

private theorem cmp {X Y U V W R : Point}
    (a : (X ⊞ R) ≡ₚ ((U ⊞ U) ⊞ W)) (b : (Y ⊞ R) ≡ₚ ((V ⊞ V) ⊞ W)) :
    less X Y ↔ less U V := by
  constructor
  · intro h
    have g := cancel_strict_right ((replace_order a b).mp (raise_left h (fun e=>CutHost.asymm e e)))
    exact (CutHost.cotrans g (U ⊞ V)).elim
      (fun e=>cancel_strict_right ((replace_order (commute _ _) (commute _ _)).mp e))
      cancel_strict_right
  intro h
  exact cancel_strict_right ((replace_order a b).mpr
    (raise_left (raise_left h (CutHost.asymm h)) (fun g=>CutHost.asymm g g)))

theorem keep_iff (k : Nat) : ¬less (c.K k) (c.S k) ↔ ¬less c.m (L.reading (k+2)) := by
  constructor
  · intro g h
    apply c.alternatives
    rintro (a|a)
    · exact CutHost.asymm (c.high k a).2 h
    exact g ((cmp (V:=L.reading (k+2)) (c.keep_paid k) (c.skip_paid k a)).mpr h)
  intro g h
  apply c.alternatives
  rintro (a|a)
  · exact CutHost.asymm (c.high k a).1 h
  exact g ((cmp (V:=L.reading (k+2)) (c.keep_paid k) (c.skip_paid k a)).mp h)

theorem skip_iff (k : Nat) : ¬less (c.S k) (c.K k) ↔ ¬less (L.reading (k+2)) c.m := by
  constructor
  · intro g h
    apply c.alternatives
    rintro (a|a)
    · exact g (c.high k a).1
    exact g ((cmp (U:=L.reading (k+2)) (c.skip_paid k a) (c.keep_paid k)).mpr h)
  intro g h
  apply c.alternatives
  rintro (a|a)
  · exact g (c.high k a).2
  exact g ((cmp (U:=L.reading (k+2)) (c.skip_paid k a) (c.keep_paid k)).mp h)

theorem tie (k : Nat) : (c.K k ≡ₚ c.S k) ↔ (c.m ≡ₚ L.reading (k+2)) := by
  constructor
  · intro a
    exact CutHost.tight ((c.keep_iff k).mp (fun h=>CutHost.asymm h ((replace_order a (back a)).mp h)))
      ((c.skip_iff k).mp (fun h=>CutHost.asymm h ((replace_order (back a) a).mp h)))
  intro a
  exact CutHost.tight ((c.keep_iff k).mpr (fun h=>CutHost.asymm h ((replace_order a (back a)).mp h)))
    ((c.skip_iff k).mpr (fun h=>CutHost.asymm h ((replace_order (back a) a).mp h)))

def Optimal (k : Nat) (P : Point) :=
  ∀ d : Division origin c.tip, cutCount d ≤ k+1 → ¬less P (variation d c.full)

theorem keep_optimal (k : Nat) : c.Optimal k (c.K k) ↔ ¬less c.m (L.reading (k+2)) :=
  ⟨fun h=>(c.keep_iff k).mp (h (c.skip k) (Nat.le_of_eq (c.skip_count k))),
   fun h=>c.envelopes k (fun g=>CutHost.asymm g g) ((c.keep_iff k).mpr h)⟩

theorem skip_optimal (k : Nat) : c.Optimal k (c.S k) ↔ ¬less (L.reading (k+2)) c.m :=
  ⟨fun h=>(c.skip_iff k).mp (h (c.keep k) (Nat.le_of_eq (c.keep_count k))),
   fun h=>c.envelopes k ((c.skip_iff k).mpr h) (fun g=>CutHost.asymm g g)⟩

#print axioms keep_count
#print axioms skip_count
#print axioms high
#print axioms skip_paid
#print axioms keep_optimal
#print axioms skip_optimal
#print axioms tie
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
