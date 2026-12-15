import SpikeCropSwitch
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Low
variable (c : Low)
def keep (k : Nat) : Division origin c.tip := .join (alignedFrom 1 k) (.leaf c.inner)
def skip (k : Nat) : Division origin c.tip := .join (alignedFrom 2 k) (.leaf c.across)
theorem keep_count (k : Nat) : cutCount (c.keep k) = k+1 :=
  congrArg Nat.succ (aligned_cut_count 1 k)
theorem skip_count (k : Nat) : cutCount (c.skip k) = k+1 :=
  congrArg Nat.succ (aligned_cut_count 2 k)

theorem envelopes (k : Nat) {P : Point} (f : ¬less P (variation (c.keep k) c.full))
    (s : ¬less P (variation (c.skip k) c.full))
    (d : Division origin c.tip) (m : cutCount d ≤ k+1) :
    ¬less P (variation d c.full) := by
  have early {M : Point} {j : Nat} (e : CutChain origin M j) (q : less M c.tip)
      (r : j≤k) (l : ¬less (site 2) M) :
      ¬less P (variation (.join e.tree (.leaf q)) c.full) := by
    let u := first_part c.full e.tree (.leaf q)
    let v := last_part c.full e.tree (.leaf q)
    have a := edge_norm (integral_sum c.full u v)
    have b := grow_sum (primitive_prefix 2 e.tree.ordered l)
      (show ¬less c.z c.z from fun z=>CutHost.asymm z z)
    have g : ¬less (B ⊞ c.z) (absolute (integral v)) :=
      fun z=>(CutHost.cotrans z _).elim b a
    intro win
    have t := (CutHost.cotrans win _).resolve_left s
    exact grow_sum (arbitrary_chain k 2 e l u r) g
      ((replace_order (plus_congr (identity _) (c.second_edge
        (last_part c.full (alignedFrom 2 k) (.leaf c.across)))) (identity _)).mp t)
  have mid {M : Point} {j : Nat} (e : CutChain origin M j) (q : less M c.tip)
      (r : j≤k) (l : ¬less (site 1) M) :
      ¬less P (variation (.join e.tree (.leaf q)) c.full) := by
    induction e with
    | leaf a =>
      exact c.one_bound (fun t=>(CutHost.cotrans t _).elim f
        (grow_sum (variation_lower (alignedFrom 1 k) (prefixReady 1)) (fun z=>CutHost.asymm z z)))
        (fun t=>(CutHost.cotrans t _).elim s
        (grow_sum (variation_lower (alignedFrom 2 k) (prefixReady 2)) (fun z=>CutHost.asymm z z))) a q
    | @push M Z j e z ih =>
      intro win
      apply early (.push e z) q r _ win
      intro x
      let w := last_part c.full e.tree (cutAt z q)
      let u := first_part w (.leaf z) (.leaf q)
      let v := last_part w (.leaf z) (.leaf q)
      have old := ih (CutHost.trans z q) (Nat.le_trans (Nat.le_succ j) r)
        (fun g=>l (CutHost.trans g z))
      have t := (replace_order (identity _) (cluster_assoc c.full e.tree z q)).mp win
      have a := (CutHost.cotrans t _).resolve_left old
      have b : ¬¬less (absolute (integral w)) (score2 (integral u) (integral v)) :=
        fun h=>grow_sum (fun p=>CutHost.asymm p p) h a
      apply b
      intro h
      refine peak_opposite h (integral_sum w u v) ?_ ?_
      · intro p n
        have lz : ¬¬less Z (site 2) := fun g=>p ((full_shell_sign 1 u g l).2 rfl)
        apply lz
        intro y
        let i := slice (one_shell 1) (fun g=>CutHost.asymm g g) l x
        let a₀ := first_part w (.leaf y) (.leaf c.across)
        let a₁ := last_part w (.leaf y) (.leaf c.across)
        have g := early (.push e y) c.across r (fun g=>CutHost.asymm g g)
        have t' := (replace_order (cluster_assoc c.full e.tree y c.across) (identity _)).mp
          ((CutHost.cotrans t _).resolve_left g)
        have ng : ¬less (score2 (integral a₀) (integral a₁)) (score2 (integral u) (integral v)) :=
          fun d=>peak_step d p n (integral_sum u a₀ i) (integral_sum a₁ i v)
            (CutHost.asymm ((full_shell_sign 1 i (fun g=>CutHost.asymm g g) l).2 rfl))
        exact grow_sum (fun g=>CutHost.asymm g g) ng t'
      intro p _
      let sh := waveLadder.retained c.inner c.bound
      have g : ¬less (absolute (integral sh)) (absolute (integral v)) := by
        intro o
        have ge : ¬less M (site 1) := by
          intro y
          let i := first_part v (.leaf y) (.leaf c.inner)
          have neg := (full_shell_sign 1 i (CutHost.asymm x) (fun g=>CutHost.asymm g g)).2 rfl
          have g := (replace_order (back (integral_sum v i sh)) (zero_plus _)).mp
            (raise_left neg (fun e=>CutHost.asymm e e))
          exact abs_major (CutHost.asymm g) ((replace_order (identity _) (split_positive p).2.2).mp o)
        have t' := (replace_order (identity _) (window_same v sh (CutHost.tight ge l) (identity _))).mp o
        exact CutHost.asymm t' t'
      exact grow_sum (arbitrary_chain k 1 (.push e z) l (first_part c.full (.join e.tree (.leaf z)) (.leaf q)) r)
        g ((CutHost.cotrans win _).resolve_left f)
  have all {i : Nat} (e : CutChain origin c.tip i) (r : i≤k+1) :
      ¬less P (variation e.tree c.full) := by
    cases e with
    | leaf a => exact fun t=>(CutHost.cotrans t _).elim f (variation_lower (c.keep k) c.full)
    | push e q =>
      exact cap_outer c.full (dyadic_positive 1) c.inner (waveLadder.retained c.inner c.bound)
        (pure_sub (one_shell 0) _ (fun g=>CutHost.asymm g g) c.bound (shell_pure 0)) k mid e q
        (Nat.le_of_succ_le_succ r)
  exact fun z=>all (flatten d) m ((replace_order (identity _) (back (flatten_sound d c.full))).mp z)

#print axioms envelopes
#print axioms keep_count
#print axioms skip_count
end Low
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
