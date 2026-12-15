import SpikeCropThreshold
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

def crossover : Value := ⟨3,5,by decide⟩
structure Crop where
  tipPoint : Point
  lower : ¬less tipPoint (rat crossover)
  bound : ¬less (site 0) tipPoint

namespace Crop
variable (c : Crop)

theorem inside : less (site 1) c.tipPoint :=
  (CutHost.cotrans (show less (site 1) (rat crossover) from
    CutHost.embed.mpr (show 1*5 < (3:Int)*2 by decide)) _).resolve_right c.lower

def wholeCrop := waveLadder.shorter c.inside c.bound
def lastShell := waveLadder.retained c.inside c.bound

theorem at_cross : recoverTip (rat (geometricNorm 1)) ≡ₚ rat crossover :=
  via (plus_congr (ratPlus (geometricNorm 1) (geometricNorm 1)) (identity (site 1)))
    (via (ratPlus _ (val 1)) (stock_rat rfl))

theorem inward_norm : reflect (integral (prefixReady 1)) ≡ₚ rat (geometricNorm 1) := by
  have p : less (integral (prefixReady 1)) origin :=
    (replace_order (back (signed_remainder 0)) (identity origin)).mp
      (CutHost.embed.mpr (show (-1)*1 < (0:Int)*20 by decide))
  exact via (back (split_negative (CutHost.asymm p)).2.2) (prefix_norm 1)

theorem retained_identity : absolute (integral c.lastShell) ≡ₚ
    (rat (geometricNorm 1) ⊞ integral c.wholeCrop) :=
  via (mass_raw c.inside c.bound)
    (via (back (rev_add (integral_sum c.wholeCrop (prefixReady 1) c.lastShell)))
      (plus_congr inward_norm (identity _)))

theorem terminal_nonnegative : ¬less (integral c.wholeCrop) origin := by
  intro e
  have m := (replace_order (back c.retained_identity) (plus_zero _)).mp
    (strict_right (rat (geometricNorm 1)) e)
  exact c.lower ((replace_order (tip_all c.inside c.bound) at_cross).mp (tip_order.mpr m))

theorem sharp_edge : absolute (integral c.lastShell) ≡ₚ
    (rat (geometricNorm 1) ⊞ absolute (integral c.wholeCrop)) :=
  via c.retained_identity (plus_congr (identity _) (back (split_positive c.terminal_nonnegative).2.2))

def canon : Nat → Division origin c.tipPoint
  | 0 => .leaf (CutHost.trans (dyadic_positive 1) c.inside)
  | k+1 => .join (alignedFrom 1 k) (.leaf c.inside)

def price (k : Nat) := variation (c.canon k) c.wholeCrop

theorem better (k : Nat) : less (c.price k) (c.price (k+1)) := by
  cases k with
  | zero =>
    have p := (replace_order (identity _) (back (prefix_norm 1))).mp
      (waveLadder.positive_reading 1)
    have t := (replace_order (zero_plus _) (back c.sharp_edge)).mp
      (raise_left (waveLadder.positive_reading 1) (fun e=>CutHost.asymm e e))
    exact (replace_order (zero_plus _) (identity _)).mp (raise_left p (CutHost.asymm t))
  | succ k => exact raise_left (aligned_more 1 k) (fun e=>CutHost.asymm e e)

theorem crop_chain (k : Nat) {j : Nat} (d : CutChain origin c.tipPoint j) (m : j ≤ k) :
    ¬less (c.price k) (variation d.tree c.wholeCrop) := by
  cases d with
  | leaf a => exact variation_lower (c.canon k) c.wholeCrop
  | @push _ M j e y =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ m)
    | succ k =>
      have p := pure_sub (one_shell 0) c.lastShell (fun e=>CutHost.asymm e e) c.bound (shell_pure 0)
      refine cap_outer c.wholeCrop (dyadic_positive 1) c.inside c.lastShell p k ?_ e y
        (Nat.le_of_succ_le_succ m)
      intro Y i u x g l
      let a := first_part c.wholeCrop u.tree (.leaf x)
      let v := last_part c.wholeCrop u.tree (.leaf x)
      have t := edge_norm (integral_sum c.wholeCrop a v)
      have s := grow_sum (primitive_prefix 1 u.tree.ordered l)
        (show ¬less (absolute (integral c.wholeCrop)) (absolute (integral c.wholeCrop)) from
          fun e=>CutHost.asymm e e)
      have w : ¬less (absolute (integral c.lastShell)) (absolute (integral v)) :=
        fun z => (CutHost.cotrans ((replace_order c.sharp_edge (identity _)).mp z) _).elim s t
      exact grow_sum (arbitrary_chain k 1 u l a g) w

theorem crop_optimum (k : Nat) (d : Division origin c.tipPoint) (m : cutCount d ≤ k) :
    ¬less (c.price k) (variation d c.wholeCrop) :=
  fun z => c.crop_chain k (flatten d) m
    ((replace_order (identity _) (back (flatten_sound d c.wholeCrop))).mp z)

theorem crop_late {M : Point} {k : Nat} (d : CutChain origin M k) (q : less M c.tipPoint)
    (bad : ¬less (variation (.join d.tree (.leaf q)) c.wholeCrop) (c.price (k+1))) :
    ¬less (site 1) M := by
  have b := c.bound
  let w := c.wholeCrop
  intro x
  cases d with
  | leaf a =>
    have z := (CutHost.cotrans (c.better 0) (absolute (integral w))).resolve_left
      (c.crop_chain 0 (.leaf (CutHost.trans a q)) (Nat.le_refl _))
    have win := (CutHost.cotrans z (variation (cutAt a q) w)).resolve_right bad
    apply strict_boundary 0 w (dyadic_positive _) x q b win
    intro h
    have r := (CutHost.cotrans h _).resolve_left bad
    exact c.crop_chain 1 (.push (.leaf (dyadic_positive _)) (CutHost.trans x q))
      (Nat.le_refl _) r
  | @push _ Z j e u =>
    let r := last_part w e.tree (cutAt u q)
    let t := first_part w e.tree (cutAt u q)
    have old := c.crop_chain (j+1) (.push e (CutHost.trans u q)) (Nat.le_refl _)
    have g := (CutHost.cotrans (c.better (j+1)) _).resolve_left old
    have a := (CutHost.cotrans g _).resolve_right bad
    have z := (replace_order (identity _) (cluster_assoc w e.tree u q)).mp a
    have win : ¬¬less (absolute (integral r)) (variation (cutAt u q) r) :=
      fun h => grow_sum (fun p=>CutHost.asymm p p) h z
    apply win
    intro strictWin
    have last : less Z (site 1) → False := by
      intro l
      apply strict_boundary 0 r l x q b strictWin
      intro v
      have f := strict_pair_right (A:=variation e.tree t) (C:=variation e.tree t)
        (fun p => CutHost.asymm p p) v
      have improve := (replace_order (back (cluster_assoc w e.tree u q))
        (back (cluster_assoc w e.tree l (CutHost.trans x q)))).mp f
      exact c.crop_chain (j+1+1) (.push (.push e l) (CutHost.trans x q))
        (Nat.le_refl _) ((CutHost.cotrans improve _).resolve_left bad)
    have pureR := pure_sub (one_shell 0) r last b (shell_pure 0)
    have eq := collapse_pure r pureR (cutAt u q)
    have z₀ := (replace_order (identity _) eq).mp strictWin
    exact CutHost.asymm z₀ z₀

theorem crop_positions {k : Nat} (d : CutChain origin c.tipPoint k) :
    variation d.tree c.wholeCrop ≡ₚ c.price k ↔ Positioned 0 d := by
  cases d with
  | leaf a => exact ⟨fun _=>True.intro,fun _=>identity _⟩
  | @push _ M k e q =>
    let u := first_part c.wholeCrop e.tree (.leaf q)
    let v := last_part c.wholeCrop e.tree (.leaf q)
    constructor
    · intro g
      have best : ¬less (variation (.join e.tree (.leaf q)) c.wholeCrop) (c.price (k+1)) := by
        intro h
        have y := (replace_order g (identity _)).mp h
        exact CutHost.asymm y y
      have lo := c.crop_late e q best
      have t := edge_norm (integral_sum c.wholeCrop u v)
      have l := arbitrary_chain k 1 e lo u (Nat.le_refl _)
      have y : ¬less (absolute (integral v)) (absolute (integral c.lastShell)) :=
        fun h => best (strict_pair_right l h)
      have hi : ¬less M (site 1) := by
        intro early
        apply strict_complete 1 e.tree.ordered early
        intro p
        have z := (replace_order (identity _) (back c.sharp_edge)).mp
          (raise_left p (fun a=>CutHost.asymm a a))
        exact y ((CutHost.cotrans z _).resolve_left t)
      have a := CutHost.tight hi lo
      have b := window_same v c.lastShell a (identity _)
      have j : ¬less (absolute (integral c.lastShell)) (absolute (integral v)) := by
        intro f
        have s := (replace_order b (identity _)).mpr f
        exact CutHost.asymm s s
      exact ⟨a, positions_forced strict_complete 1 e lo u (fun r => best (raise_left r j))⟩
    intro p
    exact plus_congr (positions_suffice 1 e p.1 u p.2) (window_same v c.lastShell p.1 (identity _))

theorem crop_unique (d : Division origin c.tipPoint) :
    variation d c.wholeCrop ≡ₚ c.price (cutCount d) ↔ Positioned 0 (flatten d) :=
  ⟨fun e=>(c.crop_positions (flatten d)).mp (via (flatten_sound d _) e),
    fun p=>via (back (flatten_sound d _)) ((c.crop_positions (flatten d)).mpr p)⟩

theorem canon_count (k : Nat) : cutCount (c.canon k) = k := by
  cases k with
  | zero => rfl
  | succ m => exact congrArg Nat.succ (aligned_cut_count 1 m)


#print axioms terminal_nonnegative
#print axioms sharp_edge
#print axioms better
#print axioms crop_optimum
#print axioms crop_unique
#print axioms canon_count
end Crop
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
