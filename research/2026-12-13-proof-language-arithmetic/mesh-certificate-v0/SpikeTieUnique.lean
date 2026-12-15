import SpikeCropTie
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
open CutHost (Point rat less)
local infix:50 " ≡ₚ " => CutHost.Same

theorem tie_late {M : Point} {k : Nat} (d : CutChain origin M k) (q : less M tipPoint)
    (bad : ¬less (variation (.join d.tree (.leaf q)) prefixTie) (price (k+1))) :
    ¬less (site 1) M := by
  have b := bound
  let w := prefixTie
  intro x
  cases d with
  | leaf a =>
    have z := (CutHost.cotrans (better 0) (absolute (integral w))).resolve_left
      (tie_chain 0 (.leaf (CutHost.trans a q)) (Nat.le_refl _))
    have win := (CutHost.cotrans z (variation (cutAt a q) w)).resolve_right bad
    apply strict_boundary 0 w (dyadic_positive _) x q b win
    intro h
    have r := (CutHost.cotrans h _).resolve_left bad
    exact tie_chain 1 (.push (.leaf (dyadic_positive _)) (CutHost.trans x q))
      (Nat.le_refl _) r
  | @push _ Z j e u =>
    let r := last_part w e.tree (cutAt u q)
    let t := first_part w e.tree (cutAt u q)
    have old := tie_chain (j+1) (.push e (CutHost.trans u q)) (Nat.le_refl _)
    have g := (CutHost.cotrans (better (j+1)) _).resolve_left old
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
      exact tie_chain (j+1+1) (.push (.push e l) (CutHost.trans x q))
        (Nat.le_refl _) ((CutHost.cotrans improve _).resolve_left bad)
    have pureR := pure_sub (one_shell 0) r last b (shell_pure 0)
    have eq := collapse_pure r pureR (cutAt u q)
    have z₀ := (replace_order (identity _) eq).mp strictWin
    exact CutHost.asymm z₀ z₀

theorem tie_positions {k : Nat} (d : CutChain origin tipPoint k) :
    variation d.tree prefixTie ≡ₚ price k ↔ Positioned 0 d := by
  cases d with
  | leaf a => exact ⟨fun _=>True.intro,fun _=>identity _⟩
  | @push _ M k e q =>
    let u := first_part prefixTie e.tree (.leaf q)
    let v := last_part prefixTie e.tree (.leaf q)
    constructor
    · intro g
      have best : ¬less (variation (.join e.tree (.leaf q)) prefixTie) (price (k+1)) := by
        intro h
        have y := (replace_order g (identity _)).mp h
        exact CutHost.asymm y y
      have lo := tie_late e q best
      have t := edge_norm (integral_sum prefixTie u v)
      have l := arbitrary_chain k 1 e lo u (Nat.le_refl _)
      have y : ¬less (absolute (integral v)) (absolute (integral outerTie)) :=
        fun h => best (strict_pair_right l h)
      have hi : ¬less M (site 1) := by
        intro early
        apply strict_complete 1 e.tree.ordered early
        intro p
        have z := (replace_order (identity _) (back tie_edge)).mp
          (raise_left p (fun a=>CutHost.asymm a a))
        exact y ((CutHost.cotrans z _).resolve_left t)
      have a := CutHost.tight hi lo
      have b := window_same v outerTie a (identity _)
      have j : ¬less (absolute (integral outerTie)) (absolute (integral v)) := by
        intro f
        have s := (replace_order b (identity _)).mpr f
        exact CutHost.asymm s s
      exact ⟨a, positions_forced strict_complete 1 e lo u (fun r => best (raise_left r j))⟩
    intro p
    exact plus_congr (positions_suffice 1 e p.1 u p.2) (window_same v outerTie p.1 (identity _))

theorem tie_unique (d : Division origin tipPoint) :
    variation d prefixTie ≡ₚ price (cutCount d) ↔ Positioned 0 (flatten d) :=
  ⟨fun e=>(tie_positions (flatten d)).mp (via (flatten_sound d _) e),
    fun p=>via (back (flatten_sound d _)) ((tie_positions (flatten d)).mpr p)⟩

theorem canon_count (k : Nat) : cutCount (canon k) = k := by
  cases k with
  | zero => rfl
  | succ m => exact congrArg Nat.succ (aligned_cut_count 1 m)

#print axioms tie_late
#print axioms tie_positions
#print axioms tie_unique
#print axioms canon_count
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave
