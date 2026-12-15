import SpikeStrictSlide
import SpikeAlignedMore
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
variable {T A M : Point}

theorem strict_boundary (n : Nat) (w : Ready (ordinary wave A T))
    (a : less A (site (n+1))) (x : less (site (n+1)) M) (y : less M T) (b : ¬less (site n) T)
    (win : less (absolute (integral w)) (variation (cutAt (CutHost.trans a x) y) w)) :
    ¬¬less (variation (cutAt (CutHost.trans a x) y) w)
      (variation (cutAt a (CutHost.trans x y)) w) := by
  let u := first_part w (.leaf (CutHost.trans a x)) (.leaf y)
  let v := last_part w (.leaf (CutHost.trans a x)) (.leaf y)
  let c := first_part w (.leaf a) (.leaf (CutHost.trans x y))
  let d := last_part w (.leaf a) (.leaf (CutHost.trans x y))
  let i := first_part d (.leaf x) (.leaf y)
  have h : ¬less (site n) M := fun z => b (CutHost.trans z y)
  have pi (test : Point → Prop) (p : test (integral i)) : Piece wave (site (n+1)) (site n) test :=
    ⟨_,_,fun z=>CutHost.asymm z z,h,i,p⟩
  have pv (test : Point → Prop) (p : test (integral v)) : Piece wave (site (n+1)) (site n) test :=
    ⟨_,_,CutHost.asymm x,b,v,p⟩
  apply slide_strict_core (integral_sum w u v) (integral_sum u c i) (integral_sum d i v)
    (shell_nonzero n x h i) _ _ win
  · exact fun p q => shell_pure n (changes_mixed (one_shell n)
      ⟨pi (less origin) p,pv (fun Z => less Z origin) q⟩)
  exact fun p q => shell_pure n (changes_mixed (one_shell n)
    ⟨pv (less origin) q,pi (fun Z => less Z origin) p⟩)

theorem late_loss (n : Nat) {k : Nat} (d : CutChain origin M k)
    (q : less M T) (b : ¬less (site n) T) (w : Ready (ordinary wave origin T))
    (bad : ¬less (variation (.join d.tree (.leaf q)) w)
      (variation (alignedFrom n (k+1)) (prefixReady n))) :
    ¬less (site (n+1)) M := by
  intro x
  cases d with
  | leaf a =>
    have z := (CutHost.cotrans (aligned_more n 0) (absolute (integral w))).resolve_left
      (arbitrary_chain 0 n (.leaf (CutHost.trans a q)) b w (Nat.le_refl _))
    have win := (CutHost.cotrans z (variation (cutAt a q) w)).resolve_right bad
    apply strict_boundary n w (dyadic_positive _) x q b win
    intro h
    have r := (CutHost.cotrans h _).resolve_left bad
    exact arbitrary_chain 1 n (.push (.leaf (dyadic_positive _)) (CutHost.trans x q))
      b w (Nat.le_refl _) r
  | @push _ Z j e u =>
    let r := last_part w e.tree (cutAt u q)
    let t := first_part w e.tree (cutAt u q)
    have old := arbitrary_chain (j+1) n (.push e (CutHost.trans u q)) b w (Nat.le_refl _)
    have g := (CutHost.cotrans (aligned_more n (j+1)) _).resolve_left old
    have a := (CutHost.cotrans g _).resolve_right bad
    have z := (replace_order (identity _) (cluster_assoc w e.tree u q)).mp a
    have win : ¬¬less (absolute (integral r)) (variation (cutAt u q) r) :=
      fun h => grow_sum (fun p=>CutHost.asymm p p) h z
    apply win
    intro strictWin
    have last : less Z (site (n+1)) → False := by
      intro l
      apply strict_boundary n r l x q b strictWin
      intro v
      have f := strict_pair_right (A:=variation e.tree t) (C:=variation e.tree t)
        (fun p => CutHost.asymm p p) v
      have improve := (replace_order (back (cluster_assoc w e.tree u q))
        (back (cluster_assoc w e.tree l (CutHost.trans x q)))).mp f
      exact arbitrary_chain (j+1+1) n (.push (.push e l) (CutHost.trans x q))
        b w (Nat.le_refl _) ((CutHost.cotrans improve _).resolve_left bad)
    have pureR := pure_sub (one_shell n) r last b (shell_pure n)
    have eq := collapse_pure r pureR (cutAt u q)
    have z₀ := (replace_order (identity _) eq).mp strictWin
    exact CutHost.asymm z₀ z₀
#print axioms strict_boundary
#print axioms late_loss
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
