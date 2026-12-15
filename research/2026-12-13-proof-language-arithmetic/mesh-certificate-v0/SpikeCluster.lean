import SpikeTwoCells
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
local infix:50 " ≡ₚ " => CutHost.Same
local infixl:65 " ⊞ " => plusPoint
variable {F : Data} {A B X Y Z P S : Point}

theorem pure_sub (w : Ready (ordinary F A B)) (s : Ready (ordinary F X Y))
    (l : ¬less X A) (r : ¬less B Y) (pureW : ¬Mixed w) : ¬Mixed s := by
  intro h
  obtain ⟨a,b⟩ := (mixed_iff s).mp h
  apply pureW
  exact (mixed_iff w).mpr ⟨(CutHost.cotrans a _).resolve_right
    (mass_bound (pos_ready w) (pos_ready s) (pos_field _ _ _) l r),
    (CutHost.cotrans b _).resolve_right
    (mass_bound (neg_ready w) (neg_ready s) (neg_field _ _ _) l r)⟩

theorem collapse_pure (w : Ready (ordinary F X B)) (p : ¬Mixed w) (d : Division X B) :
    variation d w ≡ₚ absolute (integral w) := by
  have h : absolute (integral w) ≡ₚ integral (abs_ready w) :=
    (attained (.leaf (available.mp w.1).1) w).mpr p
  exact CutHost.tight (variation_lower d w) (fun e =>
    variation_upper d w ((replace_order h (identity _)).mp e))

theorem cluster_assoc (w : Ready (ordinary F A B)) (d : Division A Z)
    (z : less Z Y) (y : less Y B) :
    variation (.join (.join d (.leaf z)) (.leaf y)) w ≡ₚ
      variation (.join d (cutAt z y)) w :=
  plus_assoc (variation d (first_part w d (cutAt z y)))
    (absolute (integral (first_part (last_part w d (cutAt z y)) (.leaf z) (.leaf y))))
    (absolute (integral (last_part (last_part w d (cutAt z y)) (.leaf z) (.leaf y))))

theorem cluster_merge (w : Ready (ordinary F A B)) (d : Division A Z)
    (z : less Z Y) (y : less Y B) (p : ¬Mixed (last_part w d (cutAt z y))) :
    variation (.join (.join d (.leaf z)) (.leaf y)) w ≡ₚ
      variation (.join d (.leaf (CutHost.trans z y))) w :=
  via (cluster_assoc w d z y) (plus_congr (identity _) (collapse_pure _ p (cutAt z y)))

theorem cluster_slide (w : Ready (ordinary F A B)) (d : Division A Z)
    (a : less Z S) (x : less S Y) (y : less Y B)
    (s : Ready (ordinary F S B)) (p : ¬Mixed s) :
    ¬less (variation (.join (.join d (.leaf a)) (.leaf (CutHost.trans x y))) w)
      (variation (.join (.join d (.leaf (CutHost.trans a x))) (.leaf y)) w) := by
  intro e
  let t := last_part w d (cutAt (CutHost.trans a x) y)
  have h : ¬less (variation (cutAt a (CutHost.trans x y)) t)
      (variation (cutAt (CutHost.trans a x) y) t) :=
    fun q => peak_right_end t s a x y q p
  exact grow_sum (fun z => CutHost.asymm z z) h
    ((replace_order (cluster_assoc w d a (CutHost.trans x y))
      (cluster_assoc w d (CutHost.trans a x) y)).mp e)

#print axioms pure_sub
#print axioms collapse_pure
#print axioms cluster_assoc
#print axioms cluster_merge
#print axioms cluster_slide
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
