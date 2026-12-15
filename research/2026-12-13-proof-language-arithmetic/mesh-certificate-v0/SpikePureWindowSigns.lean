import SpikeShellSegments
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open MovingWindow (atom)
variable {F : Data} {A B X Y : Point}

theorem strict_sign_lifts (w : Ready (ordinary F A B)) (s : Ready (ordinary F X Y))
    (l : ¬less X A) (r : ¬less B Y) (pureW : ¬Mixed w) :
    (less origin (integral s) → less origin (integral w)) ∧
    (less (integral s) origin → less (integral w) origin) := by
  have side (u : less origin (integral s) ∨ less (integral s) origin) :
      less origin (integral w) ∨ less (integral w) origin := by
    have z : less origin (absolute (integral s)) := CutHost.left.mpr
      (u.imp CutHost.left.mp CutHost.right.mp)
    have d := (CutHost.cotrans z (integral (abs_ready s))).resolve_right (triangle s)
    have m := mass_bound (abs_ready w) (abs_ready s) (by
      rintro T V _ ⟨K,_,e⟩ q
      exact nonnegative K ((e _).2.mp q)) l r
    have g := (CutHost.cotrans d _).resolve_right m
    have f := (attained (.leaf (available.mp w.1).1) w).mpr pureW
    have e := CutHost.left.mp ((replace_order (identity _) (back f)).mp g)
    exact e.imp CutHost.left.mpr CutHost.right.mpr
  constructor
  · intro p
    exact (side (.inl p)).resolve_right (fun q=>pureW (changes_mixed w
      ⟨⟨X,Y,l,r,s,p⟩,⟨A,B,(fun z=>CutHost.asymm z z),(fun z=>CutHost.asymm z z),w,q⟩⟩))
  · intro p
    exact (side (.inr p)).resolve_left (fun q=>pureW (changes_mixed w
      ⟨⟨A,B,(fun z=>CutHost.asymm z z),(fun z=>CutHost.asymm z z),w,q⟩,⟨X,Y,l,r,s,p⟩⟩))

theorem full_shell_sign (n : Nat) (w : Ready (ordinary wave A B))
    (l : ¬less A (site (n+1))) (r : ¬less (site n) B) :
    (even n = true → less origin (integral w)) ∧
    (even n = false → less (integral w) origin) := by
  have o := (available.mp w.1).1
  obtain ⟨p,i,k⟩ := CutHost.dense o
  obtain ⟨q,j,m⟩ := CutHost.dense k
  have a : ¬less (rat p) (site (n+1)) :=
    fun e=>l (CutHost.trans i e)
  have b : ¬less (site n) (rat q) :=
    fun e=>r (CutHost.trans e m)
  let d := shellSegment n a b (CutHost.embed.mp j)
  have c := strict_sign_lifts w d (CutHost.asymm i) (CutHost.asymm m)
      (pure_sub (one_shell n) w l r (shell_pure n))
  exact ⟨fun e=>c.1 (shell_segment_positive n a b (CutHost.embed.mp j) e),
    fun e=>c.2 (shell_segment_negative n a b (CutHost.embed.mp j) e)⟩

#print axioms strict_sign_lifts
#print axioms full_shell_sign
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
