import SpikeFifth
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)

theorem fifth_squeeze (P : Point)
    (g : ∀ n, (¬less P (rat (stockValue (signedStock (n+1)+ -1) n))) ∧
              (¬less (rat (stockValue (signedStock (n+1)+1) n)) P)) :
    CutHost.Same P (rat fifth) := by
  refine CutHost.tight ?_ ?_
  · rintro ⟨p,u,l⟩
    obtain ⟨n,b⟩ := fifth_room p
    have h := CutHost.embed.mpr (fifth_lower p n l b)
    exact (g n).1 (CutHost.trans (CutHost.right.mpr u) h)
  · rintro ⟨p,u,l⟩
    obtain ⟨n,b⟩ := fifth_room p
    have h := CutHost.embed.mpr (fifth_upper p n u b)
    exact (g n).2 (CutHost.trans h (CutHost.left.mpr l))

theorem signed_squeeze (l : ∀ n : Nat, Ready (ordinary wave origin (site (n+1))))
    (b : ∀ n, (¬less (integral (l n)) (rat (stockValue (-1) n))) ∧
              (¬less (rat (stockValue 1 n)) (integral (l n)))) :
    CutHost.Same (integral whole) (rat fifth) := by
  apply fifth_squeeze
  intro n
  let r : Ready (ordinary wave (site (n+1)) (site 0)) := by
    simpa only [Nat.zero_add] using blockReady 0 n
  have h : CutHost.Same (integral r) (rat (stockValue (signedStock (n+1)) n)) := by
    simpa only [Nat.zero_add] using signed_prefix_stock n
  have j := via (integral_sum whole (l n) r) (plus_congr (identity _) h)
  refine ⟨fun p => ?_,fun p => ?_⟩
  · exact grow_sum (b n).1 (fun e=>CutHost.asymm e e)
      ((replace_order j (back (fifth_join _ _ _))).mp p)
  · exact grow_sum (b n).2 (fun e=>CutHost.asymm e e)
      ((replace_order (back (fifth_join _ _ _)) j).mp p)

#print axioms fifth_squeeze
#print axioms signed_squeeze
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
