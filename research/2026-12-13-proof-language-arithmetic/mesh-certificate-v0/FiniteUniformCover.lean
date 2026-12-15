import FiniteTiltFTC
import JumpBand
set_option autoImplicit false
namespace FiniteUniformCover
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open GaugeConnectivity (Ball)

def Partial (a b : Value) (n : Nat) (l r : Value) : Prop :=
  ∃ N : Nat, ∃ points : Nat → Value, ∀ x, le l x → le x r →
    ∃ i, i<N ∧ le a (points i) ∧ le (points i) b ∧ Ball n n (points i) x

private theorem le_chain {x y z : Value} (u : le x y) (v : le y z) : le x z := by
  have p := scale z.pos u
  have q := scale x.pos v
  apply unscale y.pos
  simp only [slide,timesComm,switch] at p q ⊢
  exact tri p q

private theorem cancel_index (N i : Nat) : (N+i)-N=i := by
  induction N with
  | zero => exact Nat.zero_add i
  | succ N h => rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]; exact h

private theorem merge {a b l m r : Value} {n : Nat}
    (f : Partial a b n l m) (g : Partial a b n m r) : Partial a b n l r := by
  obtain ⟨N,F,h⟩ := f
  obtain ⟨M,G,k⟩ := g
  refine ⟨N+M,fun i => if i<N then F i else G (i-N),?_⟩
  intro x lx xr
  by_cases e : m.v*x.d < x.v*m.d
  · obtain ⟨i,ip,j,t,c⟩ := k x (weak e) xr
    refine ⟨N+i,Nat.add_lt_add_left ip N,?_⟩
    dsimp only
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),cancel_index]
    exact ⟨j,t,c⟩
  · obtain ⟨i,ip,j,t,c⟩ := h x lx (order e)
    refine ⟨i,Nat.lt_of_lt_of_le ip (Nat.le_add_right _ _),?_⟩
    dsimp only
    rw [if_pos ip]
    exact ⟨j,t,c⟩

theorem uniform_cover {a b : Value} (ab : le a b) (n : Nat) :
    GaugeBalls.Finite a b (fun _ _ => True) n := by
  have p : Partial a b n a b :=
    JumpBand.mesh ab (Int.ofNat n+1) (Partial a b n)
      (fun l r al lr rb small => by
        refine ⟨1,fun _ => l,?_⟩
        intro x lx xr
        have self : ¬RelationalTail.Sep (Int.ofNat n+1) l l :=
          fun h => noLt (refl _) (RelationalTail.pos (positive n) h)
        have rev : ¬RelationalTail.Sep (Int.ofNat n+1) r l :=
          fun h => noLt lr (RelationalTail.pos (positive n) h)
        have hl : Ball n n l l := ⟨⟨self,self⟩,⟨self,self⟩⟩
        have hr : Ball n n l r := ⟨⟨rev,rev⟩,⟨small,small⟩⟩
        exact ⟨0,Nat.lt_succ_self _,al,le_chain lr rb,GaugeCompact.convex hl hr lx xr⟩)
      (fun _ _ _ => merge)
  obtain ⟨N,points,h⟩ := p
  refine ⟨N,points,fun _ => n,?_⟩
  intro x ax xb
  obtain ⟨i,h,al,rb,c⟩ := h x ax xb
  exact ⟨i,h,al,rb,True.intro,c⟩

#print axioms uniform_cover
end FiniteUniformCover
