import SpikeVariation
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Scatter
variable {hi : 0<i} {hk : 0<k} {p q : Value}


namespace Transform
open OrientedCut (neg involution)
variable {m : Int} {R₀ : Data}


namespace Lattice
open CircleCover (reflect)
variable {f g : Point → Point}


-- A strict threshold for an absolute cell score resolves to one signed
-- test, without a decision of the represented ordinate's sign.
theorem score_witness (o : less X Y) (c : CutHost.Same C (absolute Z))
    (h : Lower (score X Y C) p) :
    Lower (score X Y Z) p ∨ Upper (score X Y Z) (neg p) := by
  have f := RealGrid.weight X Y C
  have g := RealGrid.weight X Y Z
  obtain ⟨q,pq,⟨i,hi,n,e⟩⟩ := CleanCut.roundedL f.1 f.2 h
  rcases RelationalTail.located g.1 g.2 pq with r|r
  · exact .inl r
  right
  refine (RelationalTail.located g.1 g.2 (Directed.reverse_order pq)).resolve_left ?_
  rintro ⟨j,hj,m,t⟩
  obtain ⟨k,hk,l,s⟩ := r
  let N := n+(m+l)
  obtain ⟨x,y,_,_,xy,a,b⟩ := outside (CutHost.asymm o) N
  obtain ⟨v,_,d,_,_,u,_⟩ := outside (A:=C) (B:=C) (fun z => CutHost.asymm z z) N
  have w : Late (score X Y C) N (area x y v) := ⟨N,Nat.le_refl _,x,y,v,a,b,u,rfl⟩
  have h₁ := RelationalTail.pos hi (e _ (lower_cutoff (Nat.le_add_right _ _) w))
  have d' : Z.L v ∨ Z.U (neg v) := (c v).1.mp d
  rcases d' with r|r
  · obtain ⟨j,f⟩ := RealGrid.left r
    obtain ⟨z,z₁⟩ := RealGrid.supply Z (N+j)
    have vz := weak (f z (lower_cutoff (Nat.le_add_left _ _) z₁))
    have m₁ : Late (score X Y Z) N (area x y z) :=
      ⟨N,Nat.le_refl _,x,y,z,a,b,lower_cutoff (Nat.le_add_right _ _) z₁,rfl⟩
    have zq := RelationalTail.pos hk (s _ (lower_cutoff
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) m₁))
    exact noLt (transV (weak h₁) (increase xy vz)) zq
  obtain ⟨j,f⟩ := RealGrid.right r
  obtain ⟨z,z₁⟩ := RealGrid.supply Z (N+j)
  have vz := weak (f z (lower_cutoff (Nat.le_add_left _ _) z₁))
  have m₁ : Late (score X Y Z) N (area x y z) :=
    ⟨N,Nat.le_refl _,x,y,z,a,b,lower_cutoff (Nat.le_add_right _ _) z₁,rfl⟩
  have zq := RelationalTail.pos hj (t _ (lower_cutoff
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) m₁))
  have b₁ := Directed.reverse_order h₁
  rw [Directed.Sign.weight (f:=neg) (.inr rfl)] at b₁
  exact noLt (transV (increase xy vz) (weak b₁)) zq

def Loss (F : Data) (n : Nat) (X Y A B : Point) :=
  ∀ x y, A.U x → B.L y →
    ∃ P, Selection F n X Y P ∧ ∀ d, P d → le (width x y) d

theorem Loss.cell (o : less X Y) (f : Fine (stage n) X Y)
    (w : Ready (ordinary F X Y)) :
    Loss F n X Y (absolute (integral w)) (integral (abs_ready w)) := by
  intro x y u v
  obtain ⟨T,C,t,⟨Z,z,c⟩,s⟩ := (ordinary_tags (abs_ready w).1).2 y v
  have h : Upper (ordinary F X Y) x ∧ Lower (ordinary F X Y) (neg x) := u
  rcases score_witness o c s with l|l
  · exact Debit.cell o f (ordinary_tags w.1).1
      (R:=score X Y Z) (fun _ m => ⟨T,Z,t,z,m⟩) x y h.1 l
  obtain ⟨P,h,j⟩ := Debit.cell o f (L:=score X Y Z) (fun _ m => ⟨T,Z,t,z,m⟩)
    (ordinary_tags w.1).2 _ _ l h.2
  have e : width (neg y) (neg x) = width x y := by
    unfold width
    rw [involution,symV]
  rw [e] at j
  exact ⟨P,h,j⟩

theorem plus_upper (A B : Point) (p : Value) :
    (plusPoint A B).U p ↔ ∃ x y, A.U x ∧ B.U y ∧ lt (add x y) p := by
  have e := (PureSeam.exact_cuts (ordinate (plus_spec A B))
    (RealGrid.ready A).2 (RealGrid.ready B).2 (RealGrid.ready _).2).2.2.2 p
  refine (RealGrid.tests _ _).2.symm.trans (e.2.trans ?_)
  constructor
  · rintro ⟨x,y,u,v,t⟩
    exact ⟨x,y,(RealGrid.tests _ _).2.mp u,(RealGrid.tests _ _).2.mp v,t⟩
  rintro ⟨x,y,u,v,t⟩
  exact ⟨x,y,(RealGrid.tests _ _).2.mpr u,(RealGrid.tests _ _).2.mpr v,t⟩

def Small (n : Nat) {A B : Point} : Division A B → Prop
  | @Division.leaf X Y _ => Fine (stage n) X Y
  | .join l r => Small n l ∧ Small n r

theorem loss (d : Division X Y) (f : Small n d) (w : Ready (ordinary F X Y)) :
    Loss F n X Y (variation d w) (integral (abs_ready w)) := by
  induction d with
  | leaf o => exact Loss.cell o f w
  | @join A M B l r u v =>
    let a := first_part w l r
    let b := last_part w l r
    intro x y h g
    obtain ⟨p,q,i,j,z⟩ := (plus_upper (variation l a) (variation r b) x).mp h
    obtain ⟨s,t,e,k,h₁⟩ :=
      (join_tests (abs_ready w) (abs_ready a) (abs_ready b) y).1.mp g
    obtain ⟨_,d,m⟩ := u f.1 a p s i e
    obtain ⟨_,c,k⟩ := v f.2 b q t j k
    refine ⟨_,.more d c (fun z => CutHost.asymm z z),?_⟩
    rintro _ ⟨_,_,s,u,rfl⟩
    have h := rank (weak z) (weak h₁)
    rw [joined] at h
    exact transV h (both (m _ s) (k _ u))

theorem loss_bound (w : Ready (ordinary F X Y)) (h : Cheap F X Y hk n)
    (d : Division X Y) (f : Small n d) (u : (variation d w).U x)
    (l : (integral (abs_ready w)).L y) : ¬Sep k x y := by
  obtain ⟨_,p,j⟩ := loss d f w x y u l
  obtain ⟨_,a,b⟩ := h.select (available.mp w.1).2 (fun z => CutHost.asymm z z)
    (fun z => CutHost.asymm z z) p
  exact (affordable hk).mp (TubePatch.larger (j _ a) b)

#print axioms score_witness
#print axioms Loss.cell
#print axioms plus_upper
#print axioms Small
#print axioms loss
#print axioms loss_bound
end Lattice
end Transform
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin

