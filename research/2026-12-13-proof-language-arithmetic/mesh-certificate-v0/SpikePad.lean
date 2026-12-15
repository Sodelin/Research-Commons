import SpikeTariff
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

-- Weak comparison, used throughout without deciding endpoint coincidence.
theorem passL (w : ¬less Y X) (h : X.L x) : Y.L x :=
  CutHost.left.mp ((CutHost.cotrans (CutHost.left.mpr h) Y).resolve_right w)

theorem passU (w : ¬less Y X) (h : Y.U x) : X.U x :=
  CutHost.right.mp ((CutHost.cotrans (CutHost.right.mpr h) X).resolve_left w)

theorem Tariff.ordered (h : Tariff F k X Y P) : less X Y := by
  induction h with
  | leaf o => exact o
  | join _ _ l r => exact CutHost.trans l r

theorem Tariff.nonneg (h : Tariff F k X Y P) : ∀ d, P d → le (atom 0) d := by
  induction h with
  | @leaf X Y T A V B o _ _ _ _ _ e =>
    rintro _ ⟨x,y,a,b,l,r,s,t,rfl⟩
    have f := (gap _ _).mp (CutAudit.separated Y.core (passL (CutHost.asymm o) l) r)
    have g := (gap _ _).mp (CutAudit.separated B.core (passL e s) t)
    unfold le
    change 0*_ ≤ (AdjacentSplice.delta y x*(width a b).v)*1
    rw [zeroTimes,timesComm _ 1,Int.one_mul,numerator]
    exact weak (mulPos f g)
  | join _ _ l r =>
    rintro _ ⟨u,v,a,b,rfl⟩
    exact transV (r _ b) (by rw [symV]; exact rightward v (l _ a))

-- To restrict an existing test we need only a tariff shape on a strictly
-- positive exterior interval, at the scale being used. No estimates there.
def PadAt (F : Data) (k : Int) (X Y : Point) :=
  less X Y → ∃ P, Tariff F k X Y P

theorem diagonal (h : Mesh F k X Y S) : ∃ P, Tariff F k X Y P := by
  induction h with
  | @leaf X Y T Z o d t f =>
    exact ⟨_,.leaf o d t f t f (fun e => CutHost.asymm e e)⟩
  | join _ _ a b =>
    obtain ⟨_,f⟩ := a
    obtain ⟨_,g⟩ := b
    exact ⟨_,.join f g⟩

theorem Rich.padding (r : Rich F X Y) (n : Nat) : PadAt F (stage n) X Y := by
  intro o
  obtain ⟨_,d⟩ := (available.mpr ⟨o,r⟩) n
  obtain ⟨_,h,_⟩ := at_stage d
  exact diagonal h

-- A restriction keeps the selected tags. Its admissible bills undercut
-- those on the extension, not just a bound on their infimum.
def Under (P Q : Value → Prop) :=
  ∀ d, Q d → ∃ e, P e ∧ le e d

theorem Under.join {P' Q' : Value → Prop} (l : Under P P') (r : Under Q Q') :
    Under (combine_fees P Q) (combine_fees P' Q') := by
  rintro _ ⟨x,y,p,q,rfl⟩
  obtain ⟨_,a,u⟩ := l x p
  obtain ⟨_,b,v⟩ := r y q
  exact ⟨_,⟨_,_,a,b,rfl⟩,both u v⟩

theorem self_under (P : Value → Prop) : Under P P :=
  fun _ h => ⟨_,h,refl _⟩

theorem Tariff.extend_left (h : Tariff F k A B P) (w : ¬less A X) (pad : PadAt F k X A) :
    ∃ Q, Tariff F k X B Q ∧ Under P Q := by
  induction h with
  | @leaf A B T C V D o f t i u j g =>
    obtain ⟨p,q,a,b,r⟩ := f
    obtain ⟨l,pl,la⟩ := A.core.left p a
    rcases X.core.locate p l pl with xp|xl
    · have ex := (CutHost.cotrans o X).resolve_left w
      have tag {Z : Point} (v : Tagged A Z B) : Tagged X Z B :=
        ⟨fun _ z => v.1 _ (passL w z),v.2⟩
      refine ⟨_,.leaf ex ⟨p,q,xp,b,r⟩ (tag t) i (tag u) j g,?_⟩
      rintro _ ⟨x,y,c,d,h,v,m,e,rfl⟩
      exact ⟨_,⟨x,y,c,d,passL w h,v,m,e,rfl⟩,refl _⟩
    obtain ⟨_,z⟩ := pad ⟨l,xl,la⟩
    refine ⟨_,.join z (.leaf o ⟨p,q,a,b,r⟩ t i u j g),?_⟩
    rintro _ ⟨x,y,d,e,rfl⟩
    exact ⟨y,e,by rw [symV];exact rightward y (z.nonneg _ d)⟩
  | join _ b l _ =>
    obtain ⟨_,h,d⟩ := l w pad
    exact ⟨_,.join h b,d.join (self_under _)⟩

theorem Tariff.extend_right (h : Tariff F k A B P) (w : ¬less Y B) (pad : PadAt F k B Y) :
    ∃ Q, Tariff F k A Y Q ∧ Under P Q := by
  induction h with
  | @leaf A B T C V D o f t i u j g =>
    obtain ⟨p,q,a,b,r⟩ := f
    obtain ⟨l,lq,bl⟩ := B.core.right q b
    rcases Y.core.locate l q lq with yl|yq
    · obtain ⟨_,z⟩ := pad ⟨l,bl,yl⟩
      refine ⟨_,.join (.leaf o ⟨p,q,a,b,r⟩ t i u j g) z,?_⟩
      rintro _ ⟨x,y,d,e,rfl⟩
      exact ⟨x,d,rightward x (z.nonneg _ e)⟩
    have ex := (CutHost.cotrans o Y).resolve_right w
    have tag {Z : Point} (v : Tagged A Z B) : Tagged A Z Y :=
      ⟨v.1,fun _ z => v.2 _ (passU w z)⟩
    refine ⟨_,.leaf ex ⟨p,q,a,yq,r⟩ (tag t) i (tag u) j g,?_⟩
    rintro _ ⟨x,y,c,d,h,v,m,e,rfl⟩
    exact ⟨_,⟨x,y,c,d,h,passU w v,m,e,rfl⟩,refl _⟩
  | join a _ _ r =>
    obtain ⟨_,h,d⟩ := r w pad
    exact ⟨_,.join a h,(self_under _).join d⟩

#print axioms passL
#print axioms passU
#print axioms Tariff.ordered
#print axioms Tariff.nonneg
#print axioms diagonal
#print axioms Rich.padding
#print axioms Under.join
#print axioms self_under
#print axioms Tariff.extend_left
#print axioms Tariff.extend_right
end Spike.Stack.Twin
