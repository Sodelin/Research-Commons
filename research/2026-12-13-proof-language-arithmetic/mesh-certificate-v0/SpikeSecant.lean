import SpikeActual
import RateMarkov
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

-- Multiplying by a positive width below one cannot enlarge a gap.
theorem shrink (w : lt a b) (s : ¬Sep 1 a b)
    (h : Sep k (area a b x) (area a b y)) : Sep k x y := by
  have p := mulPos b.pos a.pos
  have d : 0<delta b a := (gap _ _).mp w
  have l : delta b a ≤ b.d*a.d := by
    rw [timesComm b.d]
    apply order
    intro e
    exact s (by unfold RelationalTail.Sep;rw [Int.one_mul]; exact weak e)
  have u : (b.d*a.d)*(x.d*y.d) ≤ delta b a*(k*delta y x) := by
    apply unscale p
    dsimp only [RelationalTail.Sep,area] at h
    simp only [delta,timesSub,subTimes,slide,timesComm,SignedOrderCore.switch] at h ⊢
    exact h
  exact unscale d (tri (rightScale (mulPos x.pos y.pos) l) u)

theorem short (o : less X Y) (f : Fine 1 X Y) :
    ∃ n, ∀ a b, Late (guess X) n a → Late (guess Y) n b → lt a b ∧ ¬Sep 1 a b := by
  obtain ⟨p,q,l,r,h⟩ := f
  obtain ⟨k,hk,i,g⟩ := WindowRate.wide o
  obtain ⟨j,v⟩ := RealGrid.left l
  obtain ⟨m,w⟩ := RealGrid.right r
  refine ⟨i+(j+m),?_⟩
  intro a b t z
  have aa := weak (v _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) t))
  have bb := weak (w _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) z))
  exact ⟨RelationalTail.pos hk (g _ _ (lower_cutoff (Nat.le_add_right _ _) t)
    (lower_cutoff (Nat.le_add_right _ _) z)),fun e =>
      h (CutMesh.left (positive 0) aa (CutMesh.right (positive 0) bb e))⟩

def Shadow (k : Int) (L R : Family) := ∀ n, ∃ x y, Late L n x ∧ Late R n y ∧ Near k x y

theorem shadow (o : less X Y) (f : Fine 1 X Y) (h : Close k (guess A) (guess B)) :
    Shadow k (score X Y A) (score X Y B) := by
  obtain ⟨i,g⟩ := short o f
  obtain ⟨m,r⟩ := h
  intro n
  obtain ⟨x,a⟩ := RealGrid.supply X (n+i)
  obtain ⟨y,b⟩ := RealGrid.supply Y (n+i)
  obtain ⟨u,l⟩ := RealGrid.supply A (n+m)
  obtain ⟨v,t⟩ := RealGrid.supply B (n+m)
  obtain ⟨w,s⟩ := g x y (lower_cutoff (Nat.le_add_left _ _) a) (lower_cutoff (Nat.le_add_left _ _) b)
  have e := r u v (lower_cutoff (Nat.le_add_left _ _) l) (lower_cutoff (Nat.le_add_left _ _) t)
  have z := lower_cutoff (Nat.le_add_right _ _) a
  have j := lower_cutoff (Nat.le_add_right _ _) b
  exact ⟨area x y u,area x y v,
    ⟨n,Nat.le_refl _,x,y,u,z,j,lower_cutoff (Nat.le_add_right _ _) l,rfl⟩,
    ⟨n,Nat.le_refl _,x,y,v,z,j,lower_cutoff (Nat.le_add_right _ _) t,rfl⟩,
    fun p => e.1 (shrink w s p),fun p => e.2 (shrink w s p)⟩

theorem exact_score (o : less X Y) (f : Fine 1 X Y) (s : Ready L) (t : Ready R) :
    ∃ V, Agree (guess V) (rate (guess X) L (guess Y) R) ∧
      Agree (score X Y V) (difference R L) := by
  have g := RateGate.quotient (RealGrid.ready X) s (RealGrid.ready Y) t
    (RateMarkov.apart (RealGrid.supply X) (RealGrid.supply Y) (.inl (WindowRate.wide o)))
  let V := CutHost.value (CleanCut.cut g.1 g.2)
  have e := (RelationalTail.same_iff (RealGrid.supply V) g.1 (RealGrid.ready V).2 g.2).mpr
    (fun p => (RealGrid.tests V p).1)
  obtain ⟨i,a⟩ := short o f
  have d (k : Int) (hk : 0<k) : Shadow k (score X Y V) (difference R L) := by
    intro n
    obtain ⟨m,p⟩ := NamedContinuity.close_of_agree e hk
    obtain ⟨u,b⟩ := g.1 (n+i+m)
    obtain ⟨v,c⟩ := RealGrid.supply V (n+i+m)
    have r := p v u (lower_cutoff (Nat.le_add_left _ _) c) (lower_cutoff (Nat.le_add_left _ _) b)
    obtain ⟨x,j,y,l,w,q,z,t,_,h⟩ := SignedQuotient.late.mp (lower_cutoff (Nat.le_add_right _ _) b)
    obtain ⟨xy,sh⟩ := a x y (lower_cutoff (Nat.le_add_left _ _) w) (lower_cutoff (Nat.le_add_left _ _) z)
    exact ⟨area x y v,_,⟨n,Nat.le_refl _,x,y,v,lower_cutoff (Nat.le_add_right _ _) w,
      lower_cutoff (Nat.le_add_right _ _) z,lower_cutoff
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) c,rfl⟩,
      PrimitiveIncrement.late.mpr ⟨l,j,lower_cutoff (Nat.le_add_right _ _) t,lower_cutoff (Nat.le_add_right _ _) q,rfl⟩,
      fun b => r.1 (shrink xy sh (GaugeReplay.carrySep rfl h.symm b)),
      fun b => r.2 (shrink xy sh (GaugeReplay.carrySep h.symm rfl b))⟩
  have i := (RealGrid.weight X Y V).2
  have j := PrimitiveIncrement.below t.2 s.2
  refine ⟨V,e,PositiveComparison.closed i j ?_,PositiveComparison.closed j i ?_⟩
  · rintro ⟨k,hk,n,b⟩
    obtain ⟨_,_,x,y,z⟩ := d k hk n
    exact z.2 (b _ _ y x)
  rintro ⟨k,hk,n,b⟩
  obtain ⟨_,_,x,y,z⟩ := d k hk n
  exact z.1 (b _ _ x y)


theorem Shadow.upper (h : Shadow (2*k) L R) (t : Ready R) (u : Upper L x)
    (hk : 0<k) (d : Sep k x y) : Upper R y := by
  obtain ⟨j,hj,i,f⟩ := u
  have a := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨m,b⟩ := t.2 _ a
  obtain ⟨p,q,l,r,v⟩ := h (i+m)
  have e := CutMesh.left hk (weak (RelationalTail.pos hj (f _ (lower_cutoff (Nat.le_add_right _ _) l)))) d
  have s := (RelationalTail.split e q).resolve_left v.1
  exact ⟨_,a,m,fun z g => (RelationalTail.split s z).resolve_left
    (b z q g (lower_cutoff (Nat.le_add_left _ _) r))⟩

theorem Shadow.lower (h : Shadow (2*k) L R) (t : Ready R) (u : Lower L y)
    (hk : 0<k) (d : Sep k x y) : Lower R x := by
  obtain ⟨j,hj,i,f⟩ := u
  have a := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨m,b⟩ := t.2 _ a
  obtain ⟨p,q,l,r,v⟩ := h (i+m)
  have e := CutMesh.right hk (weak (RelationalTail.pos hj (f _ (lower_cutoff (Nat.le_add_right _ _) l)))) d
  have s := (RelationalTail.split e q).resolve_right v.2
  exact ⟨_,a,m,fun z g => (RelationalTail.split s z).resolve_right
    (b q z (lower_cutoff (Nat.le_add_left _ _) r) g)⟩

#print axioms Shadow.upper
#print axioms Shadow.lower
#print axioms shrink
#print axioms short
#print axioms shadow
#print axioms exact_score
end Secant
end Spike.Stack.Twin
