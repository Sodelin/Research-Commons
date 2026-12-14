import TubeBand
set_option autoImplicit false
namespace TubeFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

theorem available (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (ordinary H x y) := by
  intro n
  have d := dense ab s g h (positive n)
  obtain ⟨v,p⟩ := OrdinaryTag.make xy (FreeReflection.interior
    (G:=graph H (stage n)) d ax xy yb (fun _ _ _ _ t => t)) (stage n)
  exact ⟨v,n,Nat.le_refl _,p⟩

open RationalProgram.Fixed (index optimal interior)

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)



private theorem join (p : Near (2*k) x y) (q : Near (2*k) y z) : Near k x z :=
  ⟨fun h => (RelationalTail.split h y).elim p.1 q.1,
    fun h => (RelationalTail.split h y).elim q.2 p.2⟩

-- Rational mesh threshold independent of window and mesh. Numerical
-- endpoint precision can still depend on the finite partition.
theorem direct (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b)
    (hk : 0<k) (hm : 0<m) (e : Local P H a b (2*stage (index a b (2*k))) m)
    (fineV : 2*stage (index a b (2*k))≤j)
    (fine : m≤j) (ax : le a x) (yb : le y b) (r : Sum (graph H j) j x y v) :
    ∃ i, ∀ w, Late (difference (P y) (P x)) i w → Near k v w := by
  have d : 0<2*k := mulPos (positive 1) hk
  have t := interior d ax yb (optimal ab d).1.2
  rw [timesComm x.d y.d] at t
  obtain ⟨i,f⟩ := sums ab s g h (positive _) hm (localize e (positive _) fineV) fine ax yb r _ d
  refine ⟨i,?_⟩
  intro w p
  obtain ⟨b,a,r,l,rfl⟩ := PrimitiveIncrement.late.mp p
  obtain ⟨u,j,o,q⟩ := f a b l r
  exact join ⟨GaugeLedger.small d (positive _) t o,GaugeLedger.small d (positive _) t q⟩
    ⟨j.2,j.1⟩

theorem approximation (ab : lt a b) (s : Total P a b) (g : Domain H a b)
    (h : Secants P H a b) (hk : 0<k) : ∃ n, ∀ x y v, le a x → le y b →
      Late (ordinary H x y) n v → ∃ i, ∀ w,
        Late (difference (P y) (P x)) i w → Near k v w := by
  have pos : 0<2*stage (index a b (2*k)) := mulPos (positive 1) (positive _)
  obtain ⟨m,hm,e⟩ := h _ pos
  obtain ⟨j,q⟩ := oneRep pos
  obtain ⟨n,p⟩ := oneRep hm
  refine ⟨n+j,?_⟩
  rintro x y v ax yb ⟨i,t,r⟩
  have u := stageLe (Nat.le_trans (Nat.le_add_right _ _) t)
  have o := stageLe (Nat.le_trans (Nat.le_add_left _ _) t)
  exact direct ab s g h hk hm e (q.symm ▸ o) (p.symm ▸ u) ax yb r

theorem supplied (s : Total P a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (difference (P y) (P x)) :=
  PrimitiveIncrement.supply (s _ (trans ax (weak xy)) yb) (s _ ax (trans (weak xy) yb))

-- Comparing two arbitrary meshes requires only one common late endpoint
-- difference; it does not require a global depth for all meshes.
theorem mesh_stable (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b)
    (hk : 0<k) : ∃ n, ∀ x y u v, le a x → le y b →
      Late (ordinary H x y) n u → Late (ordinary H x y) n v → Near k u v := by
  obtain ⟨n,f⟩ := approximation ab s g h (show 0<2*k from mulPos (positive 1) hk)
  refine ⟨n,?_⟩
  intro x y u v ax yb p q
  obtain ⟨i,l⟩ := f _ _ _ ax yb p
  obtain ⟨j,r⟩ := f _ _ _ ax yb q
  obtain ⟨_,_,z⟩ := p
  obtain ⟨w,t⟩ := supplied s ax (OrdinaryTag.positive_span z) yb (i+j)
  have b' := r _ (lower_cutoff (Nat.le_add_left _ _) t)
  exact join (l _ (lower_cutoff (Nat.le_add_right _ _) t)) ⟨b'.2,b'.1⟩

theorem paired (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    JoinAudit.OftenClose (ordinary H x y) (difference (P y) (P x)) := by
  have u := available ab s g h ax xy yb
  intro n k hk
  obtain ⟨m,f⟩ := approximation ab s g h hk
  obtain ⟨v,r⟩ := u (n+m)
  obtain ⟨i,t⟩ := f _ _ _ ax yb (lower_cutoff (Nat.le_add_left _ _) r)
  obtain ⟨w,p⟩ := supplied s ax xy yb (n+i)
  exact ⟨v,w,lower_cutoff (Nat.le_add_right _ _) r,lower_cutoff (Nat.le_add_right _ _) p,
    t _ (lower_cutoff (Nat.le_add_left _ _) p)⟩

theorem recover (ab : lt a b) (s : Total P a b) (g : Domain H a b) (h : Secants P H a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (ordinary H x y) ∧ IsCut (ordinary H x y) ∧
    Supply (difference (P y) (P x)) ∧ IsCut (difference (P y) (P x)) ∧
    ∀ p, (Lower (ordinary H x y) p ↔ Lower (difference (P y) (P x)) p) ∧
         (Upper (ordinary H x y) p ↔ Upper (difference (P y) (P x)) p) := by
  have u := available ab s g h ax xy yb
  have v := supplied s ax xy yb
  have c : Cauchy (ordinary H x y) := by
    intro k hk
    obtain ⟨n,o⟩ := mesh_stable ab s g h hk
    exact ⟨n,fun _ _ p q => (o _ _ _ _ ax yb p q).2⟩
  have d : Cauchy (difference (P y) (P x)) :=
    PrimitiveIncrement.below (compatible ab s g h (trans ax (weak xy)) rfl yb).1
      (compatible ab s g h ax rfl (trans (weak xy) yb)).1
  have eq := (JoinAudit.close_iff u v c d).mp (paired ab s g h ax xy yb)
  exact ⟨u,CleanCut.cut u c,v,CleanCut.cut v d,
    FixedSorted.both u v ((RelationalTail.same_iff u v c d).mpr eq)⟩

#print axioms direct
#print axioms available
#print axioms approximation
#print axioms supplied
#print axioms mesh_stable
#print axioms paired
#print axioms recover
end TubeFTC
