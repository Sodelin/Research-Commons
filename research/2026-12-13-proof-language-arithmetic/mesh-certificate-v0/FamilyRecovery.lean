import FamilyBand
set_option autoImplicit false
namespace FamilyFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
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
theorem direct (ab : lt a b) (s : Total P a b) (g : Dense G a b) (h : Secants P G a b)
    (hk : 0<k) (hm : 0<m) (e : Local P G a b (stage (index a b (2*k))) m)
    (fine : m≤j) (ax : le a x) (yb : le y b) (r : Sum G j x y v) :
    ∃ i, ∀ w, Late (difference (P y) (P x)) i w → Near k v w := by
  have d : 0<2*k := mulPos (positive 1) hk
  have t := interior d ax yb (optimal ab d).1.2
  rw [timesComm x.d y.d] at t
  obtain ⟨i,f⟩ := sums ab s g h (positive _) hm e fine ax yb r _ d
  refine ⟨i,?_⟩
  intro w p
  obtain ⟨b,a,r,l,rfl⟩ := PrimitiveIncrement.late.mp p
  obtain ⟨u,j,o,q⟩ := f a b l r
  exact join ⟨GaugeLedger.small d (positive _) t o,GaugeLedger.small d (positive _) t q⟩
    ⟨j.2,j.1⟩

theorem uniform (ab : lt a b) (s : Total P a b) (g : Dense G a b)
    (h : Secants P G a b) (hk : 0<k) : ∃ n, ∀ x y v, le a x → le y b →
      Late (ordinary G x y) n v → ∃ i, ∀ w,
        Late (difference (P y) (P x)) i w → Near k v w := by
  obtain ⟨m,hm,e⟩ := h (stage (index a b (2*k))) (positive _)
  obtain ⟨n,p⟩ := oneRep hm
  refine ⟨n,?_⟩
  rintro x y v ax yb ⟨i,t,r⟩
  have u := stageLe t
  exact direct ab s g h hk hm e (p.symm ▸ u) ax yb r

theorem supplied (s : Total P a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (difference (P y) (P x)) :=
  PrimitiveIncrement.supply (s _ (trans ax (weak xy)) yb) (s _ ax (trans (weak xy) yb))

-- Comparing two arbitrary meshes requires only one common late endpoint
-- difference; it does not require a global depth for all meshes.
theorem stable (ab : lt a b) (s : Total P a b) (g : Dense G a b) (h : Secants P G a b)
    (hk : 0<k) : ∃ n, ∀ x y u v, le a x → le y b →
      Late (ordinary G x y) n u → Late (ordinary G x y) n v → Near k u v := by
  obtain ⟨n,f⟩ := uniform ab s g h (show 0<2*k from mulPos (positive 1) hk)
  refine ⟨n,?_⟩
  intro x y u v ax yb p q
  obtain ⟨i,l⟩ := f _ _ _ ax yb p
  obtain ⟨j,r⟩ := f _ _ _ ax yb q
  obtain ⟨_,_,z⟩ := p
  obtain ⟨w,t⟩ := supplied s ax (OrdinaryTag.positive_span z) yb (i+j)
  have b' := r _ (lower_cutoff (Nat.le_add_left _ _) t)
  exact join (l _ (lower_cutoff (Nat.le_add_right _ _) t)) ⟨b'.2,b'.1⟩

theorem paired (ab : lt a b) (s : Total P a b) (g : Dense G a b) (h : Secants P G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    JoinAudit.OftenClose (ordinary G x y) (difference (P y) (P x)) := by
  have u := OrdinaryTag.supply.mpr ⟨xy,
    FreeReflection.interior (G:=G) g ax xy yb (fun _ _ _ _ t => t)⟩
  intro n k hk
  obtain ⟨m,f⟩ := uniform ab s g h hk
  obtain ⟨v,r⟩ := u (n+m)
  obtain ⟨i,t⟩ := f _ _ _ ax yb (lower_cutoff (Nat.le_add_left _ _) r)
  obtain ⟨w,p⟩ := supplied s ax xy yb (n+i)
  exact ⟨v,w,lower_cutoff (Nat.le_add_right _ _) r,lower_cutoff (Nat.le_add_right _ _) p,
    t _ (lower_cutoff (Nat.le_add_left _ _) p)⟩

theorem recover (ab : lt a b) (s : Total P a b) (g : Dense G a b) (h : Secants P G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Supply (ordinary G x y) ∧ IsCut (ordinary G x y) ∧
    Supply (difference (P y) (P x)) ∧ IsCut (difference (P y) (P x)) ∧
    ∀ p, (Lower (ordinary G x y) p ↔ Lower (difference (P y) (P x)) p) ∧
         (Upper (ordinary G x y) p ↔ Upper (difference (P y) (P x)) p) := by
  have u := OrdinaryTag.supply.mpr ⟨xy,
    FreeReflection.interior (G:=G) g ax xy yb (fun _ _ _ _ t => t)⟩
  have v := supplied s ax xy yb
  have c : Cauchy (ordinary G x y) := by
    intro k hk
    obtain ⟨n,o⟩ := stable ab s g h hk
    exact ⟨n,fun _ _ p q => (o _ _ _ _ ax yb p q).2⟩
  obtain ⟨m,r,e⟩ := h 1 (positive 0)
  have d : Cauchy (difference (P y) (P x)) :=
    PrimitiveIncrement.below (cauchy ab s g r e (trans ax (weak xy)) yb)
      (cauchy ab s g r e ax (trans (weak xy) yb))
  have eq := (JoinAudit.close_iff u v c d).mp (paired ab s g h ax xy yb)
  exact ⟨u,CleanCut.cut u c,v,CleanCut.cut v d,
    FixedSorted.both u v ((RelationalTail.same_iff u v c d).mpr eq)⟩

#print axioms direct
#print axioms uniform
#print axioms supplied
#print axioms stable
#print axioms paired
#print axioms recover
end FamilyFTC
