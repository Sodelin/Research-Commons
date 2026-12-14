import IncrementRecovery
import PrimitiveIncrement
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

-- The spatial radius is uniform. The precision demanded of the
-- endpoint readings may depend on the actual edge AND the actual tag.
def Local (P : Value → Family) (G : Graph) (a b : Value) (k m : Int) :=
  ∀ x y t v, le a x → ∀ xy : lt x y, le y b → ¬Sep m x y →
    (t=x ∨ t=y) → G t v → ∃ n, ∀ p q, Late (P x) n p → Late (P y) n q →
      Near k (RawRatio.rising x y (add q (neg p)) xy) v

def Secants (P : Value → Family) (G : Graph) (a b : Value) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ Local P G a b k m

def Total (P : Value → Family) (a b : Value) :=
  ∀ x, le a x → le x b → Supply (P x)

theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩


private theorem puncture (ab : lt a b) (g : Dense G a b) (ax : le a x) (xb : le x b)
    (hm : 0<m) : ∃ t v, le a t ∧ le t b ∧ G t v ∧ Near m x t ∧ (lt x t ∨ lt t x) := by
  have notSep : ¬Sep m x x := fun h => noLt (refl _) (RelationalTail.pos hm h)
  have h := (interval hm).mpr ⟨notSep,notSep⟩
  by_cases l : x.v*b.d < b.v*x.d
  · have i := FreeReflection.interior (G:=fun t v => G t v ∧ lt x t) g ax l (refl _)
      (fun _ _ p _ q => ⟨q,p⟩)
    obtain ⟨t,v,xt,tb,u,w,tv,r⟩ := i x _ _ (refl _) (weak l) h.1 h.2
    have z := (interval (t:=x) (x:=t) hm).mp ⟨u,w⟩
    exact ⟨t,v,trans ax xt,tb,tv,⟨z.2,z.1⟩,.inl r⟩
  have l' : lt a x := by
    apply ltUnscale b.pos
    have p := ltScale x.pos ab
    have q := scale a.pos (order l)
    simp only [slide,switch,timesComm] at p q ⊢
    exact tri p q
  have i := FreeReflection.interior (G:=fun t v => G t v ∧ lt t x) g (refl _) l' xb
    (fun _ _ _ p q => ⟨q,p⟩)
  obtain ⟨t,v,at',tx,u,w,tv,r⟩ := i x _ _ (weak l') (refl _) h.1 h.2
  have z := (interval (t:=x) (x:=t) hm).mp ⟨u,w⟩
  exact ⟨t,v,at',trans tx xb,tv,⟨z.2,z.1⟩,.inr r⟩


private theorem together (p : Near (2*k) x u) (q : Near (2*k) y v) (s : Same u v) :
    ¬Sep k x y := fun bad => (RelationalTail.split bad u).elim p.1
      (fun z => q.2 (carrySep s rfl z))


-- Unit tolerance at one spatial scale already forces all late endpoint
-- observations at equal inputs to agree. Supply is needed only at the tag.
theorem below (ab : lt a b) (s : Total P a b) (g : Dense G a b) (hm : 0<m)
    (e : Local P G a b 1 m) (ax : le a x) (eq : Same x y) (yb : le y b) :
    RelationalTail.Below (P y) (P x) := by
  intro k hk
  have xb : le x b := carryLe eq.symm rfl yb
  have ay : le a y := carryLe rfl eq ax
  have d : 0<2*k := mulPos (positive 1) hk
  have im := orderJoin (refl m) (weak d)
  have ik := orderJoin (weak hm) (refl (2*k))
  rw [Int.add_zero] at im
  rw [comm 0,Int.add_zero] at ik
  obtain ⟨t,l,at',tb,tag,z,r⟩ := puncture ab g ax xb (tri hm im)
  have near {i j : Value} (ai : le a i) (ij : lt i j) (jb : le j b)
      (sm : ¬Sep (m+2*k) i j) (edge : t=i ∨ t=j) :
      ∃ n, ∀ p q, Late (P i) n p → Late (P j) n q →
        Near (2*k) (add q (neg p)) (area i j l) := by
    have down {n : Int} (a' : n≤m+2*k) : ¬Sep n i j :=
      fun r' => sm (tri r' (rightScale ((gap _ _).mp ij) a'))
    obtain ⟨n,f⟩ := e i j t l ai ij jb (down im) edge tag
    refine ⟨n,?_⟩
    intro p q hp hq
    have a' := weight (hk:=positive 0) (weak ij) ((RawRatio.rising_iff ij).mp rfl) (f p q hp hq)
    have o : 2*k*delta j i < 1*(j.d*i.d) := by
      rw [Int.one_mul,timesComm j.d i.d]
      by_cases bad : 2*k*delta j i < i.d*j.d
      · exact bad
      exact False.elim (down ik (order bad))
    exact ⟨GaugeLedger.small d (positive 0) o a'.2,GaugeLedger.small d (positive 0) o a'.1⟩
  rcases r with l'|r'
  · obtain ⟨i,h⟩ := near ax l' tb z.1 (.inr rfl)
    obtain ⟨j,f⟩ := near ay (carryLt eq rfl l') tb (fun bad => z.1 (carrySep eq.symm rfl bad)) (.inr rfl)
    obtain ⟨w,W⟩ := s _ at' tb (i+j)
    refine ⟨i+j,?_⟩
    intro v u q p bad
    have A := h u w (lower_cutoff (Nat.le_add_right _ _) p) (lower_cutoff (Nat.le_add_right _ _) W)
    have B := f v w (lower_cutoff (Nat.le_add_left _ _) q) (lower_cutoff (Nat.le_add_left _ _) W)
    have N := together B A (carryArea eq.symm rfl rfl)
    rw [sym w (neg v),sym w (neg u)] at N
    exact N ((shiftSep _ _ _ _).mpr (OrientedCut.reflected.mpr bad))
  obtain ⟨i,h⟩ := near at' r' xb z.2 (.inl rfl)
  obtain ⟨j,f⟩ := near at' (carryLt rfl eq r') yb (fun bad => z.2 (carrySep rfl eq.symm bad)) (.inl rfl)
  obtain ⟨w,W⟩ := s _ at' tb (i+j)
  refine ⟨i+j,?_⟩
  intro v u q p bad
  have A := h w u (lower_cutoff (Nat.le_add_right _ _) W) (lower_cutoff (Nat.le_add_right _ _) p)
  have B := f w v (lower_cutoff (Nat.le_add_left _ _) W) (lower_cutoff (Nat.le_add_left _ _) q)
  exact together A B (carryArea rfl eq rfl) ((shiftSep _ _ _ _).mpr bad)

theorem agree (ab : lt a b) (s : Total P a b) (g : Dense G a b) (hm : 0<m)
    (e : Local P G a b 1 m) (ax : le a x) (eq : Same x y) (yb : le y b) :
    Agree (P x) (P y) :=
  ⟨below ab s g hm e (carryLe rfl eq ax) eq.symm (carryLe eq.symm rfl yb),
   below ab s g hm e ax eq yb⟩

theorem cauchy (ab : lt a b) (s : Total P a b) (g : Dense G a b) (hm : 0<m)
    (e : Local P G a b 1 m) (ax : le a x) (xb : le x b) : Cauchy (P x) :=
  below ab s g hm e ax rfl xb

theorem coherent (ab : lt a b) (s : Total P a b) (g : Dense G a b) (hm : 0<m)
    (e : Local P G a b 1 m) (ax : le a x) (eq : Same x y) (yb : le y b) :
    IsCut (P x) ∧ IsCut (P y) ∧
      ∀ p, (Lower (P x) p ↔ Lower (P y) p) ∧ (Upper (P x) p ↔ Upper (P y) p) :=
  let xb := carryLe eq.symm rfl yb
  let ay := carryLe rfl eq ax
  let l := s _ ax xb
  let r := s _ ay yb
  ⟨CleanCut.cut l (cauchy ab s g hm e ax xb),CleanCut.cut r (cauchy ab s g hm e ay yb),
   FixedSorted.both l r (agree ab s g hm e ax eq yb)⟩

#print axioms below
#print axioms agree
#print axioms cauchy
#print axioms coherent
end FamilyFTC
