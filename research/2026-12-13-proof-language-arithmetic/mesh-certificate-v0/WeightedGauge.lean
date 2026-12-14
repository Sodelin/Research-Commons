import GaugeReadings
set_option autoImplicit false
namespace WeightedGauge
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open NamedGraph (Agree)
open WindowSlope (le area)
open AdjacentSplice (delta)
open EndpointMotion (add)
open CompletedGauge (Chart)
open GaugeLedger (Ledger readings)
open GaugeWindow (increment)
variable {a b x y z l u : Value} {j k : Int} {F G : Family}
variable {P : Value → Family} {D : (Value → Prop) → (Value → Prop) → Family → Prop}

/-- Keep the actual completed tag's ordinate family at every leaf.
    Each ordinate is read independently late, then weighted by the
    rational length of its own cell. -/
def piece (x y : Value) (Y : Family) : Family :=
  fun n z => ∃ v, Late Y n v ∧ z = area x y v

def combine (F G : Family) : Family :=
  fun n z => ∃ v w, Late F n v ∧ Late G n w ∧ z = add v w

inductive Weighted (P : Value → Family)
    (D : (Value → Prop) → (Value → Prop) → Family → Prop) (a b : Value) (j k : Int) :
    Value → Value → Value → Value → Family → Prop where
  | leaf {x y L U p q l u Y} : le a x → le x y → le y b → ¬Sep k x y →
      CutAudit.Core L U → (∀ t, CutAudit.lt t a → L t) → (∀ t, CutAudit.lt b t → U t) →
      Chart P D a b j L U p q l u → CutAudit.lt p x → CutAudit.lt y q → ¬U x → ¬L y →
      D L U Y → Supply Y → Cauchy Y → Lower Y l → Upper Y u →
      Weighted P D a b j k x y (area x y l) (area x y u) (piece x y Y)
  | join {x y z l u i o F G} : Weighted P D a b j k x y l u F →
      Weighted P D a b j k y z i o G →
      Weighted P D a b j k x z (add l i) (add u o) (combine F G)

/-- Existence of an actual family of weighted sums costs no more than
    the original bracket proof. -/
theorem realize (d : Ledger P D a b j k x y l u) :
    ∃ F, Weighted P D a b j k x y l u F := by
  induction d with
  | leaf ax xy yb n c f g h p q t w =>
    obtain ⟨Y,v,s,cy,low,high⟩ := h.2.2.2.1
    exact ⟨_,.leaf ax xy yb n c f g h p q t w v s cy low high⟩
  | join _ _ a' b' =>
    obtain ⟨_,f⟩ := a'
    obtain ⟨_,g⟩ := b'
    exact ⟨_,.join f g⟩

theorem forget (d : Weighted P D a b j k x y l u F) : Ledger P D a b j k x y l u := by
  induction d with
  | leaf ax xy yb n c f g h p q t w _ _ _ _ _ => exact .leaf ax xy yb n c f g h p q t w
  | join _ _ a' b' => exact .join a' b'

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  have u := scale (mulPos z.pos r.pos) h
  have v := scale (mulPos x.pos y.pos) q
  have p := orderJoin u v
  dsimp only [le,add,AdjacentSplice.plus]
  simp only [distribute,distributeLeft,slide,switch,timesComm] at p ⊢
  exact p

-- Nonnegative-width scaling, adapted from GaugeLedger.
private theorem scaleLe (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q

/-- Every sufficiently late weighted sum, not just one hand-picked
    ordinate per cell, lies in the actual ledger band. -/
theorem receipt (d : Weighted P D a b j k x y l u F) :
    Supply F ∧ ∃ n, ∀ v, Late F n v → le l v ∧ le v u := by
  induction d with
  | leaf _ xy _ _ _ _ _ _ _ _ _ _ _ sy _ lo hi =>
    constructor
    · intro n
      obtain ⟨v,hv⟩ := sy n
      exact ⟨_,n,Nat.le_refl _,v,hv,rfl⟩
    obtain ⟨_,hm,i,t⟩ := lo
    obtain ⟨_,hn,j',w⟩ := hi
    refine ⟨i+j',?_⟩
    rintro _ ⟨_,p,v,hv,rfl⟩
    have a' := lower_cutoff p hv
    exact ⟨scaleLe xy (weak (RelationalTail.pos hm (t v (lower_cutoff (Nat.le_add_right _ _) a')))),
      scaleLe xy (weak (RelationalTail.pos hn (w v (lower_cutoff (Nat.le_add_left _ _) a'))))⟩
  | join _ _ h g =>
    obtain ⟨f,i,lo⟩ := h
    obtain ⟨t,r,hi⟩ := g
    constructor
    · intro n
      obtain ⟨v,hv⟩ := f n
      obtain ⟨w,hw⟩ := t n
      exact ⟨_,n,Nat.le_refl _,v,w,hv,hw,rfl⟩
    refine ⟨i+r,?_⟩
    rintro _ ⟨_,p,v,w,hv,hw,rfl⟩
    obtain ⟨l1,l2⟩ := lo v (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) p) hv)
    obtain ⟨r1,r2⟩ := hi w (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) p) hw)
    exact ⟨both l1 r1,both l2 r2⟩

#print axioms realize
#print axioms forget
#print axioms receipt

/-- Unlike unrestricted bracket readings, an accepted value must be
    the actual result of summing weighted ordinate reports. -/
def sums (P : Value → Family)
    (D : (Value → Prop) → (Value → Prop) → Family → Prop) (a b : Value) : Family :=
  fun n z => ∃ j k l u F, 0<j ∧ 0<k ∧ Weighted P D a b j k a b l u F ∧
    ¬Sep (Int.ofNat n+1) l u ∧ Late F n z ∧ le l z ∧ le z u

theorem sub {n : Nat} (s : sums P D a b n z) : readings P D a b n z := by
  obtain ⟨j,k,l,u,_,h,g,d,t,_,e⟩ := s
  exact ⟨j,k,l,u,h,g,forget d,t,e⟩

theorem available {n : Nat} (s : readings P D a b n z) :
    ∃ v, sums P D a b n v := by
  obtain ⟨j,k,l,u,h,g,d,t,_⟩ := s
  obtain ⟨F,p⟩ := realize d
  obtain ⟨sf,i,w⟩ := receipt p
  obtain ⟨v,hv⟩ := sf (n+i)
  exact ⟨v,j,k,l,u,F,h,g,p,t,lower_cutoff (Nat.le_add_right _ _) hv,
    w v (lower_cutoff (Nat.le_add_left _ _) hv)⟩

theorem supply_iff : Supply (sums P D a b) ↔ Supply (readings P D a b) := by
  constructor
  · intro s n
    obtain ⟨v,i,t,h⟩ := s n
    exact ⟨v,i,t,sub h⟩
  intro s n
  obtain ⟨_,i,t,h⟩ := s n
  obtain ⟨v,p⟩ := available h
  exact ⟨v,i,t,p⟩

theorem converge (s : Supply (readings P D a b)) (u : Supply G)
    (h : Agree (readings P D a b) G) :
    Supply (sums P D a b) ∧ Cauchy (sums P D a b) ∧
      Agree (sums P D a b) G ∧
        ∀ p, (Lower (sums P D a b) p ↔ Lower G p) ∧
          (Upper (sums P D a b) p ↔ Upper G p) := by
  have incl {n v} (e : Late (sums P D a b) n v) : Late (readings P D a b) n v := by
    obtain ⟨i,t,p⟩ := e
    exact ⟨i,t,sub p⟩
  have v := supply_iff.mpr s
  have r : Agree (sums P D a b) G := by
    constructor
    · intro k hk
      obtain ⟨i,f⟩ := h.1 k hk
      exact ⟨i,fun _ _ x y => f _ _ (incl x) y⟩
    intro k hk
    obtain ⟨i,f⟩ := h.2 k hk
    exact ⟨i,fun _ _ x y => f _ _ x (incl y)⟩
  exact ⟨v,WeakAnchored.through u r.1 r.2,r,FixedSorted.both v u r⟩

theorem derivative (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : CompletedGauge.Derivative P D a b) (s : EndpointTest.Supplied P a b) :
    Supply (sums P D a b) ∧ Cauchy (sums P D a b) ∧
      Agree (sums P D a b) (increment P a b) ∧ ∀ p,
        (Lower (sums P D a b) p ↔ Lower (increment P a b) p) ∧
        (Upper (sums P D a b) p ↔ Upper (increment P a b) p) := by
  obtain ⟨sr,_,e,_⟩ := GaugeLedger.convergence ab bar h s
  exact converge sr (PrimitiveIncrement.supply (s b ab (refl _)) (s a (refl _) ab)) e

#print axioms sub
#print axioms available
#print axioms supply_iff
#print axioms converge
#print axioms derivative
end WeightedGauge
