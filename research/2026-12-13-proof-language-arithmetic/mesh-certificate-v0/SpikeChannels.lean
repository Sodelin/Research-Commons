import SpikeDustFTC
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

-- No doubling: independent channels contribute their exact clipped
-- widths. Distinct overlapping bands may both be charged at one tag.
theorem debit_append (s t : List Band) (x y : Value) :
    debit (s ++ t) x y = add (debit s x y) (debit t x y) := by
  induction s with
  | nil => exact (ze _).symm
  | cons b s ih =>
    change add _ (debit (s ++ t) x y) = add (add _ (debit s x y)) (debit t x y)
    rw [ih,assoc]

def Budgeted (F J : Data) (s : List Band) (k : Int) :=
  ∀ T Z, F T Z → ∃ W a, J T W ∧ Radius Z W a ∧
    ∀ p q, T.L p → T.U q → (¬Sep k p q) →
      ∀ x y, lt p x → lt y q → lt x y → le (area x y a) (debit s x y)

theorem Match.budgeted (g : Match F J s k) (hk : 0<k) : Budgeted F J s k := by
  intro T Z z
  obtain ⟨W,w,r⟩ := g _ _ z
  rcases r with a|⟨b,e,i,j⟩
  · exact ⟨W,_,w,a,fun _ _ _ _ _ x y _ _ v => transV (free x y) (surplus _ (weak v))⟩
  refine ⟨W,_,w,j,?_⟩
  intro p q c d u
  obtain ⟨l,r⟩ := wrap hk i c d u
  exact fun _ _ v w z => paid e (transV l (weak v)) (transV (weak w) r) (weak z)

theorem Budgeted.concat (g : Budgeted F J s k) (h : Budgeted J K t k) :
    Budgeted F K (s ++ t) k := by
  intro T Z z
  obtain ⟨W,a,w,r,u⟩ := g _ _ z
  obtain ⟨M,b,m,v,l⟩ := h _ _ w
  refine ⟨M,_,m,triangle r v,?_⟩
  intro p q c d f x y e i j
  rw [debit_append]
  exact transV (asle (GaugeLedger.linear _ _ _ _))
    (both (u _ _ c d f _ _ e i j) (l _ _ c d f _ _ e i j))

theorem Budgeted.trace (m : Budgeted F J s k) (h : Mesh F k X Y S) :
    ∃ R, Mesh J k X Y R ∧ Tracks s X Y S R := by
  induction h with
  | @leaf X Y T Z o f t z =>
    obtain ⟨W,a,w,l,u⟩ := m T Z z
    refine ⟨_,.leaf o f t w,?_⟩
    obtain ⟨p,q,c,d,j⟩ := f
    have r := u _ _ (t.1 _ c) (t.2 _ d) j
    intro n
    obtain ⟨v,w,v',w',g⟩ := l n
    obtain ⟨i,a⟩ := RealGrid.left c
    obtain ⟨j,b⟩ := RealGrid.right d
    obtain ⟨t,ht,m,sep⟩ := WindowRate.wide o
    refine ⟨(n+m)+(i+j),?_⟩
    intro x y hx hy
    have a' := Nat.le_trans (Nat.le_add_right n m) (Nat.le_add_right (n+m) (i+j))
    have b' := Nat.le_trans (Nat.le_add_left m n) (Nat.le_add_right (n+m) (i+j))
    have c' := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left (i+j) (n+m))
    have d' := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left (i+j) (n+m))
    have xy := RelationalTail.pos ht (sep x y (lower_cutoff b' hx) (lower_cutoff b' hy))
    exact ⟨_,_,⟨n,Nat.le_refl _,x,y,v,lower_cutoff a' hx,lower_cutoff a' hy,v',rfl⟩,
      ⟨n,Nat.le_refl _,x,y,w,lower_cutoff a' hx,lower_cutoff a' hy,w',rfl⟩,
      inflate (scaled xy g) (r x y (a x (lower_cutoff c' hx)) (b y (lower_cutoff d' hy)) xy)⟩
  | join _ _ l r =>
    obtain ⟨_,p,u⟩ := l
    obtain ⟨_,q,v⟩ := r
    exact ⟨_,.join p q,u.join v⟩


theorem additive_trace (g : Match F J s i) (h : Match J K t j)
    (hi : 0<i) (hj : 0<j) (e : i≤k) (f : j≤k) (m : Mesh F k X Y S) :
    ∃ R, Mesh K k X Y R ∧ Tracks (s ++ t) X Y S R ∧
      ∀ x y, le (debit (s ++ t) x y) (add (total s) (total t)) := by
  have hk := tri hi e
  obtain ⟨R,q,r⟩ := (((trim g hi e).budgeted hk).concat ((trim h hj f).budgeted hk)).trace m
  refine ⟨R,q,r,fun x y => ?_⟩
  rw [←Dust.cost]
  exact budget _ _ _

-- Closed contacts need slack for buffering, but any independent
-- strict rational fee bounds survive that operation and composition.
theorem closed_additive (g : Covered F J s) (h : Covered J K t)
    (u : lt (total s) a) (v : lt (total t) b) :
    ∃ w i, 0<i ∧ lt (total w) (add a b) ∧
      ∀ k, i≤k → ∀ X Y S, Mesh F k X Y S → ∃ R, Mesh K k X Y R ∧ Tracks w X Y S R := by
  obtain ⟨s',i,p,l,f⟩ := refine_bill g u
  obtain ⟨t',j,q,r,d⟩ := refine_bill h v
  obtain ⟨m,e,z⟩ : ∃ m, i≤m ∧ j≤m := by
    by_cases a : i<j
    · exact ⟨j,weak a,refl _⟩
    exact ⟨i,refl _,order a⟩
  refine ⟨s' ++ t',m,tri p e,?_,?_⟩
  · rw [Dust.cost]
    have j' := mulPos (total s').pos a.pos
    have w := scale j' (show 1≤a.v*(total s').d-(total s').v*a.d from (gap _ _).mp f)
    rw [timesComm _ 1,Int.one_mul] at w
    exact TubePatch.smaller (RelationalTail.pos j'
      ((shiftSep (total s') a (total t') _).mpr w)) (monotone a (weak d))
  intro k o X Y S mesh
  obtain ⟨R,b,c,_⟩ := additive_trace l r p q (tri e o) (tri z o) mesh
  exact ⟨R,b,c⟩

#print axioms closed_additive
#print axioms debit_append
#print axioms Match.budgeted
#print axioms Budgeted.concat
#print axioms Budgeted.trace
#print axioms additive_trace
end Strip
end Secant
end Spike.Stack.Twin
