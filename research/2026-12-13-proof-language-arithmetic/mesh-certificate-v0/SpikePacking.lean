import SpikeScatter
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


theorem split_cost (k : Int) (x y : Value) :
    pump k (add x y) = add (pump k x) (pump k y) := by
  dsimp only [add,pump,AdjacentSplice.plus]
  rw [distribute,slide,slide]

theorem paid (hk : 0<k) (x y : Value) (h : lt x y) :
    le (atom 0) (area x y (unit hk)) := by
  dsimp only [le,area,atom,unit]
  rw [zeroTimes,timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul]
  exact weak ((gap _ _).mp h)

theorem damp (hi : 0<i) (a b : Value) :
    ∃ m : Int, 0<m ∧ le (width a b) (pump m (unit hi)) := by
  let n := ((width a b).v*i).toNat
  have q := scale (positive n) (show 1≤(width a b).d from (width a b).pos)
  refine ⟨stage n,positive _,?_⟩
  change (width a b).v*i ≤ (stage n*1)*(width a b).d
  exact tri (weak (Stair.next _)) (by rw [timesComm (stage n) 1, Int.one_mul];rw [timesComm _ 1,Int.one_mul] at q; exact q)

theorem invoice (s : Stair.Boxed F X Y p q) (hi : 0<i) (hj : 0<j)
    (g : le (width p q) (pump k (unit hj))) (e : j=2*(2*i))
    (w : Tariff F (stage n) A B P) (l : ¬less A X) (r : ¬less Y B) :
    ∃ Q, Pack F n hj A B Q ∧ ∀ d, Q d → ∀ x y, A.L x → B.U y →
      ∃ v, P v ∧ le v (add (area x y (unit hi)) (pump k d)) := by
  induction w with
  | @leaf A B T C M D o f t c u z b =>
    rcases classify hi C D with ⟨a,v,h,w,m⟩|⟨a,v,h,w,m⟩
    · refine ⟨_,.skip o,?_⟩
      rintro _ rfl x y b' y'
      have j' := CutAudit.separated B.core (to_left o b') y'
      have h' : pump k (atom 0)=atom 0 := by
        dsimp only [pump,atom]
        rw [timesComm _ 0,zeroTimes]
      rw [h',symV,ze]
      exact ⟨_,⟨x,y,a,v,b',y',h,w,rfl⟩,rectangle_bound j' hi m⟩
    have m' : Sep j a v := by rw [e];exact m
    refine ⟨_,.hit o f t c u z h w m',?_⟩
    rintro _ ⟨x,y,x',y',rfl⟩ a b l' r'
    have p' := (s _ _ ⟨fun _ h => t.1 _ (passL l h),fun _ h => t.2 _ (passU r h)⟩ c).1
    have q' := (s _ _ ⟨fun _ h => u.1 _ (passL l h),fun _ h => u.2 _ (passU r h)⟩ z).2
    have f₁ := increase (CutAudit.separated B.core (to_left o x') y') g
    have eq : area x y (pump k (unit hj)) = pump k (area x y (unit hj)) := by
      dsimp only [pump,area]
      rw [SignedOrderCore.switch (delta _ _) k]
    rw [eq] at f₁
    rw [symV]
    exact ⟨_,⟨x,y,p,q,x',y',p',q',rfl⟩,transV f₁ (rightward _
      (paid hi a b (CutAudit.separated B.core (to_left o l') r')))⟩
  | @join A M B P Q a b left right =>
    obtain ⟨_,p,h⟩ := left l (CutHost.asymm ((CutHost.cotrans b.ordered Y).resolve_right r))
    obtain ⟨_,q,g⟩ := right (CutHost.asymm ((CutHost.cotrans a.ordered X).resolve_left l)) r
    refine ⟨_,.join p q (fun c => CutHost.asymm c c),?_⟩
    rintro _ ⟨c,d,u,v,rfl⟩ x y w j
    obtain ⟨s,t,i⟩ := A.core.left x w
    obtain ⟨a,b,f,r,o⟩ := Stair.exchange_credit t M
    obtain ⟨_,m,z⟩ := h _ u s b i r
    obtain ⟨_,n,e⟩ := g _ v a y f j
    have lt := both z e
    rw [exchange] at lt
    rw [split_cost]
    exact ⟨_,⟨_,_,m,n,rfl⟩,transV lt (both (transV (both (Stair.scale_gap hi o) (refl _))
      (asle (GaugeLedger.telescope _ _ _ _))) (refl _))⟩

theorem small_pump (hk : 0<k) (hm : 0<i) (h : lt x (unit (mulPos hk hm))) :
    ¬Sep k (atom 0) (pump i x) := by
  apply (Dust.affordable_zero hk).mp
  change (i*x.v)*k < 1*x.d
  rw [timesComm _ k,←slide,timesComm (k*i)]
  exact h

theorem sufficient (s : Stair.Boxed F X Y p q) (f : Sparse F X Y)
    (o : less X Y) (r : Rich F X Y) : Ready (ordinary F X Y) := by
  refine finite_test.mpr ⟨o,r,?_⟩
  intro k hk
  obtain ⟨a,l⟩ := X.left
  obtain ⟨b,u⟩ := Y.right
  have t := mulPos (positive 1) hk
  let i := (2*k*delta b a).toNat
  have hi := positive i
  have w := rightScale hi (show (1:Int)≤b.d*a.d from mulPos b.pos a.pos)
  rw [Int.one_mul,timesComm (b.d*a.d)] at w
  have low : ¬Sep (2*k) (atom 0) (area a b (unit hi)) :=
    GaugeLedger.small (x:=a) (y:=b) t hi (tri (Stair.next _) w) (by rw [ze];exact refl _)
  have j := mulPos (positive 1) (mulPos (positive 1) hi)
  obtain ⟨m,hm,h⟩ := damp j p q
  obtain ⟨n,g⟩ := f _ j _ (mulPos t hm)
  refine ⟨n,?_⟩
  intro P v
  have z (A : Point) : ¬less A A := fun e => CutHost.asymm e e
  obtain ⟨Q,d,c⟩ := invoice s hi j h rfl v (z X) (z Y)
  obtain ⟨b',a',f'⟩ := g X Y Q (z X) (z Y) d
  obtain ⟨v₁,p₁,w₁⟩ := c b' a' a b l u
  have hi' := add_small low (small_pump t hm f')
  rw [ze] at hi'
  exact ⟨_,p₁,TubePatch.larger w₁ ((Dust.affordable_zero hk).mpr hi')⟩

theorem packing_test :
    Ready (ordinary F X Y) ↔
      less X Y ∧ Rich F X Y ∧ (∃ p q, Stair.Boxed F X Y p q) ∧ Sparse F X Y := by
  constructor
  · intro h
    obtain ⟨o,r⟩ := available.mp h.1
    exact ⟨o,r,Directed.boxed h,necessary h⟩
  rintro ⟨o,r,⟨p,q,g⟩,f⟩
  exact sufficient g f o r

#print axioms split_cost
#print axioms paid
#print axioms damp
#print axioms invoice
#print axioms small_pump
#print axioms sufficient
#print axioms packing_test
end Scatter
end Survey
end Strip
end Secant
end Spike.Stack.Twin
