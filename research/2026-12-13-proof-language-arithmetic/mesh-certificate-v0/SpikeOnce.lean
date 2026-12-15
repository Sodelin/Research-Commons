import SpikeMonotone
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair

-- Extensional single-valuedness at equal tags is additional to Rising.
def Unique (F : Data) (C D : Point) :=
  ∀ T U A B, Tagged C T D → Tagged C U D → F T A → F U B →
    CutHost.Same T U → CutHost.Same A B

def WeakRise (F : Data) (C D : Point) :=
  ∀ T U A B, Tagged C T D → Tagged C U D → F T A → F U B → (¬less U T) → ¬less B A

theorem weak_order (g : Rising F C D) (h : Unique F C D) : WeakRise F C D := by
  intro T U A B t u a b z w
  have n : ¬less T U := fun p => g T U A B t u a b p w
  have e := h T U A B t u a b (CutHost.tight n z)
  obtain ⟨p,v,y⟩ := w
  exact B.core.apart _ ((e p).1.mp y) v

theorem pass (h : ¬less B A) (w : A.L p) : B.L p := by
  obtain ⟨s,i,j⟩ := A.core.left _ w
  exact (B.core.locate _ _ i).resolve_right (fun k => h ⟨s,k,j⟩)

-- Endpoint availability now supplies strict exterior bounds for free.
theorem brackets (g : WeakRise F X Y) (o : less X Y) (x : F X A) (y : F Y B) :
    ∃ l u, Boxed F X Y l u := by
  have a : Tagged X X Y := ⟨fun _ f => f,fun _ f => to_right o f⟩
  have b : Tagged X Y Y := ⟨fun _ f => to_left o f,fun _ f => f⟩
  obtain ⟨l,p⟩ := A.left
  obtain ⟨u,q⟩ := B.right
  refine ⟨l,u,?_⟩
  intro T V t v
  have lo := g X T A V a t x v (fun e => let ⟨z,tz,xz⟩ := e; T.core.apart z (t.1 z xz) tz)
  have hi := g T Y V B t b v y (fun e => let ⟨z,yz,tz⟩ := e; T.core.apart z tz (t.2 z yz))
  obtain ⟨z,i,j⟩ := B.core.right _ q
  exact ⟨pass lo p,(V.core.locate _ _ i).resolve_left (fun e => hi ⟨_,j,e⟩)⟩

def Floor (F : Data) (C D X : Point) (p : Value) :=
  ∀ T A, Tagged C T D → F T A → (∀ v, X.L v → T.L v) → A.L p

variable {P : Value → Prop}
theorem one_credit (g : WeakRise F C D) (b : Boxed F C D l u)
    (hk : 0<k) (h : Tariff F k X Y P)
    (x : Tagged C X D) (y : Tagged C Y D) (f : Floor F C D X p) :
    ∃ t d, Floor F C D Y t ∧ le t u ∧ P d ∧ le d (area p t (unit hk)) := by
  induction h generalizing p with
  | @leaf X Y T A V B o a t i z j e =>
    obtain ⟨s,d,c,m,v⟩ := spend hk a e (f T A (contains x y t) i t.1) (atom 0)
    rw [symV p (atom 0),ze,ze] at v
    refine ⟨s,d,?_,weak (CutAudit.separated B.core c (b V B (contains x y z) j).2),m,v⟩
    intro W H w k n
    exact pass (g V W B H (contains x y z) w j k
      (fun r => let ⟨p,q,t⟩ := r; Y.core.apart _ (by
        obtain ⟨s,a,b⟩ := V.core.left p t
        exact (Y.core.locate _ _ a).resolve_right (fun u => V.core.apart _ b (z.2 _ u)))
        (by
          obtain ⟨s,a,b⟩ := W.core.right p q
          exact (Y.core.locate _ _ a).resolve_left (fun u => W.core.apart _ (n _ u) b)))) c
  | @join X M Y L R a v i j =>
    have mid : Tagged C M D := ⟨fun _ h => to_left (spans a) (x.1 _ h),
        fun _ h => to_right (spans v) (y.2 _ h)⟩
    obtain ⟨s,d,h,_,r,e⟩ := i x mid f
    obtain ⟨t,w,l,z,m,n⟩ := j mid y h
    exact ⟨t,add d w,l,z,⟨d,w,r,m,rfl⟩,transV (both e n)
      (asle (GaugeLedger.telescope _ _ _ _))⟩

theorem once (g : WeakRise F X Y) (b : Boxed F X Y l u)
    (hk : 0<k) (h : Tariff F k X Y P) :
    ∃ d, P d ∧ le d (area l u (unit hk)) := by
  have o := spans h
  have x : Tagged X X Y := ⟨fun _ f => f,fun _ f => to_right o f⟩
  have y : Tagged X Y Y := ⟨fun _ f => to_left o f,fun _ f => f⟩
  have f : Floor F X Y X l := fun T A t a _ => (b T A t a).1
  obtain ⟨t,d,_,p,z,h⟩ := one_credit g b hk h x y f
  exact ⟨d,z,transV h (scale_gap hk (rank (refl _) p))⟩

theorem endpoint (g : WeakRise F X Y) (o : less X Y) (s : Rich F X Y)
    (x : F X A) (y : F Y B) : Ready (ordinary F X Y) := by
  obtain ⟨_,_,b⟩ := brackets g o x y
  have r : Rising F X Y := fun _ _ _ _ t u a b e => g _ _ _ _ t u a b (CutHost.asymm e)
  exact (monotone_iff r b).mpr ⟨o,s⟩

-- A usable one-channel threshold: k(u-l) < n+1.
theorem once_at (g : WeakRise F X Y) (b : Boxed F X Y l u)
    (hk : 0<k) (h : k*delta u l < (u.d*l.d)*stage n) :
    Cheap F X Y hk n := by
  intro P t
  obtain ⟨d,p,z⟩ := once g b (positive n) t
  refine ⟨d,p,TubePatch.larger z ?_⟩
  dsimp only [lt,area,unit]
  rw [timesComm _ 1,Int.one_mul,Int.one_mul,timesComm _ k]
  exact h

#print axioms once_at
#print axioms weak_order
#print axioms pass
#print axioms brackets
#print axioms one_credit
#print axioms once
#print axioms endpoint
end Stair
end Twin
end Spike.Stack
