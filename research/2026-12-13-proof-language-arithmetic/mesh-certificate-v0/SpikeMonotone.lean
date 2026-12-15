import SpikeCredit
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

-- Ascending on distinct inputs only. Multiple ordinates at a jump,
-- or different names of that input, need not be identified.
def Rising (F : Data) (C D : Point) :=
  ∀ T U A B, Tagged C T D → Tagged C U D → F T A → F U B → less T U → ¬less B A

def Boxed (F : Data) (C D : Point) (l u : Value) :=
  ∀ T A, Tagged C T D → F T A → A.L l ∧ A.U u

-- p pays for any tag on or after X. q pays only strictly after X.
-- A newly earned credit is held back one cell to allow for a jump.
def Credit (F : Data) (C D X : Point) (u p q : Value) :=
  le p u ∧ le q u ∧ ∀ T A, Tagged C T D → F T A →
    ((∀ v, X.L v → T.L v) → A.L p) ∧ (less X T → A.L q)

theorem contains (l : Tagged C X D) (r : Tagged C Y D) (t : Tagged X T Y) :
    Tagged C T D := ⟨fun _ a => t.1 _ (l.1 _ a),fun _ b => t.2 _ (r.2 _ b)⟩

theorem advance (g : Rising F C D) (o : less X Y)
    (l : Tagged C X D) (r : Tagged C Y D)
    (f : Credit F C D X u p q)
    (z : Tagged X Z Y) (b : F Z B) (v : B.U u) (w : B.L t) :
    Credit F C D Y u q t := by
  refine ⟨f.2.1,weak (CutAudit.separated B.core w v),?_⟩
  intro T A h a
  constructor
  · intro d
    obtain ⟨m,xm,ym⟩ := o
    exact (f.2.2 T A h a).2 ⟨m,xm,d m ym⟩
  rintro ⟨m,y,t'⟩
  have e := g Z T B A (contains l r z) h b a ⟨m,z.2 m y,t'⟩
  obtain ⟨s,i,j⟩ := B.core.left _ w
  exact (A.core.locate _ _ i).resolve_right (fun k => e ⟨s,k,j⟩)

variable {P : Value → Prop}

theorem spans (f : Tariff F k X Y P) : less X Y := by
  induction f with
  | leaf o => exact o
  | join _ _ a b => exact CutHost.trans a b

theorem roll (g : Rising F C D) (b : Boxed F C D l u)
    (hk : 0<k) (h : Tariff F k X Y P)
    (x : Tagged C X D) (y : Tagged C Y D) (f : Credit F C D X u p q) :
    ∃ r t d, Credit F C D Y u r t ∧ P d ∧
      le d (area (add p q) (add r t) (unit hk)) := by
  induction h generalizing p q with
  | @leaf X Y T A V B o a t i z j e =>
    obtain ⟨s,d,c,m,v⟩ := spend hk a e ((f.2.2 T A (contains x y t) i).1 t.1) q
    exact ⟨q,s,d,advance g o x y f z j (b V B (contains x y z) j).2 c,m,v⟩
  | @join X M Y L R a v i j =>
    have mid : Tagged C M D := ⟨fun _ h => to_left (spans a) (x.1 _ h),
        fun _ h => to_right (spans v) (y.2 _ h)⟩
    obtain ⟨s,t,d,h,r,e⟩ := i x mid f
    obtain ⟨u,w,z,l,m,n⟩ := j mid y h
    exact ⟨u,w,add d z,l,⟨d,z,r,m,rfl⟩,transV (both e n)
      (asle (GaugeLedger.telescope _ _ _ _))⟩

theorem range_bound (g : Rising F X Y) (b : Boxed F X Y l u)
    (hk : 0<k) (h : Tariff F k X Y P) :
    ∃ d, P d ∧ le d (area (add l l) (add u u) (unit hk)) := by
  have o := spans h
  have x : Tagged X X Y := ⟨fun _ f => f,fun _ f => to_right o f⟩
  have y : Tagged X Y Y := ⟨fun _ f => to_left o f,fun _ f => f⟩
  have lu : le l u := by
    clear x y
    induction h with
    | @leaf X Y T A V B _ _ t i _ _ _ =>
      exact weak (CutAudit.separated A.core (b T A t i).1 (b T A t i).2)
    | join a c i _ =>
      exact i (fun T U A B t v f e => g T U A B (grow_left t (spans c))
        (grow_left v (spans c)) f e)
        (fun T A t f => b T A (grow_left t (spans c)) f) (spans a)
  have init : Credit F X Y X u l l := ⟨lu,lu,fun T A t a =>
    ⟨fun _ => (b T A t a).1,fun _ => (b T A t a).1⟩⟩
  obtain ⟨r,s,d,m,p,e⟩ := roll g b hk h x y init
  exact ⟨d,p,transV e (scale_gap hk (rank (refl _) (both m.1 m.2.1)))⟩

-- A sufficient test on a proposed positive mesh stage m is
-- k * 2(u-l) < m, expressed here without division or normalization.
def Fits (l u : Value) (k m : Int) :=
  k*delta (add u u) (add l l) < ((add u u).d*(add l l).d)*m

theorem low (hk : 0<k) (hm : 0<m) (e : Fits l u k m) :
    lt (area (add l l) (add u u) (unit hm)) (unit hk) := by
  dsimp only [lt,area,unit]
  rw [timesComm _ 1,Int.one_mul,Int.one_mul,timesComm _ k]
  exact e

def cutoff (l u : Value) (k : Int) : Nat :=
  (k*delta (add u u) (add l l)).toNat

theorem next (j : Int) : j < stage j.toNat := by
  cases j with
  | ofNat n => exact refl _
  | negSucc n => exact weakStrict (order (fun h => by obtain ⟨_,e⟩ := oneRep h; cases e)) (positive _)

theorem fits (l u : Value) (k : Int) :
    Fits l u k (stage (cutoff l u k)) := by
  have h := rightScale (positive (cutoff l u k))
    (show (1:Int) ≤ (add u u).d*(add l l).d from mulPos (add u u).pos (add l l).pos)
  rw [Int.one_mul] at h
  exact tri (next _) h

theorem cheap (g : Rising F X Y) (b : Boxed F X Y l u)
    (hk : 0<k) (e : Fits l u k (stage n)) : Cheap F X Y hk n := by
  intro P t
  obtain ⟨d,p,z⟩ := range_bound g b (positive n) t
  exact ⟨d,p,TubePatch.larger z (low hk (positive n) e)⟩

theorem monotone_iff (g : Rising F X Y) (b : Boxed F X Y l u) :
    Ready (ordinary F X Y) ↔ less X Y ∧ Rich F X Y := by
  constructor
  · exact fun h => available.mp h.1
  rintro ⟨o,s⟩
  exact finite_test.mpr ⟨o,s,fun k hk => ⟨cutoff l u k,cheap g b hk (fits _ _ _)⟩⟩

#print axioms contains
#print axioms advance
#print axioms spans
#print axioms roll
#print axioms range_bound
#print axioms low
#print axioms next
#print axioms fits
#print axioms cheap
#print axioms monotone_iff
end Stair
end Twin
end Spike.Stack
