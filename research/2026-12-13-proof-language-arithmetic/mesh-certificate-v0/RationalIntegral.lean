import RationalQuadrature
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open MixedMesh (stage)
private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)


def estimate (a b : Value) (f : Form) (k : Int) :=
  quadrature a b (resolution a b f (2*k)).toNat f

theorem controls (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (g : Samples G a b f) (fi : resolution a b f (2*k) ≤ i)
    (r : Sum G i a b v) : Near (2*k) (estimate a b f k) v := by
  have ht := mulPos (positive 1) hk
  have w := recast (resolves ab h ht)
  exact independent ab h ht (full a b f) g (w.symm ▸ refl _) fi (run ab _ _) r

theorem sides (v : Value) (hk : 0<k) : Sep k (low v k hk) v ∧ Sep k v (high v k hk) := by
  dsimp only [RelationalTail.Sep,low,high]
  rw [subTimes,switch v.v k,←slide k v.v v.d,Int.sub_eq_add_neg,diff,
    comm (k*v.v*v.d),Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero,
    distributeLeft,comm (k*v.v*v.d),Int.sub_eq_add_neg,asc,inverse,Int.add_zero,
    timesComm v.d (k*v.d),slide]
  exact ⟨refl _,refl _⟩

theorem enclosure (ab : lt a b) (h : Safe a b f) (hk : 0<k)
    (g : Samples G a b f) :
    Bracket k hk (estimate a b f k) (ordinary G a b) := by
  let M := resolution a b f (2*k)
  have ht := mulPos (positive 1) hk
  have t : M ≤ stage M.toNat := by
    unfold stage
    rw [recast (show 0<M from resolves ab h ht)]
    exact weak (show M<M+1 from refl _)
  obtain ⟨l,u⟩ := sides (estimate a b f k) hk
  refine ⟨⟨2*k,ht,M.toNat,?_⟩,⟨2*k,ht,M.toNat,?_⟩⟩
  · rintro y ⟨j,hj,e⟩
    exact (RelationalTail.split l y).resolve_right (controls ab h hk g (tri t (stageLe hj)) e).2
  rintro y ⟨j,hj,e⟩
  exact (RelationalTail.split u y).resolve_left (controls ab h hk g (tri t (stageLe hj)) e).1

theorem whole (ab : lt a b) (h : verify a b s f = true) (hk : 0<k) :
    Bracket k hk (estimate a b f k) (ordinary (graph f) a b) ∧
    ∀ i, resolution a b f (2*k) ≤ i → ∀ v, Sum (graph f) i a b v →
      Near (2*k) (estimate a b f k) v :=
  ⟨enclosure ab (sound h) hk (full a b f),fun _ fi _ r => controls ab (sound h) hk (full a b f) fi r⟩
#print axioms estimate
#print axioms controls
#print axioms sides
#print axioms enclosure
#print axioms whole
end RationalProgram
