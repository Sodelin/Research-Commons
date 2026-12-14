import GaugeLedger
set_option autoImplicit false
namespace GaugeLedger
open ModulusZone (Value)
open RelationalTail (Family Late Supply Below Sep lower_cutoff Cauchy)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open AdjacentSplice (delta)
open EndpointMotion (add)
open ReverseLocal (atPoint)
open NamedGraph (constant Agree)
open GaugeWindow (increment)
variable {a b x y z l u : Value} {j k : Int} {F : Family}
variable {P : Value → Family} {D : (Value → Prop) → (Value → Prop) → Family → Prop}

-- Any rational reading between the actual ledger bounds, including
-- either endpoint. Precision is certified by ledger width, not by mesh.
def readings (P : Value → Family)
    (D : (Value → Prop) → (Value → Prop) → Family → Prop) (a b : Value) : Family :=
  fun n z => ∃ j k l u, 0<j ∧ 0<k ∧ Ledger P D a b j k a b l u ∧
    ¬Sep (Int.ofNat n+1) l u ∧ le l z ∧ le z u

theorem every (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : CompletedGauge.Derivative P D a b) (s : EndpointTest.Supplied P a b) (n : Nat) :
    ∃ l u, readings P D a b n l ∧ readings P D a b n u := by
  let q := (Int.ofNat n+1)*delta b a
  have j : 0<q+1 := by
    have e := orderJoin ab (refl (-(a.v*b.d)))
    rw [inverse] at e
    have w := scale (positive n) e
    rw [Int.mul_zero] at w
    exact weakStrict w (show q<q+1 from refl _)
  have p : q<(q+1)*(b.d*a.d) := by
    have r := scale j (show 1≤b.d*a.d from mulPos b.pos a.pos)
    rw [timesComm _ 1,Int.one_mul] at r
    exact r
  obtain ⟨l,u,d⟩ := realize ab bar h s j (positive n)
  obtain ⟨_,_,i,o⟩ := bracket d s j
  have e := small (positive n) j p o
  exact ⟨l,u,⟨_,_,l,u,j,positive n,d,e,refl _,i⟩,⟨_,_,l,u,j,positive n,d,e,i,refl _⟩⟩

private theorem castLe {i m : Nat} (h : i≤m) : Int.ofNat i≤Int.ofNat m := by
  have p : Int.ofNat i+Int.ofNat (m-i)=Int.ofNat m := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat m-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

-- Each individual ledger can use its own cutoff for the intermediate
-- comparison. One common cutoff suffices for all final comparisons.
theorem agree (s : EndpointTest.Supplied P a b) (sf : Supply (increment P a b))
    (cf : Cauchy (increment P a b)) :
    Agree (readings P D a b) (increment P a b) := by
  have close (k : Int) (hk : 0<k) : ∃ i, ∀ z y,
      Late (readings P D a b) i z → Late (increment P a b) i y →
      ¬Sep k z y ∧ ¬Sep k y z := by
    have p := mulPos (positive 1) hk
    have q := mulPos (positive 1) p
    obtain ⟨n,e⟩ := oneRep q
    obtain ⟨m,f⟩ := cf _ p
    refine ⟨n+m,?_⟩
    rintro z y ⟨w,iw,j,t,l,u,hj,_,d,narrow,lz,zu⟩ hy
    have yw := lower_cutoff (Nat.le_add_left _ _) hy
    have big : 2*(2*k)≤Int.ofNat w+1 := by
      change 2*(2*k)=Int.ofNat (n+1) at e
      rw [e]
      exact castLe (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) iw))
    have small' : ¬Sep (2*(2*k)) l u := fun b' =>
      narrow (tri b' (rightScale ((gap _ _).mp (RelationalTail.pos q b')) big))
    obtain ⟨left,right,_⟩ := bracket d s hj
    obtain ⟨r,g⟩ := left _ q
    obtain ⟨v,h⟩ := right _ q
    obtain ⟨x,hx⟩ := sf (m+(r+v))
    have xm := lower_cutoff (Nat.le_add_right _ _) hx
    have xr := lower_cutoff (Nat.le_add_left _ _) hx
    constructor
    · intro bad
      have zx := (RelationalTail.split bad x).resolve_right (f y x yw xm)
      have ux := (RelationalTail.split zx u).resolve_left (fun b' => small' (CutMesh.left q lz b'))
      exact h x u (lower_cutoff (Nat.le_add_left _ _) xr) ⟨v,Nat.le_refl _,rfl⟩ ux
    intro bad
    have xz := (RelationalTail.split bad x).resolve_left (f x y xm yw)
    have xl := (RelationalTail.split xz l).resolve_right (fun b' => small' (CutMesh.right q zu b'))
    exact g l x ⟨r,Nat.le_refl _,rfl⟩ (lower_cutoff (Nat.le_add_right _ _) xr) xl
  constructor
  · intro k p
    obtain ⟨n,f⟩ := close k p
    exact ⟨n,fun _ _ x y => (f _ _ x y).2⟩
  intro k p
  obtain ⟨n,f⟩ := close k p
  exact ⟨n,fun _ _ x y => (f _ _ y x).1⟩

#print axioms every
#print axioms agree

theorem convergence (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : CompletedGauge.Derivative P D a b) (s : EndpointTest.Supplied P a b) :
    Supply (readings P D a b) ∧ Cauchy (readings P D a b) ∧
    Agree (readings P D a b) (increment P a b) ∧
    ∀ p, (RelationalTail.Lower (readings P D a b) p ↔ RelationalTail.Lower (increment P a b) p) ∧
      (RelationalTail.Upper (readings P D a b) p ↔ RelationalTail.Upper (increment P a b) p) := by
  have sr : Supply (readings P D a b) := by
    intro i
    obtain ⟨l,_,f,_⟩ := every ab bar h s i
    exact ⟨l,i,Nat.le_refl _,f⟩
  have sf := PrimitiveIncrement.supply (s b ab (refl _)) (s a (refl _) ab)
  have c := PrimitiveIncrement.below (CompletedGauge.coherent h ab (refl _))
    (CompletedGauge.coherent h (refl _) ab)
  have e := agree (D:=D) s sf c
  exact ⟨sr,WeakAnchored.through sf e.1 e.2,e,FixedSorted.both sr sf e⟩

#print axioms convergence
end GaugeLedger
