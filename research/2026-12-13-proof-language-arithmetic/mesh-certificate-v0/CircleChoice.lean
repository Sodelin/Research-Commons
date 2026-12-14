import CircleInverse
import CleanCut
import CutHost
set_option autoImplicit false
namespace CircleChoice
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Family Late Supply Cauchy Lower Upper)
open CircleChart (Vertex UnitVertex)
open MovingWindow (atom Near)
open MixedMesh (stage)
open CutHost (Point)
variable {x y : Value} {k : Int} {n m : Nat} {s : Nat → Value}

-- The disjoint-search form of LLPO. No selector is supplied.
def LLPO := ∀ P Q : Nat → Prop, (∀ n, Decidable (P n)) → (∀ n, Decidable (Q n)) →
  (∀ i j, P i → Q j → False) → (∀ i, ¬P i) ∨ (∀ j, ¬Q j)

def Fast (s : Nat → Value) := ∀ n m, n≤m → Near (2*stage n) (s n) (s m)
def samples (s : Nat → Value) : Family := fun n x => x=s n

private theorem stageLe (h : n≤m) : stage n ≤ stage m := by
  have r : Int.ofNat n+Int.ofNat (m-n)=Int.ofNat m := congrArg Int.ofNat (cut h)
  have g : Int.ofNat n ≤ Int.ofNat m := by
    change Int.NonNeg (Int.ofNat m-Int.ofNat n)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem promote {i : Int} (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

theorem supply (s : Nat → Value) : Supply (samples s) :=
  fun n => ⟨s n,n,Nat.le_refl _,rfl⟩

theorem cauchy (f : Fast s) : Cauchy (samples s) := by
  intro k hk
  obtain ⟨n,rfl⟩ := oneRep hk
  refine ⟨n,?_⟩
  rintro x y ⟨i,a,r⟩ ⟨j,b,t⟩ h
  change x=s i at r
  change y=s j at t
  subst x y
  exact (RelationalTail.split h (s n)).elim (f n j b).2 (f n i a).1

def limit (s : Nat → Value) (f : Fast s) : Point :=
  CutHost.value (CleanCut.cut (supply s) (cauchy f))

theorem positive (f : Fast s) (x : Value) :
    (limit s f).L x ↔ ∃ n, Sep (stage n) x (s n) := by
  constructor
  · rintro ⟨k,hk,m,u⟩
    obtain ⟨i,rfl⟩ := oneRep hk
    exact ⟨i+m,promote (SignedOrderCore.positive i) (stageLe (Nat.le_add_right i m))
      (u (s (i+m)) ⟨_,Nat.le_add_left m i,rfl⟩)⟩
  rintro ⟨i,h⟩
  refine ⟨_,mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive i),i,?_⟩
  rintro y ⟨j,e,t⟩
  change y=s j at t
  subst y
  exact (RelationalTail.split h (s j)).resolve_right (f i j e).2

theorem negative (f : Fast s) (x : Value) :
    (limit s f).U x ↔ ∃ n, Sep (stage n) (s n) x := by
  constructor
  · rintro ⟨k,hk,m,u⟩
    obtain ⟨i,rfl⟩ := oneRep hk
    exact ⟨i+m,promote (SignedOrderCore.positive i) (stageLe (Nat.le_add_right i m))
      (u (s (i+m)) ⟨_,Nat.le_add_left m i,rfl⟩)⟩
  rintro ⟨i,h⟩
  refine ⟨_,mulPos (SignedOrderCore.positive 1) (SignedOrderCore.positive i),i,?_⟩
  rintro y ⟨j,e,t⟩
  change y=s j at t
  subst y
  exact (RelationalTail.split h (s j)).resolve_left (f i j e).1

def Side (z : Point) (b : Bool) := if b then ¬z.U (atom 0) else ¬z.L (atom 0)

theorem branch (h : LLPO) (f : Fast s) : ∃ b, Side (limit s f) b := by
  let P := fun n => Sep (stage n) (s n) (atom 0)
  let Q := fun n => Sep (stage n) (atom 0) (s n)
  have d : ∀ n, Decidable (P n) := by intro n; unfold P RelationalTail.Sep; infer_instance
  have e : ∀ n, Decidable (Q n) := by intro n; unfold Q RelationalTail.Sep; infer_instance
  have g : ∀ i j, P i → Q j → False := fun i j p q =>
    (limit s f).core.apart _ ((positive f _).mpr ⟨j,q⟩) ((negative f _).mpr ⟨i,p⟩)
  rcases h P Q d e g with u|v
  · refine ⟨true,?_⟩
    intro a
    obtain ⟨i,t⟩ := (negative f _).mp a
    exact u i t
  refine ⟨false,?_⟩
  intro a
  obtain ⟨i,t⟩ := (positive f _).mp a
  exact v i t

def first (v : Vertex) : Value := ⟨v.num.1,v.den,v.pos⟩
def second (v : Vertex) : Value := ⟨v.num.2,v.den,v.pos⟩

structure Input where
  v : Nat → Vertex
  unit : ∀ n, UnitVertex (v n)
  fx : Fast (fun n => first (v n))
  fy : Fast (fun n => second (v n))

def Input.horizontal (c : Input) := limit _ c.fx
def Input.vertical (c : Input) := limit _ c.fy

-- True denotes the weakly positive side. The axes are allowed on either side.
def Quadrants := ∀ c : Input, ∃ a b, Side c.horizontal a ∧ Side c.vertical b

theorem sufficient (h : LLPO) : Quadrants := by
  intro c
  obtain ⟨a,p⟩ := branch h c.fx
  obtain ⟨b,q⟩ := branch h c.fy
  exact ⟨a,b,p,q⟩

#print axioms supply
#print axioms cauchy
#print axioms positive
#print axioms negative
#print axioms branch
#print axioms sufficient
end CircleChoice
