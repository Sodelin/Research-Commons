import NamedGraph
set_option autoImplicit false
namespace RateAudit
open ModulusZone RelationalTail SignedOrderCore PairArithmetic
open NamedGraph (Agree)

-- In a matched record x.v/x.d = true increment / positive width and
-- y.v/y.d = reported increment / positive reported width.
abbrev Pairs := Nat → Value → Value → Prop
def original (R : Pairs) : Family := fun i x => ∃ y, R i x y
def reported (R : Pairs) : Family := fun i y => ∃ x, R i x y

-- Equivalently |y.v*x.d - x.v*y.d| < x.d*y.d/k. No lower bound
-- on either width across records, relative comparability, or sampler.
def Residual (R : Pairs) := ∀ k : Int, 0<k → ∃ n : Nat,
  ∀ i x y, n≤i → R i x y → ¬Sep k x y ∧ ¬Sep k y x

variable {R : Pairs} {T : Family}

theorem criterion (s : Supply T) (h : Agree (original R) T) :
    Agree (reported R) T ↔ Residual R := by
  constructor
  · intro g k hk
    have p := mulPos (positive 1) hk
    obtain ⟨a,u⟩ := h.1 _ p
    obtain ⟨b,v⟩ := h.2 _ p
    obtain ⟨c,w⟩ := g.1 _ p
    obtain ⟨d,t⟩ := g.2 _ p
    let N := (a+b)+(c+d)
    have l : a+b≤N := Nat.le_add_right _ _
    have r : c+d≤N := Nat.le_add_left _ _
    have al := Nat.le_trans (Nat.le_add_right _ _) l
    have bl := Nat.le_trans (Nat.le_add_left _ _) l
    have cl := Nat.le_trans (Nat.le_add_right _ _) r
    have dl := Nat.le_trans (Nat.le_add_left _ _) r
    obtain ⟨z,hz⟩ := s N
    refine ⟨N,?_⟩
    intro i x y n e
    have hx : Late (original R) N x := ⟨i,n,y,e⟩
    have hy : Late (reported R) N y := ⟨i,n,x,e⟩
    exact ⟨fun bad => (split bad z).elim
      (v z x (lower_cutoff bl hz) (lower_cutoff bl hx))
      (w y z (lower_cutoff cl hy) (lower_cutoff cl hz)),
      fun bad => (split bad z).elim
      (t z y (lower_cutoff dl hz) (lower_cutoff dl hy))
      (u x z (lower_cutoff al hx) (lower_cutoff al hz))⟩
  · intro err
    constructor
    · intro k hk
      have p := mulPos (positive 1) hk
      obtain ⟨a,u⟩ := h.1 _ p
      obtain ⟨b,v⟩ := err _ p
      refine ⟨a+b,?_⟩
      rintro y z ⟨i,l,x,r⟩ hz bad
      exact (split bad x).elim
        (u x z ⟨i,Nat.le_trans (Nat.le_add_right _ _) l,y,r⟩ (lower_cutoff (Nat.le_add_right _ _) hz))
        (v i x y (Nat.le_trans (Nat.le_add_left _ _) l) r).1
    · intro k hk
      have p := mulPos (positive 1) hk
      obtain ⟨a,u⟩ := h.2 _ p
      obtain ⟨b,v⟩ := err _ p
      refine ⟨a+b,?_⟩
      rintro z y hz ⟨i,l,x,r⟩ bad
      exact (split bad x).elim
        (v i x y (Nat.le_trans (Nat.le_add_left _ _) l) r).2
        (u z x (lower_cutoff (Nat.le_add_right _ _) hz) ⟨i,Nat.le_trans (Nat.le_add_right _ _) l,y,r⟩)

theorem paired_supply : Supply (original R) ↔ Supply (reported R) := by
  constructor
  · intro s n
    obtain ⟨x,i,h,y,g⟩ := s n
    exact ⟨y,i,h,x,g⟩
  · intro s n
    obtain ⟨y,i,h,x,g⟩ := s n
    exact ⟨x,i,h,y,g⟩

theorem reported_name (s : Supply T) (a : Supply (original R))
    (h : Agree (original R) T) (r : Residual R) :
    Supply (reported R) ∧ Cauchy (reported R) := by
  have g := (criterion s h).mpr r
  exact ⟨paired_supply.mp a,(NamedGraph.trans s g ⟨g.2,g.1⟩).1⟩

-- Separate relative smallness is stronger than needed: equal proportional
-- changes cancel. Exact numerator alone does not repair a doubled width.
def unit : Value := ⟨1,1,positive 0⟩
def double : Value := ⟨2,2,positive 1⟩
def half : Value := ⟨1,2,positive 1⟩
def pair (y : Value) : Pairs := fun _ u v => u=unit ∧ v=y

theorem coupled : Residual (pair double) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro _ _ _ _ ⟨rfl,rfl⟩
  exact ⟨fun b => noLt (refl 2) (pos hk b),fun b => noLt (refl 2) (pos hk b)⟩

theorem width_matters : ¬Residual (pair half) := by
  intro h
  obtain ⟨n,p⟩ := h 2 (positive 1)
  exact (p n unit half (Nat.le_refl _) ⟨rfl,rfl⟩).2 (by unfold RelationalTail.Sep unit half;decide)

-- Every rational approximant of the width is strictly positive, yet its
-- completed cut is zero. This differs from positivity of the named width.
def zero : Value := ⟨0,1,positive 0⟩
def widths : Family := fun n x => x=⟨1,Int.ofNat (n+1),positive n⟩

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem widths_positive : Supply widths ∧ (∀ n x, widths n x → 0<x.v) :=
  ⟨fun n => ⟨_,n,Nat.le_refl _,rfl⟩,by rintro _ _ rfl;exact positive 0⟩

theorem not_positive_name : ¬Lower widths zero := by
  rintro ⟨k,hk,n,h⟩
  obtain ⟨j,rfl⟩ := oneRep hk
  let m := n+(j+1)
  have v := h _ ⟨m,Nat.le_add_right _ _,rfl⟩
  change 1*Int.ofNat (m+1) ≤ Int.ofNat (j+1)*(1*1-0*Int.ofNat (m+1)) at v
  rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
      timesComm _ 1,Int.one_mul] at v
  exact noLt v (castLe (Nat.succ_le_succ (Nat.le_add_left (j+1) n)))

theorem width_limit : Agree widths (NamedGraph.constant zero) := by
  constructor
  · intro k hk
    obtain ⟨j,rfl⟩ := oneRep hk
    refine ⟨j+1,?_⟩
    rintro _ _ ⟨m,p,rfl⟩ ⟨_,_,rfl⟩ v
    change 1*Int.ofNat (m+1) ≤ Int.ofNat (j+1)*(1*1-0*Int.ofNat (m+1)) at v
    rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
        timesComm _ 1,Int.one_mul] at v
    exact noLt v (castLe (Nat.succ_le_succ p))
  · intro k hk
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨m,_,rfl⟩ v
    have f := pos hk v
    change 1*1<0*Int.ofNat (m+1) at f
    rw [zeroTimes] at f
    exact (by decide : ¬(1:Int)*1<0) f

#print axioms paired_supply
#print axioms reported_name
#print axioms width_limit
#print axioms criterion
#print axioms coupled
#print axioms width_matters
#print axioms widths_positive
#print axioms not_positive_name
end RateAudit
