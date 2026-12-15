import LedgerGaugeLimit
import QuotientNamedCut
import MetricChart
import JoinAudit
set_option autoImplicit false
namespace LedgerGaugeReadout
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy Lower Upper Sep split)
open MovingWindow (Near)
open NamedGraph (Agree constant)
open LedgerGaugeLimit (Observed observed_bounds)
open SignedOrderCore PairArithmetic
open JoinAudit (zero)

def readings (W : Int) : Family :=
  fun n x => Observed x.d x.v W (Int.ofNat (n+1))

private theorem castMono {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem strictWeak {a b c : Int} (u : a<b) (v : b≤c) : a<c := by
  by_cases h : a<c
  · exact h
  exact False.elim (noLt (tri v (order h)) u)

private theorem fresh (B : Int) : ∃ n : Nat, B<Int.ofNat (n+1) := by
  by_cases p : 0<B
  · obtain ⟨n,e⟩ := oneRep p
    refine ⟨n+1,?_⟩
    rw [e]
    change Int.NonNeg (Int.ofNat (n+2)-Int.ofNat (n+2))
    rw [diag]
    exact Int.NonNeg.mk 0
  exact ⟨0,weakStrict (order p) (positive 0)⟩

private theorem one (x : Int) : x*1=x := (timesComm _ _).trans (Int.one_mul _)
private theorem negGap (x : Int) : 0-x= -x := by
  rw [Int.sub_eq_add_neg,comm 0,Int.add_zero]

private theorem noLarge {B j k d x : Int} (hk : 0<k) (dp : 0<d) (jp : 0<j)
    (budget : j*x≤B*d) (depth : k*B<j) (proposed : d≤k*x) : False := by
  have u := scale hk budget
  rw [switch k j,←slide k B] at u
  have dl := ltScale dp depth
  rw [timesComm d (k*B),timesComm d j] at dl
  exact noLt (scale jp proposed) (weakStrict u dl)

theorem near_cutoff {W k : Int} (hk : 0<k) :
    ∃ n, ∀ x, Late (readings W) n x → Near k zero x := by
  obtain ⟨n,dep⟩ := fresh (k*(2*W))
  refine ⟨n,?_⟩
  rintro x ⟨i,ni,t⟩
  have d : k*(2*W)<Int.ofNat (i+1) :=
    strictWeak dep (castMono (Nat.succ_le_succ ni))
  have ⟨a,b⟩ := observed_bounds x.pos t
  rw [←slide 2 W] at a b
  constructor
  · intro p
    change 1*x.d≤k*(x.v*1-0*x.d) at p
    rw [Int.one_mul,one,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at p
    exact noLarge hk x.pos (positive i) a d p
  intro p
  change x.d*1≤k*(0*x.d-x.v*1) at p
  rw [one,one,zeroTimes,negGap] at p
  exact noLarge hk x.pos (positive i) b d p

private theorem fixed (x : Value) : Supply (constant x) :=
  fun i => ⟨x,i,Nat.le_refl _,rfl⟩

theorem agree_zero (W : Int) : Agree (readings W) (constant zero) := by
  constructor <;> intro k hk <;> obtain ⟨n,h⟩ := near_cutoff (W:=W) hk <;> refine ⟨n,?_⟩
  · rintro x y u ⟨_,_,e⟩
    change y=zero at e
    subst y
    exact (h x u).1
  rintro x y ⟨_,_,e⟩ u
  change x=zero at e
  subst x
  exact (h y u).2

theorem cauchy (W : Int) : Cauchy (readings W) := by
  intro k hk
  obtain ⟨n,h⟩ := near_cutoff (W:=W) (mulPos (positive 1) hk)
  exact ⟨n,fun x y u v s => (split s zero).elim (h y v).2 (h x u).1⟩

theorem zero_cut {W : Int} (s : Supply (readings W)) (p : Value) :
    (Lower (readings W) p ↔ Lower (constant zero) p) ∧
    (Upper (readings W) p ↔ Upper (constant zero) p) :=
  QuotientNamedCut.same_cuts s (fixed zero) (agree_zero W) p

#print axioms near_cutoff
#print axioms agree_zero
#print axioms cauchy
#print axioms zero_cut
end LedgerGaugeReadout
