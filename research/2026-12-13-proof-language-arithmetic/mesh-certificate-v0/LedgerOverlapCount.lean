import LedgerOverlapTranspose
import PrimeFinite
set_option autoImplicit false
namespace LedgerOverlapCount
open CoordinateStocks (Native)
open LedgerCrossLayoutCheck (rawMass)
open LedgerOverlapTranspose (ordered_pairs mass_swap)

structure PositivePair (p q : Native) where
  i : Nat
  j : Nat
  ilt : i<p.last
  jlt : j<q.last
  pos : 0<rawMass p q i j

private theorem rank_small {p q : Native} (u : PositivePair p q) :
    u.i+u.j<p.last+q.last-1 := by
  cases h : q.last with
  | zero => exact False.elim (Nat.not_lt_zero _ (h ▸ u.jlt))
  | succ m =>
    have j : u.j<m+1 := h ▸ u.jlt
    change u.i+u.j<p.last+m
    exact Nat.add_lt_add_of_lt_of_le u.ilt (Nat.le_of_lt_succ j)

/-- Each positive crossing takes its actual diagonal rank. -/
def rank {p q : Native} (u : PositivePair p q) : Fin (p.last+q.last-1) :=
  ⟨u.i+u.j,rank_small u⟩

private theorem row_le {p q : Native} (u v : PositivePair p q) (h : u.i<v.i) :
    u.j≤v.j := ordered_pairs h v.ilt u.jlt u.pos v.pos

private theorem count_inj {a b c : Nat} (h : a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem rank_injective {p q : Native} (u v : PositivePair p q) (h : rank u=rank v) : u=v := by
  have e : u.i+u.j=v.i+v.j := congrArg Fin.val h
  have r : u.i=v.i := by
    cases Nat.lt_trichotomy u.i v.i with
    | inl t =>
      exact False.elim (Nat.lt_irrefl _ (e ▸ Nat.add_lt_add_of_lt_of_le t (row_le u v t)))
    | inr t =>
      cases t with
      | inl z => exact z
      | inr z =>
        exact False.elim (Nat.lt_irrefl _ (e.symm ▸ Nat.add_lt_add_of_lt_of_le z (row_le v u z)))
  have q' := count_inj ((congrArg (fun k=>k+u.j) r.symm).trans e)
  cases u
  cases v
  dsimp only at r q'
  cases r
  cases q'
  rfl

/-- Any finite enumeration of distinct actual crossings has at most
    n+m−1 entries. Empty meshes need no special positive-size premise. -/
theorem cardinal_bound {p q : Native} {k : Nat} (e : Fin k → PositivePair p q)
    (different : ∀ i j, e i=e j → i=j) : k≤p.last+q.last-1 := by
  let n := p.last+q.last-1
  by_cases h : k≤n
  · exact h
  have hk : n<k := Nat.lt_of_not_ge h
  let f := fun i : Nat => if t : i<k then (rank (e ⟨i,t⟩)).val else 0
  have small (i : Nat) (hi : i≤n) : f i<n := by
    have t := Nat.lt_of_le_of_lt hi hk
    dsimp only [f]
    rw [dif_pos t]
    exact (rank (e ⟨i,t⟩)).isLt
  obtain ⟨i,j,ij,jn,same⟩ := FreeProofAction.PrimeOrbit.pigeon n f small
  have ai : i<k := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_lt ij) jn) hk
  have aj : j<k := Nat.lt_of_le_of_lt jn hk
  dsimp only [f] at same
  rw [dif_pos ai,dif_pos aj] at same
  have z := different _ _ (rank_injective _ _ (Fin.ext same))
  have ee : i=j := congrArg Fin.val z
  exact False.elim (Nat.lt_irrefl _ (ee ▸ ij))

namespace Sharp
def part (a : Int) (lo : (0:Int)≤a) (hi : a≤4) : Native :=
  ⟨1,SignedOrderCore.positive 0,2,fun i=>if i=0 then 0 else if i=1 then a else 4,
    fun i h=>by
      change i<2 at h
      cases i with
      | zero => exact lo
      | succ i =>
        cases i with
        | zero => exact hi
        | succ i => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))⟩

def p := part 2 (by decide) (by decide)
def q := part 1 (by decide) (by decide)

def three (i : Fin 3) : PositivePair p q :=
  if i.val=0 then ⟨0,0,by decide,by decide,by decide⟩
  else if i.val=1 then ⟨0,1,by decide,by decide,by decide⟩
  else ⟨1,1,by decide,by decide,by decide⟩

theorem rank_three (i : Fin 3) : rank (three i)=i := by
  have h := i.isLt
  cases i with
  | mk n hn =>
    change n<3 at h
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

theorem attained :
    (∀ i j, three i=three j → i=j) ∧ p.last+q.last-1=3 :=
  ⟨fun i j h=>(rank_three i).symm.trans ((congrArg rank h).trans (rank_three j)),rfl⟩

#print axioms attained
end Sharp

#print axioms rank
#print axioms rank_injective
#print axioms cardinal_bound
end LedgerOverlapCount
