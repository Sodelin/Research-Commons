import CompactGuardAlias2115
import RawRowScale2115
set_option autoImplicit false
namespace CoefficientPole.AdaptiveReserve2115
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinWindow (gap)
open WindowBernsteinAlias (widthStock)
open CompactEagerFTC (compact check)
open CompactGuardAlias (ordinaryAliased)
open MasonGuardRational (read)
open AdjacentSplice (Same)
open AutoCompactFTC (upper)

structure Attempt (target : Row) where
  row : Row
  alias : ∀ x, Same (read row x) (read target x)
  m : Int
  pos : 0<m
  fuel : Nat

def Pass (p : Row) (a b : Value) (t : Attempt p) (neg : Bool) : Prop :=
  check t.row a b (if neg then -upper t.row a b else t.m)
    (if neg then -t.m else upper t.row a b) t.fuel = true

structure Receipt (p : Row) (a b : Value) (cs : List Value) where
  attempt : Attempt p
  negative : Bool
  accepted : Pass p a b attempt negative
  ftc : RawPointFTC.Ordinary p a b cs

def certify (p : Row) (a b : Value) (G : 0<gap a b) (cs : List Value)
    (t : Attempt p) (neg : Bool) (H : Pass p a b t neg) : Receipt p a b cs := by
  let w := widthStock (compact t.row) a b
  let k := BernsteinCeil.least w t.m
  have K : 0<k := BernsteinCeil.least_pos
    (WindowBernsteinAlias.positive (CompactEagerFTC.positive t.row) a b) t.pos
  have L : w≤k*t.m := (BernsteinCeil.least_iff t.pos).mp (Int.le_refl _)
  refine ⟨t,neg,H,?_⟩
  cases neg with
  | false => exact ordinaryAliased G K false L H t.alias cs
  | true => exact ordinaryAliased G K true (by change w≤k*(- -t.m); rw [Int.neg_neg]; exact L) H t.alias cs

def search (p : Row) (a b : Value) (G : 0<gap a b) (cs : List Value) :
    List (Attempt p) → Option (Receipt p a b cs)
  | [] => none
  | t::ts =>
    if h : check t.row a b t.m (upper t.row a b) t.fuel = true then
      some (certify p a b G cs t false h)
    else if h : check t.row a b (-upper t.row a b) (-t.m) t.fuel = true then
      some (certify p a b G cs t true h)
    else search p a b G cs ts

theorem exact_success (p : Row) (a b : Value) (G : 0<gap a b) (cs : List Value)
    (ts : List (Attempt p)) :
    (search p a b G cs ts).isSome = true ↔
      ∃ t ∈ ts, Pass p a b t false ∨ Pass p a b t true := by
  induction ts with
  | nil => simp [search]
  | cons t ts ih =>
    rw [search]
    by_cases H : check t.row a b t.m (upper t.row a b) t.fuel = true
    · rw [dif_pos H]
      exact ⟨fun _ => ⟨t,List.mem_cons_self,Or.inl H⟩,fun _ => rfl⟩
    · rw [dif_neg H]
      by_cases N : check t.row a b (-upper t.row a b) (-t.m) t.fuel = true
      · rw [dif_pos N]
        exact ⟨fun _ => ⟨t,List.mem_cons_self,Or.inr N⟩,fun _ => rfl⟩
      · rw [dif_neg N,ih]
        constructor
        · intro J
          obtain ⟨u,U,P⟩ := J
          exact ⟨u,List.mem_cons_of_mem t U,P⟩
        · intro J
          obtain ⟨u,U,P⟩ := J
          cases List.mem_cons.mp U with
          | inl E =>
            subst u
            exact (P.elim H N).elim
          | inr Q => exact ⟨u,Q,P⟩

def scaled (p : Row) (g : Int) (G : 0<g) (m : Int) (M : 0<m) (fuel : Nat) : Attempt p :=
  ⟨RawRowScale2115.scale g G p, RawRowScale2115.sameRead g G p, m, M, fuel⟩

open AutomaticCapAudit (miss a b)
def misses : Attempt miss := ⟨miss,fun _ => rfl,1,by decide,3⟩
def rescales : Attempt miss := scaled miss 2 (by decide) 1 (by decide) 3
theorem exactRegression :
    (search miss a b (by decide) [] [misses]).isSome = false ∧
    (search miss a b (by decide) [] [misses,rescales]).isSome = true := by decide
#eval (((search miss a b (by decide) [] [misses]).isSome),
       ((search miss a b (by decide) [] [misses,rescales]).isSome))
#print axioms exact_success
#print axioms certify
end CoefficientPole.AdaptiveReserve2115
