import MasonSuffixProfile1520
import MasonBasisProperties1450
set_option autoImplicit false
namespace CoefficientPole.MasonTerminalSlots
open MasonIndependentRoster (Row radical packet align)
open StockPowerInventory (Roster)
open MasonRosterSlot (specs label specs_peel drop_label compiler_specs radical_specs)
open StockRosterTrace (Aligned)
open MasonRosterDegrees (read degreeScan base_live)
open IntegerDegree (Degree)
open ListDegree (coefficients lastDegree last_exact)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open StockPolynomialContent (content)

structure Terminal (rows : List Row) where
  p : Row
  g : Row
  r : Row
  h : Row
  roster : Roster p g r h
  labels : specs roster = label 0 rows
  constant : Degree (coefficients p) 0

private theorem drop_shift {α : Type} (n : Nat) (xs : List α) :
    xs.drop (n+1) = xs.tail.drop n := by
  cases xs with
  | nil => cases n <;> rfl
  | cons x xs => rfl

def current_terminal {p z a b c d : Row} {n h : Nat} {rows : List Row}
    {U : StockDerivativeStrip.Trace p n z h} {T : Roster a b c d}
    (A : Aligned U T) (s : specs T = label 0 rows) :
    Terminal (rows.drop h) :=
  match A with
  | .stop (D:=D) (T:=T) r =>
    ⟨_,_,_,_,T,s,
      (MasonStripScale.same_degree r D (read T).original_exact).symm ▸ (read T).original_exact⟩
  | .hop (len:=k) (T:=T) r rest =>
    have next := (specs_peel T).trans ((congrArg MasonRosterSlot.tick s).trans (drop_label rows))
    (drop_shift k rows).symm ▸ current_terminal rest next

private theorem no_mass {a b n : Nat} (h : a*(n+1)+b=0) : a=0 ∧ b=0 := by
  have a0 : a*(n+1)=0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_right _ _)
  have b0 : b=0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_left _ _)
  have a' : a=0 := by
    by_cases z : a=0
    · exact z
    · exact False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero z) (Nat.zero_lt_succ n)) a0)
  exact ⟨a',b0⟩

theorem constant_slots {p g r h : Row} (T : Roster p g r h) (H : (read T).original=0) :
    ∀ x,x∈(specs T).map Prod.fst → lastDegree x=some 0 := by
  induction T with
  | nil => intro x E; cases E
  | cons f n F C T ih =>
    let D := degreeScan f (base_live F)
    have z : D.1*(n+1)+(read T).original=0 := H
    obtain ⟨e,z'⟩ := no_mass z
    intro x E
    cases E with
    | head => exact ((last_exact _ _).mpr D.2).trans (congrArg some e)
    | tail _ L => exact ih z' x L

private theorem unlabel (j : Nat) (rs : List Row) : (label j rs).map Prod.fst=rs := by
  induction rs generalizing j with
  | nil => rfl
  | cons f rs ih => exact congrArg (f::·) (ih (j+1))

theorem terminal_degree_zero {p z : Row} {n h : Nat} (T : StockDerivativeStrip.Trace p n z h)
    (B : MasonRawMultiplicityBasis.Basis p) :
    ∀ f,f∈B.rows.drop h → lastDegree f=some 0 := by
  let Z := current_terminal (align T B) (compiler_specs 0 B.squarefree B.pairwise)
  have e : (read Z.roster).original=0 :=
    Option.some.inj (((last_exact _ _).mpr (read Z.roster).original_exact).symm.trans
      ((last_exact _ _).mpr Z.constant))
  have K := constant_slots Z.roster e
  rw [Z.labels,unlabel] at K
  exact K

theorem compact_unit {p : Row} (A : Compact p) (h : lastDegree p=some 0) : p=[1] := by
  have e : A.degree=0 := Option.some.inj (((last_exact _ _).mpr A.exact).symm.trans h)
  have len : p.length=1 := A.tight.trans (congrArg (·+1) e)
  cases p with
  | nil => cases len
  | cons x xs =>
    cases xs with
    | nil =>
      have pos : 0<coefficients [x] 0 := e ▸ A.lead
      change 0<x at pos
      have p : Nat.gcd x.natAbs 0 = 1 := A.primitive
      rw [Nat.gcd_zero_right] at p
      obtain ⟨n,q⟩ := SignedOrderCore.oneRep pos
      have z := congrArg Int.natAbs q
      exact congrArg (fun v : Int=>[v]) (q.trans (congrArg Int.ofNat (z.symm.trans p)))
    | cons y ys => cases len

theorem terminal_units {p z : Row} {n h : Nat} (T : StockDerivativeStrip.Trace p n z h)
    (B : MasonRawMultiplicityBasis.Basis p) (S : Each Compact B.rows) :
    ∀ r,r∈B.rows.drop h → r=[1] := by
  have D := terminal_degree_zero T B
  have get : ∀ {rs : List Row},Each Compact rs → ∀ k r,r∈rs.drop k →
      lastDegree r=some 0 → r=[1] := by
    intro rs C
    induction C with
    | nil => intro k r e; cases k <;> cases e
    | cons h t ih =>
      intro k r e rd
      cases k with
      | zero =>
        cases e with
        | head => exact compact_unit h rd
        | tail _ e => exact ih 0 r e rd
      | succ k => exact ih k r e rd
  exact fun r e=>get S h r e (D r e)

#print axioms current_terminal
#print axioms constant_slots
#print axioms terminal_degree_zero
#print axioms compact_unit
#print axioms terminal_units
end CoefficientPole.MasonTerminalSlots
