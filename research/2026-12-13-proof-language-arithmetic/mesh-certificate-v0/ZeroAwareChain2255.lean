import RootChainFromCuts2250
set_option autoImplicit false
namespace CoefficientPole.ZeroAwareChain2255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open DirectMonotoneCell2245 (Monotone direct)
open NamedRootPanel2235 (Panel stock)
open NamedRootUniquenessInterface2225 (Isolated)
open RootChainFromCuts2250 (CellCheck)
open WindowSlope (le)
open CutAudit (lt)

instance (a b : Value) : Decidable (lt a b) := by unfold lt; infer_instance

inductive Chain (p : Row) : Value → Value → Type where
  | last {a b} : le a b → Monotone p a b → Chain p a b
  | prepend {a q b} : lt a q → lt q b → Monotone p a q → Chain p q b → Chain p a b

def verify (p : Row) (test : CellCheck p) (b : Value) :
    List Value → (a : Value) → Option (Chain p a b)
  | [],a =>
    if AB : le a b then (test a b AB).map (fun M => .last AB M.down) else none
  | q::qs,a =>
    if AQ : lt a q then
      if QB : lt q b then
        match test a q (Int.le_of_lt AQ), verify p test b qs q with
        | some M, some C => some (.prepend AQ QB M.down C)
        | _, _ => none
      else none
    else none

/-- Consume aliases of the preceding cut without making a zero-width cell.
    A suffix consisting only of aliases of the final endpoint also vanishes.
    Strict ordering is still checked for every remaining genuine cut. -/
def verifyCoalesced (p : Row) (test : CellCheck p) (b : Value) :
    List Value → (a : Value) → Option (Chain p a b)
  | [],a => verify p test b [] a
  | q::qs,a =>
    if a.v*q.d=q.v*a.d then verifyCoalesced p test b qs a
    else if (q::qs).all (fun x => decide (x.v*b.d=b.v*x.d)) then verify p test b [] a
    else if AQ : lt a q then
      if QB : lt q b then
        match test a q (Int.le_of_lt AQ), verifyCoalesced p test b qs q with
        | some M, some C => some (.prepend AQ QB M.down C)
        | _, _ => none
      else none
    else none

theorem skipAlias (p : Row) (test : CellCheck p) (a q b : Value) (qs : List Value)
    (H : AdjacentSplice.Same a q) :
    verifyCoalesced p test b (q::qs) a=verifyCoalesced p test b qs a := by
  change a.v*q.d=q.v*a.d at H
  rw [verifyCoalesced]
  rw [if_pos H]

theorem next_nonzero (p : Row) (a b : Value) (L : lt a b) (M : Monotone p a b)
    (Z : (read p a).v=0) : (read p b).v≠0 := by
  intro H
  have O : le a b := Int.le_of_lt L
  have T : lt (read p a) (read p b) ∨ lt (read p b) (read p a) :=
    M.elim (fun I => .inl (I a b ⟨Int.le_refl _,O⟩ ⟨O,Int.le_refl _⟩ L))
      (fun D => .inr (D a b ⟨Int.le_refl _,O⟩ ⟨O,Int.le_refl _⟩ L))
  unfold lt at T
  rw [Z,H,Int.zero_mul,Int.zero_mul] at T
  exact T.elim (Int.lt_irrefl _) (Int.lt_irrefl _)

/-- The sole additional obligation over nonzero seams:
    two strict cells incident to one rational zero glue to one isolated root. -/
abbrev Glue (p : Row) :=
  ∀ a q b : Value, le a q → le q b → Monotone p a q → Monotone p q b →
    (read p q).v=0 → Isolated p a b

def compile (p : Row) (G : Glue p) {a b : Value} :
    Chain p a b → Panel p a b
  | .last O M => direct p _ _ O M
  | @Chain.prepend _ a q b AQ QB M T =>
    if Q : (read p q).v=0 then
      match T with
      | .last O R =>
        .isolated (BernsteinDyadicCenter2155.trans (Int.le_of_lt AQ) O)
          (G a q b (Int.le_of_lt AQ) O M R Q)
      | @Chain.prepend _ _ r _ QR RB R S =>
        let AR := BernsteinDyadicCenter2155.trans (Int.le_of_lt AQ) (Int.le_of_lt QR)
        NamedRootPointPanel2235.pointSplit AR (Int.le_of_lt RB)
          (next_nonzero p q r QR R Q) (.isolated AR (G a q r (Int.le_of_lt AQ) (Int.le_of_lt QR) M R Q))
          (compile p G S)
    else NamedRootPointPanel2235.pointSplit (Int.le_of_lt AQ) (Int.le_of_lt QB) Q
      (direct p a q (Int.le_of_lt AQ) M) (compile p G T)

def count (p : Row) (G : Glue p) {a b : Value} (C : Chain p a b) := stock (compile p G C)

theorem census (p : Row) (G : Glue p) {a b : Value} (C : Chain p a b) :
    Nonempty (FiniteRootCardinality2235.Panel p a b (count p G C)) :=
  FiniteRootCardinality2235.fromTree (compile p G C)

def endpointStock (p : Row) (a b : Value) : Nat :=
  if ((read p a).v≤0 ∧ 0≤(read p b).v) ∨ (0≤(read p a).v ∧ (read p b).v≤0) then 1 else 0

theorem endpointLeftZero (p : Row) (a b : Value) (Z : (read p a).v=0) :
    endpointStock p a b=1 := by
  unfold endpointStock
  rw [Z]
  rcases Int.le_total 0 (read p b).v with P|P
  · rw [if_pos (.inl ⟨Int.le_refl _,P⟩)]
  · rw [if_pos (.inr ⟨Int.le_refl _,P⟩)]

def score {p : Row} {a b : Value} (C : Chain p a b) : Nat :=
  match C with
  | .last _ _ => endpointStock p a b
  | .prepend (q:=q) _ _ _ Q =>
    if (read p q).v=0 then score Q else endpointStock p a q+score Q

theorem scoreExact (p : Row) (G : Glue p) {a b : Value} (C : Chain p a b) :
    count p G C=score C := by
  induction C with
  | last O M => exact DirectMonotoneCell2245.exactEndpointCount _ _ _ O M
  | @prepend a q b AQ QB M T I =>
    unfold count at I ⊢
    by_cases Z : (read p q).v=0
    · simp only [compile,dif_pos Z,score,if_pos Z]
      cases T with
      | last O R =>
        exact (endpointLeftZero p q b Z).symm
      | @prepend q r b QR RB R S =>
        have V := next_nonzero p q r QR R Z
        have HR := endpointLeftZero p q r Z
        simp only [NamedRootPointPanel2235.pointSplit,stock,score,if_neg V,HR]
        have II : stock (compile p G S) = score S := by
          -- Once the zero's successor is nonzero, the induction equation
          -- already compares the successor suffix.
          simp only [compile,dif_neg V,NamedRootPointPanel2235.pointSplit,stock,score,if_neg V] at I
          rw [DirectMonotoneCell2245.exactEndpointCount] at I
          change endpointStock p q r+stock (compile p G S)=endpointStock p q r+score S at I
          rw [HR] at I
          exact Nat.add_left_cancel I
        rw [II]
    · simp only [compile,dif_neg Z,NamedRootPointPanel2235.pointSplit,stock,score,if_neg Z,I]
      rw [DirectMonotoneCell2245.exactEndpointCount]
      rfl

theorem scoreCensus (p : Row) (G : Glue p) {a b : Value} (C : Chain p a b) :
    Nonempty (FiniteRootCardinality2235.Panel p a b (score C)) := by
  rw [← scoreExact p G C]
  exact census p G C

#print axioms scoreExact
#print axioms scoreCensus
#print axioms next_nonzero
#print axioms compile
#print axioms census
end CoefficientPole.ZeroAwareChain2255
