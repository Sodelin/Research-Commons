import ZeroAwareCubic2255
set_option autoImplicit false
namespace CoefficientPole.HybridRootChain2305
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open DirectMonotoneCell2245 (Monotone direct)
open NamedRootPanel2235 (Panel stock)
open NamedRootUniquenessInterface2225 (Isolated)
open PolynomialDecisionNamed2200 (NamedRoot)
open WindowSlope (le)
open CutAudit (lt)

inductive Cell (p : Row) (a b : Value) where
  | guard (G : ¬ NamedRoot p a b)
  | mono (M : Monotone p a b)

abbrev CellCheck (p : Row) :=
  ∀ a b : Value, le a b → Option (Cell p a b)

def one (p : Row) {a b : Value} (O : le a b) : Cell p a b → Panel p a b
  | .guard G => .empty O G
  | .mono M => direct p a b O M

theorem atRoot (p : Row) {a b q : Value} (C : Cell p a b)
    (I : PoleFixture.In a b q) (Z : (read p q).v=0) : Monotone p a b := by
  cases C with
  | mono M => exact M
  | guard G =>
    exact False.elim (G (PolynomialDecisionNamed2200.exactZeroBridge p a b q
      (BernsteinDyadicCenter2155.trans I.1 I.2) I Z))

inductive Chain (p : Row) : Value → Value → Type where
  | last {a b} : le a b → Cell p a b → Chain p a b
  | prepend {a q b} : lt a q → lt q b → Cell p a q → Chain p q b → Chain p a b

def compile (p : Row) {a b : Value} : Chain p a b → Panel p a b
  | .last O C => one p O C
  | @Chain.prepend _ a q b AQ QB L T =>
    if Q : (read p q).v=0 then
      let M := atRoot p L ⟨Int.le_of_lt AQ,Int.le_refl _⟩ Q
      match T with
      | .last O C =>
        .isolated (BernsteinDyadicCenter2155.trans (Int.le_of_lt AQ) O)
          (ZeroAwareCubic2255.glue p a q b (Int.le_of_lt AQ) O M
            (atRoot p C ⟨Int.le_refl _,O⟩ Q) Q)
      | @Chain.prepend _ _ r _ QR RB C S =>
        let AR := BernsteinDyadicCenter2155.trans (Int.le_of_lt AQ) (Int.le_of_lt QR)
        let R := atRoot p C ⟨Int.le_refl _,Int.le_of_lt QR⟩ Q
        NamedRootPointPanel2235.pointSplit AR (Int.le_of_lt RB)
          (ZeroAwareChain2255.next_nonzero p q r QR R Q)
          (.isolated AR (ZeroAwareCubic2255.glue p a q r (Int.le_of_lt AQ) (Int.le_of_lt QR) M R Q))
          (compile p S)
    else NamedRootPointPanel2235.pointSplit (Int.le_of_lt AQ) (Int.le_of_lt QB) Q
      (one p (Int.le_of_lt AQ) L) (compile p T)

private theorem ltTrans {a b c : Value} (L : lt a b) (R : lt b c) : lt a c := by
  have U := Int.mul_lt_mul_of_pos_right L c.pos
  have V := Int.mul_lt_mul_of_pos_right R a.pos
  unfold lt at *
  exact Int.lt_of_mul_lt_mul_right (a:=b.d)
    (show (a.v*c.d)*b.d < (c.v*a.d)*b.d from Int.lt_trans
      (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using U)
      (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using V)) (Int.le_of_lt b.pos)

def append {p : Row} {a q b : Value} (L : Chain p a q) (R : Chain p q b)
    (AQ : lt a q) (QB : lt q b) : Chain p a b :=
  match L with
  | .last _ C => .prepend AQ QB C R
  | .prepend AU UQ C T => .prepend AU (ltTrans UQ QB) C (append T R UQ QB)

private theorem midpoint {a b : Value} (O : lt a b) :
    lt a (RelationalTail.mid a b) ∧ lt (RelationalTail.mid a b) b := by
  let k := a.d*b.d
  have K : 0<k := Int.mul_pos a.pos b.pos
  have J : 1≤ b.v*a.d-a.v*b.d := (SignedOrderCore.gap _ _).mp O
  have S : RelationalTail.Sep k a b := by
    unfold RelationalTail.Sep
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left J (Int.le_of_lt K)
  obtain ⟨X,Y⟩ := RelationalTail.halve S
  have D : 0<2*k := Int.mul_pos (by decide) K
  exact ⟨RelationalTail.pos D X,RelationalTail.pos D Y⟩

/-- Bounded executable adaptive search; failure means the given depth did
    not produce a complete frontier, never that the original has no roots. -/
def search (p : Row) (test : CellCheck p) :
    Nat → (a b : Value) → le a b → Option (Chain p a b)
  | n,a,b,O =>
    match test a b O with
    | some C => some (.last O C)
    | none =>
      match n with
      | 0 => none
      | m+1 =>
        if H : a.v*b.d < b.v*a.d then
          let L := (midpoint H).1
          let R := (midpoint H).2
          match search p test m a (RelationalTail.mid a b) (Int.le_of_lt L),
                search p test m (RelationalTail.mid a b) b (Int.le_of_lt R) with
          | some U,some V => some (append U V L R)
          | _,_ => none
        else none

def generatedCount (p : Row) (test : CellCheck p) (d : Nat) (a b : Value) (O : le a b) :
    Option Nat :=
  (search p test d a b O).map (fun C => stock (compile p C))

theorem generatedSound (p : Row) (test : CellCheck p) (d : Nat) (a b : Value) (O : le a b)
    (n : Nat) (H : generatedCount p test d a b O=some n) :
    Nonempty (FiniteRootCardinality2235.Panel p a b n) := by
  unfold generatedCount at H
  cases J : search p test d a b O with
  | none => simp [J] at H
  | some C =>
    have E : stock (compile p C)=n := by simpa [J] using H
    rw [←E]
    exact FiniteRootCardinality2235.fromTree _

def leafCount {p : Row} {a b : Value} (C : Chain p a b) : Nat :=
  match C with
  | .last _ _ => 1
  | .prepend _ _ _ T => 1+leafCount T

def fixedFrontier (p : Row) (test : CellCheck p) :
    Nat → (a b : Value) → le a b → Prop
  | 0,a,b,O => (test a b O).isSome=true
  | n+1,a,b,_ =>
    ∃ H : lt a b,
      fixedFrontier p test n a (RelationalTail.mid a b) (Int.le_of_lt (midpoint H).1) ∧
      fixedFrontier p test n (RelationalTail.mid a b) b (Int.le_of_lt (midpoint H).2)

theorem succeedsFromFrontier (p : Row) (test : CellCheck p) (d : Nat) (a b : Value) (O : le a b)
    (C : fixedFrontier p test d a b O) : ∃ V, search p test d a b O=some V := by
  induction d generalizing a b with
  | zero =>
    unfold fixedFrontier at C
    rw [search]
    cases T : test a b O with
    | none => simp [T] at C
    | some U => exact ⟨_,rfl⟩
  | succ n I =>
    rw [search]
    cases T : test a b O with
    | some U => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨H,L,R⟩ := C
      obtain ⟨U,UH⟩ := I a (RelationalTail.mid a b) (Int.le_of_lt (midpoint H).1) L
      obtain ⟨V,VH⟩ := I (RelationalTail.mid a b) b (Int.le_of_lt (midpoint H).2) R
      change a.v*b.d < b.v*a.d at H
      simp only [dif_pos H,UH,VH]
      exact ⟨_,rfl⟩

#print axioms succeedsFromFrontier
#print axioms atRoot
#print axioms compile
#print axioms search
#print axioms generatedSound
end CoefficientPole.HybridRootChain2305
