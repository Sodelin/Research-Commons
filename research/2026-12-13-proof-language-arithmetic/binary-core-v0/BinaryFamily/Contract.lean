import Init

namespace SourceDiv

structure QR where
  q : Nat
  r : Nat
  deriving Repr, DecidableEq

def Valid (n d : Nat) (w : QR) : Prop :=
  0 < d ∧ d*w.q+w.r=n ∧ w.r<d

theorem unique {n d : Nat} {a b : QR} (ha : Valid n d a) (hb : Valid n d b) : a=b := by
  have noLt {x y : QR} (hx : Valid n d x) (hy : Valid n d y) : ¬x.q<y.q := by
    intro lt
    have h₁ : d*x.q+x.r < d*(x.q+1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left hx.2.2 _
    have h₂ : d*(x.q+1) ≤ d*y.q :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt lt)
    have h₃ := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h₁ h₂)
      (Nat.le_add_right (d*y.q) y.r)
    rw [hx.2.1,hy.2.1] at h₃
    exact Nat.lt_irrefl _ h₃
  have eqQ : a.q=b.q := by
    have h₁ := noLt ha hb
    have h₂ := noLt hb ha
    omega
  have eqR : a.r=b.r := by
    have h := ha.2.1
    rw [eqQ] at h
    have := hb.2.1
    omega
  cases a
  cases b
  simp_all

inductive Port where | n | d | q | r
def port (n d : Nat) (w : QR) : Port → Nat
  | .n => n | .d => d | .q => w.q | .r => w.r

inductive Term where
  | lit : Nat → Term
  | get : Port → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

def Term.eval (env : Port → Nat) : Term → Nat
  | .lit n => n
  | .get p => env p
  | .add a b => a.eval env+b.eval env
  | .mul a b => a.eval env*b.eval env

inductive Atom where
  | less : Term → Term → Atom
  | equal : Term → Term → Atom

def Atom.test (env : Port → Nat) : Atom → Bool
  | .less a b => decide (a.eval env<b.eval env)
  | .equal a b => decide (a.eval env=b.eval env)

inductive Rule where
  | atom : Atom → Rule
  | both : Rule → Rule → Rule

def Rule.test (env : Port → Nat) : Rule → Bool
  | .atom a => a.test env
  | .both a b => a.test env && b.test env

def Rule.lower : Rule → List Atom
  | .atom a => [a]
  | .both a b => a.lower++b.lower

def runCheck (env : Port → Nat) (program : List Atom) : Bool :=
  program.all (Atom.test env)

theorem lower_correct (g : Rule) (env : Port → Nat) :
    runCheck env g.lower=g.test env := by
  induction g with
  | atom a => simp [Rule.lower,runCheck,Rule.test]
  | both a b ihA ihB => simp [Rule.lower,runCheck,Rule.test,List.all_append,←ihA,←ihB]

def source : Rule :=
  .both (.atom (.less (.lit 0) (.get .d)))
    (.both (.atom (.equal (.add (.mul (.get .d) (.get .q)) (.get .r)) (.get .n)))
           (.atom (.less (.get .r) (.get .d))))

def accept (n d : Nat) (w : QR) : Bool :=
  runCheck (port n d w) source.lower

theorem accept_iff (n d : Nat) (w : QR) : accept n d w=true ↔ Valid n d w := by
  unfold accept
  rw [lower_correct]
  simp [Valid,source,Rule.test,Atom.test,Term.eval,port,Bool.and_eq_true]

def library (n d : Nat) : QR := ⟨n/d,n%d⟩

theorem library_valid (n d : Nat) (hd : 0<d) : Valid n d (library n d) := by
  refine ⟨hd,?_,Nat.mod_lt _ hd⟩
  change d*(n/d)+n%d=n
  rw [Nat.add_comm,Nat.mod_add_div]

def value (b : Bool) : Nat := if b then 1 else 0
def acc (n : Nat) (b : Bool) : Nat := 2*n+value b

/-- A trial register is less than 2*d, so it needs at most one subtraction. -/
def tick (d : Nat) (w : QR) (b : Bool) : QR :=
  let t := acc w.r b
  if t<d then ⟨2*w.q,t⟩ else ⟨2*w.q+1,t-d⟩

theorem transport_tick (n d : Nat) (w : QR) (b : Bool) (h : Valid n d w) :
    Valid (acc n b) d (tick d w b) := by
  let t := acc w.r b
  have small : value b≤1 := by cases b <;> decide
  have ht : t<2*d := by dsimp [t,acc]; have := h.2.2; omega
  have hc : d*(2*w.q)+t=acc n b := by
    dsimp [t,acc]
    have same : d*(2*w.q)=2*(d*w.q) := by ac_rfl
    rw [same,←h.2.1]
    omega
  unfold tick
  change Valid _ d (if t<d then _ else _)
  by_cases rlt : t<d
  · rw [if_pos rlt]
    exact ⟨h.1,hc,rlt⟩
  · rw [if_neg rlt]
    refine ⟨h.1,?_,?_⟩
    · change d*(2*w.q+1)+(t-d)=acc n b
      rw [Nat.mul_succ]
      omega
    · change t-d<d
      omega

def bitsValue (n : Nat) (bs : List Bool) : Nat := bs.foldl acc n
def finish (d : Nat) (w : QR) (bs : List Bool) : QR := bs.foldl (tick d) w

theorem finish_valid (n d : Nat) (w : QR) (bs : List Bool) (h : Valid n d w) :
    Valid (bitsValue n bs) d (finish d w bs) := by
  induction bs generalizing n w with
  | nil => exact h
  | cons b bs ih => exact ih _ _ (transport_tick n d w b h)

def binary (d : Nat) (bs : List Bool) : QR := finish d ⟨0,0⟩ bs

theorem binary_valid (d : Nat) (bs : List Bool) (hd : 0<d) :
    Valid (bitsValue 0 bs) d (binary d bs) := by
  apply finish_valid
  exact ⟨hd,by simp,hd⟩

theorem binary_agrees (d : Nat) (bs : List Bool) (hd : 0<d) :
    binary d bs=library (bitsValue 0 bs) d :=
  unique (binary_valid d bs hd) (library_valid _ d hd)

/-- If a producer emits only a quotient, the unique valid remainder can be reconstructed. -/
def recover (n d q : Nat) : QR := ⟨q,n-d*q⟩

theorem accept_quotient_iff (n d q : Nat) :
    (accept n d (recover n d q)=true) ↔ (∃ r, Valid n d ⟨q,r⟩) := by
  rw [accept_iff]
  constructor
  · intro h
    exact ⟨n-d*q,h⟩
  · rintro ⟨r,h⟩
    have hr : n-d*q=r := by have := h.2.1; simp only at this; omega
    unfold recover
    rw [hr]
    exact h

/-- Symmetric information can be omitted: a remainder and the input also determine the quotient. -/
def recoverQuotient (n d r : Nat) : QR := ⟨(n-r)/d,r⟩

theorem accept_remainder_iff (n d r : Nat) :
    (accept n d (recoverQuotient n d r)=true) ↔ (∃ q, Valid n d ⟨q,r⟩) := by
  rw [accept_iff]
  constructor
  · intro h
    exact ⟨(n-r)/d,h⟩
  · rintro ⟨q,h⟩
    have hd : 0<d := h.1
    have hprod : n-r=d*q := by have := h.2.1; simp only at this; omega
    unfold recoverQuotient
    rw [hprod, Nat.mul_comm d q,Nat.mul_div_cancel _ hd]
    exact h

#print axioms lower_correct
#print axioms accept_iff
#print axioms unique
#print axioms binary_agrees
#print axioms accept_quotient_iff
#print axioms accept_remainder_iff
end SourceDiv

namespace SourceDiv

theorem valid_coordinates_bounded {n d : Nat} {w : QR} (h : Valid n d w) :
    w.q≤n ∧ w.r≤n := by
  have qCap : w.q≤d*w.q := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right w.q (show 1≤d from h.1)
  have eq := h.2.1
  constructor
  · exact Nat.le_trans qCap (eq ▸ Nat.le_add_right (d*w.q) w.r)
  · have R : w.r≤d*w.q+w.r := Nat.le_add_left _ _
    simpa only [eq] using R

/-- The producer derived mechanically by searching the projected contract. -/
def projectedSearch (n d : Nat) : Option Nat :=
  (List.range (n+1)).find? (fun q => accept n d (recover n d q))

theorem projectedSearch_checks {n d q : Nat} (h : projectedSearch n d=some q) :
    Valid n d (recover n d q) := by
  unfold projectedSearch at h
  have ha := List.find?_some h
  exact (accept_iff _ _ _).mp ha

theorem projectedSearch_exact (n d : Nat) (hd : 0<d) :
    projectedSearch n d=some (library n d).q := by
  have v := library_valid n d hd
  have m : (library n d).q ∈ List.range (n+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (valid_coordinates_bounded v).1)
  have accepts : accept n d (recover n d (library n d).q)=true :=
    (accept_quotient_iff _ _ _).mpr ⟨(library n d).r,v⟩
  cases h : projectedSearch n d with
  | none =>
    have impossible := (List.find?_eq_none.mp h) _ m
    exact False.elim (impossible accepts)
  | some q =>
    have e := congrArg QR.q (unique (projectedSearch_checks h) v)
    exact congrArg some e

theorem projectedSearch_zero (n : Nat) : projectedSearch n 0=none := by
  apply List.find?_eq_none.mpr
  intro q m h
  exact Nat.lt_irrefl _ ((accept_iff _ _ _).mp h).1

#print axioms valid_coordinates_bounded
#print axioms projectedSearch_checks
#print axioms projectedSearch_exact
#print axioms projectedSearch_zero
end SourceDiv
