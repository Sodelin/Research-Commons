import BinaryPhase
set_option autoImplicit false
namespace FreeProofAction.BinaryPhase
open ActionPrimes

def bump : List Bool → List Bool
  | [] => [false]
  | false::w => true::w
  | true::w => false::bump w

theorem increment (w : List Bool) : value (bump w) = .app (value w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => rfl
    | true =>
      change substituteArrow double (value (bump w)) =
        .app (.app (substituteArrow double (value w)))
      rw [ih,scale_comm,substituteArrow,scale_comm (value w) double]
      rfl

theorem represents (d : Body) : ∃ w, value w = .app d := by
  induction d with
  | x => exact ⟨[],rfl⟩
  | app d ih =>
    obtain ⟨w,e⟩ := ih
    exact ⟨bump w,(increment w).trans (congrArg Body.app e)⟩

def Strict (u v : Body) := ∃ t, splice u (.app t)=v

theorem strict_ne {u v : Body} (h : Strict u v) : u≠v := by
  obtain ⟨t,e⟩ := h
  exact fun g => no_proper_append _ _ (e.trans g.symm)

theorem strict_trans {u v w : Body} (h : Strict u v) (k : Strict v w) : Strict u w := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨s,rfl⟩ := k
  exact ⟨splice t (.app s),(splice_assoc u (.app t) (.app s)).symm⟩

theorem up {u : Body} (h : u ≠ .x) (b : Bool) : Strict u (digit b u) := by
  cases u with
  | x => exact False.elim (h rfl)
  | app u =>
    have step : substituteArrow double (.app u) = splice (.app u) (.app u) := by
      change splice (.app u) (splice (.app u) .x) = _
      rw [splice_zero_right]
    cases b with
    | false => exact ⟨u,step.symm⟩
    | true => exact ⟨.app u,(splice_right_app ..).trans (congrArg Body.app step.symm)⟩

theorem positive (w : List Bool) : value w ≠ .x := by
  induction w with
  | nil => intro e;cases e
  | cons b w ih =>
    obtain ⟨t,k⟩ := up ih b
    exact fun e => splice_ne_x _ (b:=.app t) (fun g=>nomatch g) (k.trans e)

theorem grows (w r : List Bool) (h : w ≠ []) : Strict (value r) (value (w ++ r)) := by
  induction w with
  | nil => exact False.elim (h rfl)
  | cons b w ih =>
    cases w with
    | nil => exact up (positive r) b
    | cons c w => exact strict_trans (ih (fun g=>nomatch g)) (up (positive _) b)

theorem lift_strict {u v : Body} (h : Strict u v) (w : List Bool) :
    Strict (run digit u w) (run digit v w) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨splice t (splice (.app t) .x),(shift b _ (.app t)).trans (congrArg (digit b) e)⟩

def rep (w r : List Bool) : Nat → List Bool
  | 0 => r
  | n+1 => w ++ rep w r n

-- A reversible phase update on a finite orbit has no preperiod.
theorem returns {d : Body} (hp : Irreducible (.app d)) (odd : ¬ FactorsInto (.app d) double)
    (w r : List Bool) (h : w ≠ []) :
    ∃ s, Strict (value r) (value s) ∧ state d (value s) = state d (value r) ∧
      ∀ (A : Type) (f : Bool → A → A) (a : A),
      run f a (w ++ r) = run f a r → run f a s = run f a r := by
  let phase := fun i => state d (value (rep w r i))
  obtain ⟨i,j,l,_,e⟩ := PrimeOrbit.pigeon (rank (.app d)) (fun i => (index (phase i)).val)
    (fun _ _ => Fin.isLt _)
  have eq : phase i = phase j :=
    ((size d).2 _).symm.trans ((congrArg (place d) (Fin.ext e)).trans ((size d).2 _))
  have cancel (m n : Nat) (lt : m < n) (q : phase m = phase n) :
      ∃ k, phase (k+1) = phase 0 := by
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ n => exact ⟨n,q.symm⟩
    | succ m ih =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ n =>
        apply ih n (Nat.lt_of_succ_lt_succ lt)
        unfold phase value at q
        rw [rep,rep,append,append] at q
        exact (block hp odd w).mp q
  obtain ⟨k,g⟩ := cancel i j l eq
  refine ⟨rep w r (k+1),?_,g,?_⟩
  · clear g
    induction k with
    | zero => exact grows w r h
    | succ k ih => exact strict_trans ih (grows w (rep w r (k+1)) h)
  intro A f a t
  rw [append] at t
  suffices all : ∀ n, run f a (rep w r n) = run f a r from all _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,append,ih,t]

#print axioms increment
#print axioms represents
#print axioms positive
#print axioms grows
#print axioms lift_strict
#print axioms returns
end FreeProofAction.BinaryPhase
