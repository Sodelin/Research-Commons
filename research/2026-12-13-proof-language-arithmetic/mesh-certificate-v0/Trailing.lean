import OddObserver
set_option autoImplicit false
namespace FreeProofAction.Trailing
open ActionPrimes
open BinaryPhase (run value append)
open OddObserver (Odd)

def twice (m : Body) := substituteArrow m double
def divisor (d : Body) : Nat → Body
  | 0 => .app d
  | k+1 => twice (divisor d k)
def D (m : Body) (w : List Bool) := FactorsInto m (value w)

variable {m d : Body} {n : Nat}

theorem nz (d : Body) (k : Nat) : divisor d k ≠ .x := by
  induction k with
  | zero => intro g;cases g
  | succ k ih => rw [divisor,twice,scale_comm];exact applied_product_ne_x _ _ ih

theorem half (h : FactorsInto (twice m) d) : FactorsInto m d :=
  factors_trans ⟨double,rfl⟩ h

private theorem even (h : FactorsInto (twice m) d) : FactorsInto double d :=
  factors_trans ⟨m,scale_comm ..⟩ h

theorem end_zero (m : Body) (w : List Bool) : D (twice m) (false::w) ↔ D m w := by
  change FactorsInto (substituteArrow m double) (substituteArrow double (value w)) ↔ _
  rw [scale_comm m double]
  constructor
  · rintro ⟨t,e⟩
    rw [substitute_assoc,scale_comm double,scale_comm double] at e
    exact ⟨t,scale_cancel_positive (m:=double) (fun h=>nomatch h) e⟩
  rintro ⟨t,e⟩
  exact ⟨t,by rw [substitute_assoc,e]⟩

private theorem odd_step (a : Body) : ¬FactorsInto double (.app (substituteArrow double a)) := by
  intro e
  have t : FactorsInto double unit := factor_suffix_body
    ((splice_right_app _ .x).trans (congrArg Body.app (splice_zero_right _))) ⟨a,rfl⟩ e
  obtain ⟨_,k⟩ := t
  exact double_irreducible.2.1 (product_unit_left_body k)

theorem end_one (m : Body) (w : List Bool) : ¬D (twice m) (true::w) :=
  fun h => odd_step (value w) (even h)

-- Above any numeric cutoff choose m times an odd number. This representative
-- hits the old accepting class and deliberately misses the new one.
theorem fresh (pos : m ≠ .x) (b : Body) :
    ∃ w, PrefixLE b (value w) ∧ D m w ∧ ¬D (twice m) w := by
  let t := Body.app (substituteArrow double b)
  have qt : PrefixLE b t := prefix_app_right ⟨substituteArrow unit b,rfl⟩
  have h : substituteArrow t m ≠ .x := applied_product_ne_x _ _ pos
  cases e : substituteArrow t m with
  | x => exact False.elim (h e)
  | app s =>
    obtain ⟨w,g⟩ := BinaryPhase.represents s
    have k := g.trans e.symm
    refine ⟨w,prefix_trans_body qt (factor_prefix_of_nonzero ⟨m,k.symm⟩ (BinaryPhase.positive w)),
      ⟨t,(scale_comm ..).trans k.symm⟩,?_⟩
    rintro ⟨q,f⟩
    unfold twice at f
    rw [substitute_assoc,scale_comm m] at f
    exact odd_step b ⟨q,scale_cancel_positive pos (f.trans k)⟩

#print axioms nz
#print axioms half
#print axioms end_zero
#print axioms end_one
#print axioms fresh

def Examples (m : Body) (n : Nat) (b : Body) :=
  ∃ rep : Fin n → List Bool, (∀ i, PrefixLE b (value (rep i)) ∧ ¬D (twice m) (rep i)) ∧
    ∀ i j, (∀ w, D m (w ++ rep i) ↔ D m (w ++ rep j)) → i=j

theorem start (h : Odd d) (b : Body) : Examples (.app d) (rank (.app d)) b := by
  obtain ⟨w,l,y,z⟩ := fresh (m:=.app d) (fun q=>nomatch q) b
  letI : DecidableEq Body := bodyEq
  let pick := fun s : Slot d =>
    if _e : s.val=.x then w else OddObserver.representative b s
  have spec (s : Slot d) :
      PrefixLE b (value (pick s)) ∧ ¬ D (twice (.app d)) (pick s) ∧
      run OddObserver.step (state d unit) (pick s) = s := by
    unfold pick
    split
    next e =>
      exact ⟨l,z,Subtype.ext ((show (run OddObserver.step (state d unit) w).val = .x from (OddObserver.exact_test _ _).mpr y).trans e.symm)⟩
    next e =>
      obtain ⟨p,k⟩ := OddObserver.reach b s
      refine ⟨p,fun g=>e ?_,k⟩
      exact k ▸ (OddObserver.exact_test _ _).mpr (half g)
  refine ⟨fun i => pick (place d i),fun i => ⟨(spec _).1,(spec _).2.1⟩,?_⟩
  intro i j e
  have c := (OddObserver.classify h (pick (place d i)) (pick (place d j))).mpr e
  rw [←OddObserver.trace,←OddObserver.trace,(spec _).2.2,(spec _).2.2] at c
  have t := congrArg index c
  rw [(size d).1,(size d).1] at t
  exact t

private def grow (w : List Bool) (rep : Fin n → List Bool) : Fin (n+1) → List Bool
  | ⟨0,_⟩ => w
  | ⟨i+1,k⟩ => rep ⟨i,Nat.lt_of_succ_lt_succ k⟩

theorem extend {b : Body} (pos : m ≠ .x) (h : Examples m n b) : Examples (twice m) (n+1) b := by
  obtain ⟨w,l,y,z⟩ := fresh (m:=twice m) (by
    rw [twice,scale_comm];exact applied_product_ne_x _ _ pos) b
  obtain ⟨rep,s,sep⟩ := h
  refine ⟨grow w rep,?_,?_⟩
  · rintro ⟨i,k⟩
    cases i with
    | zero => exact ⟨l,z⟩
    | succ i =>
      obtain ⟨a,c⟩ := s ⟨i,Nat.lt_of_succ_lt_succ k⟩
      exact ⟨a,fun t=> c (half t)⟩
  rintro ⟨i,k⟩ ⟨j,q⟩ e
  cases i <;> cases j
  · rfl
  · next j => exact False.elim ((s ⟨j,Nat.lt_of_succ_lt_succ q⟩).2 ((e []).mp y))
  · next i => exact False.elim ((s ⟨i,Nat.lt_of_succ_lt_succ k⟩).2 ((e []).mpr y))
  · next i j =>
      have r := sep ⟨i,Nat.lt_of_succ_lt_succ k⟩ ⟨j,Nat.lt_of_succ_lt_succ q⟩ (fun t =>
        (end_zero _ _).symm.trans ((e (false::t)).trans (end_zero _ _)))
      exact Fin.ext (congrArg Nat.succ (congrArg Fin.val r))

theorem inventory (h : Odd d) (k : Nat) (b : Body) :
    Examples (divisor d k) (rank (.app d) + k) b := by
  induction k with
  | zero => exact start h b
  | succ k ih => exact extend (nz d k) ih

theorem minimum (h : Odd d) (k : Nat) {A : Type} (f : Bool → A → A) (a : A)
    (P : A → Prop) (b : Body)
    (correct : ∀ w, PrefixLE b (value w) → (P (run f a w) ↔ D (divisor d k) w)) :
    ∃ embed : Fin (rank (.app d) + k) → A, ∀ i j, embed i = embed j → i=j := by
  obtain ⟨rep,s,sep⟩ := inventory h k b
  have late (i) (w : List Bool) : PrefixLE b (value (w ++ rep i)) := by
    cases w with
    | nil => exact (s i).1
    | cons u v =>
      obtain ⟨l,e⟩ := BinaryPhase.grows (u::v) (rep i) (fun q=>nomatch q)
      exact prefix_trans_body (s i).1 ⟨.app l,e⟩
  refine ⟨fun i => run f a (rep i),?_⟩
  intro i j e
  dsimp only at e
  apply sep
  intro w
  apply (correct _ (late i w)).symm.trans
  apply Iff.trans _ (correct _ (late j w))
  rw [append,append,e]

#print axioms start
#print axioms extend
#print axioms inventory
#print axioms minimum

-- A compiled reader with exactly n available labels and one final state.
structure Machine (m : Body) (n : Nat) where
  edge : Bool → Fin n → Fin n
  init : Fin n
  accept : Fin n
  spec : ∀ w, run edge init w = accept ↔ D m w

def base (d : Body) : Machine (.app d) (rank (.app d)) := by
  let e := fun b i => index (OddObserver.step b (place d i))
  refine ⟨e,index (state d unit),index (home d),?_⟩
  intro w
  have t : run e (index (state d unit)) w = index (run OddObserver.step (state d unit) w) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [run,ih]
      unfold e
      rw [(size d).2]
      rfl
  rw [t]
  apply Iff.trans _ (OddObserver.exact_test d w)
  constructor
  · intro k
    have h := congrArg (place d) k
    rw [(size d).2,(size d).2] at h
    rw [h]
    rfl
  · intro k
    exact congrArg index (Subtype.ext k)

def lower (z : Fin n) : Fin (n+1) → Fin n
  | ⟨0,_⟩ => z
  | ⟨i+1,h⟩ => ⟨i,Nat.lt_of_succ_lt_succ h⟩

private def zero (n : Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩

def splitState (M : Machine m n) (b : Bool) (i : Fin (n+1)) : Fin (n+1) :=
  if b=false ∧ lower M.accept i = M.accept then zero n
  else (M.edge b (lower M.accept i)).succ

theorem split_spec (M : Machine m n) (w : List Bool) :
    lower M.accept (run (splitState M) M.init.succ w) = run M.edge M.init w ∧
    (run (splitState M) M.init.succ w = zero n ↔ D (twice m) w) := by
  induction w with
  | nil =>
    refine ⟨rfl,?_,?_⟩
    · intro e
      exact False.elim (Nat.noConfusion (congrArg Fin.val e : M.init.val.succ = 0))
    · intro h
      obtain ⟨_,e⟩ := even h
      exact False.elim (double_irreducible.2.1 (product_unit_left_body e))
  | cons b w ih =>
    rw [run,splitState,ih.1]
    split
    next p =>
      have c : D (twice m) (b::w) := by
        rw [p.1]
        exact (end_zero _ _).mpr ((M.spec w).mp p.2)
      exact ⟨((M.spec _).mpr (half c)).symm,⟨fun _=>c,fun _=>rfl⟩⟩
    next p =>
      refine ⟨rfl,?_,?_⟩
      · intro e
        exact False.elim (Nat.noConfusion (congrArg Fin.val e : (M.edge b (run M.edge M.init w)).val.succ = 0))
      intro c
      cases b with
      | true => exact False.elim (end_one m w c)
      | false => exact False.elim (p ⟨rfl,(M.spec _).mpr ((end_zero _ _).mp c)⟩)

def lift (M : Machine m n) : Machine (twice m) (n+1) :=
  ⟨splitState M,M.init.succ,zero n,fun w => (split_spec M w).2⟩

def compile (d : Body) : (k : Nat) → Machine (divisor d k) (rank (.app d)+k)
  | 0 => base d
  | k+1 => lift (compile d k)

def test (M : Machine m n) (w : List Bool) := decide (run M.edge M.init w = M.accept)

theorem test_iff (M : Machine m n) (w : List Bool) : test M w = true ↔ D m w := by
  apply Iff.trans _ (M.spec w)
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem slots_needed (h : Odd d) (k : Nat) (f : Bool → Fin n → Fin n)
    (a : Fin n) (P : Fin n → Prop) (b : Body)
    (correct : ∀ w, PrefixLE b (value w) → (P (run f a w) ↔ D (divisor d k) w)) :
    rank (.app d) + k ≤ n := by
  obtain ⟨e,inj⟩ := minimum h k f a P b correct
  rcases Nat.lt_or_ge n (rank (.app d)+k) with l|l
  · let liftIndex : Nat → Fin (rank (.app d)+k) := fun i =>
      if h : i ≤ n then ⟨i,Nat.lt_of_le_of_lt h l⟩ else ⟨n,l⟩
    have idx (i : Nat) (hi : i ≤ n) : (liftIndex i).val = i := by
      unfold liftIndex;rw [dif_pos hi]
    obtain ⟨i,j,g,t,u⟩ := PrimeOrbit.pigeon n (fun i => (e (liftIndex i)).val)
      (fun _ _ => Fin.isLt _)
    have q := congrArg Fin.val (inj (liftIndex i) (liftIndex j) (Fin.ext u))
    rw [idx i (Nat.le_trans (Nat.le_of_lt g) t),idx j t] at q
    exact False.elim (Nat.ne_of_lt g q)
  exact l

#print axioms slots_needed

-- 3 doubled twice: 12, 6, 24, 18.
#eval let f := test (compile double 2)
      (rank (.app double)+2, f [false,false,true],f [false,true],
       f [false,false,false,true],f [false,true,false,false])

#print axioms base
#print axioms split_spec
#print axioms lift
#print axioms compile
#print axioms test_iff
end FreeProofAction.Trailing
