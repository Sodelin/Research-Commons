import RadixReader
set_option autoImplicit false
namespace FreeProofAction.RadixChain
open ActionPrimes
open RadixPhase (Letter Lead value run append base digit first)
open RadixReader (Tiny Coprime zero one merge reach step inject separate)

variable {r d m : Body} {n : Nat}
def scale (r m : Body) := substituteArrow m (base r)
def divisor (r d : Body) : Nat → Body
  | 0 => .app d
  | k+1 => scale r (divisor r d k)

def D (m : Body) (a : Lead r) (w : List (Letter r)) := FactorsInto m (value a w)

theorem strip {t : Body} (h : FactorsInto (scale r m) t) : FactorsInto m t :=
  factors_trans ⟨base r,rfl⟩ h

theorem last_zero (m : Body) (a : Lead r) (w : List (Letter r)) :
    D (scale r m) a (zero r::w) ↔ D m a w := by
  change FactorsInto (substituteArrow m (base r)) (substituteArrow (base r) (value a w)) ↔ _
  rw [scale_comm m (base r)]
  constructor
  · rintro ⟨t,e⟩
    rw [substitute_assoc,scale_comm (base r),scale_comm (base r)] at e
    exact ⟨t,scale_cancel_positive (m:=base r) (fun h=>nomatch h) e⟩
  rintro ⟨t,e⟩
  exact ⟨t,by rw [substitute_assoc,e]⟩

private theorem small (b : Letter r) (hb : b.val ≠ .x) (m : Body) : ¬FactorsInto (scale r m) b.val := by
  intro h
  have x := factor_prefix_of_nonzero (factors_trans (show FactorsInto (base r) (scale r m) from
    ⟨m,scale_comm _ _⟩) h) hb
  obtain ⟨l,q⟩ := prefix_trans_body x b.property
  exact no_proper_append (.app r) l ((splice_right_app ..).trans q)

theorem nonzero (m : Body) (a : Lead r) (w : List (Letter r)) (b : Letter r)
    (h : b.val ≠ .x) : ¬D (scale r m) a (b::w) := by
  intro g
  have t : FactorsInto (base r) (value a (b::w)) := factors_trans
    (show FactorsInto (base r) (scale r m) from ⟨m,scale_comm _ _⟩) g
  have j : FactorsInto (base r) b.val := factor_suffix_body (splice_comm _ b.val)
    ⟨value a w,rfl⟩ t
  obtain ⟨l,q⟩ := prefix_trans_body (factor_prefix_of_nonzero j h) b.property
  exact no_proper_append (.app r) l ((splice_right_app ..).trans q)

private theorem join {T : Type} (u v w : List T) : (u ++ v) ++ w = u ++ (v ++ w) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons a) ih

private theorem later (b : Body) (a : Lead r) (w : List (Letter r)) (h : PrefixLE b (value a w))
    (c : Letter r) : PrefixLE b (value a (c::w)) :=
  RadixReader.later b a w h [c]

-- A witness that belongs to one layer but not its successor, for every
-- cutoff and every initial prefix. Only digits 0,1 need be appended.
theorem fresh (cop : Coprime r d) (k : Nat) (a : Lead r) (p : List (Letter r)) (b : Body) :
    ∃ w, Tiny w ∧ PrefixLE b (value a (w ++ p)) ∧ D (divisor r d k) a (w ++ p) ∧
      ¬D (divisor r d (k+1)) a (w ++ p) := by
  induction k with
  | zero =>
    let last : Slot d := ⟨d,prefix_refl _⟩
    obtain ⟨u,_,e⟩ := RadixReader.undo cop last
    obtain ⟨w,t,l,h⟩ := reach cop a p b (run step last u)
    refine ⟨one r :: w,Tiny.o t,later b a _ l _,?_,nonzero _ _ _ (one r) (fun q=>nomatch q)⟩
    apply (RadixReader.exact_test d _ _).mp
    change marked (tick (step (zero r) (run step (state d a.val.val) (w ++ p))))
    rw [h,e]
    have g : tick last = state d (.app d) := congrArg tick (reaches last).symm
    rw [g]
    exact (observe _ _).mpr (propagate (factors_refl_body _))
  | succ k ih =>
    obtain ⟨w,t,l,g,h⟩ := ih
    exact ⟨zero r :: w,Tiny.z t,later b a _ l _,(last_zero _ _ _).mpr g,
      fun e => h ((last_zero _ _ _).mp e)⟩

#print axioms strip
#print axioms last_zero
#print axioms nonzero
#print axioms fresh

private theorem choose {T : Type} (n : Nat) (P : Fin n → T → Prop)
    (all : ∀ i, ∃ t, P i t) : ∃ f : Fin n → T, ∀ i, P i (f i) := by
  induction n with
  | zero =>
    exact ⟨fun i => False.elim (Nat.not_lt_zero _ i.isLt),
      fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := all ⟨0,Nat.succ_pos _⟩
    obtain ⟨f,h⟩ := ih (fun i => P i.succ) (fun i => all _)
    let g : Fin (n+1) → T := fun
      | ⟨0,_⟩ => t
      | ⟨j+1,p⟩ => f ⟨j,Nat.lt_of_succ_lt_succ p⟩
    refine ⟨g,?_⟩
    rintro ⟨i,k⟩
    cases i with
    | zero => exact ht
    | succ i => exact h ⟨i,Nat.lt_of_succ_lt_succ k⟩


private def grow (w : List (Letter r)) (rep : Fin n → List (Letter r)) : Fin (n+1) → List (Letter r)
  | ⟨0,_⟩ => w
  | ⟨i+1,k⟩ => rep ⟨i,Nat.lt_of_succ_lt_succ k⟩


def Examples (m : Body) (n : Nat) (a : Lead r) (p : List (Letter r)) (b : Body) :=
  ∃ rep : Fin n → List (Letter r),
    (∀ i, Tiny (rep i) ∧ PrefixLE b (value a (rep i ++ p)) ∧ ¬D (scale r m) a (rep i ++ p)) ∧
    ∀ i j, (∀ w, Tiny w → (D m a (w ++ (rep i ++ p)) ↔ D m a (w ++ (rep j ++ p)))) → i=j

theorem start (cop : Coprime r d) (a : Lead r) (p : List (Letter r)) (b : Body) :
    Examples (.app d) (rank (.app d)) a p b := by
  obtain ⟨rep,h⟩ := choose (rank (.app d)) (fun i u => Tiny u ∧
    PrefixLE b (value a (u ++ p)) ∧
    run step (state d a.val.val) (u ++ p) = place d i)
    (fun i => reach cop a p b (place d i))
  refine ⟨fun i => one r :: rep i,fun i => ⟨Tiny.o (h i).1,later b a _ (h i).2.1 _,
    nonzero _ _ _ (one r) (fun q=>nomatch q)⟩,?_⟩
  intro i j e
  obtain ⟨w,s,z⟩ := separate cop (step (one r) (place d j))
  have check (l : Fin (rank (.app d))) :
      D (.app d) a (w ++ ((one r::rep l) ++ p)) ↔
        step (one r) (place d l) = step (one r) (place d j) := by
    apply (RadixReader.exact_test d _ _).symm.trans
    rw [append]
    change marked (run step (step (one r) (run step (state d a.val.val) (rep l ++ p))) w) ↔ _
    rw [(h l).2.2]
    exact z _
  have k := congrArg index (inject cop _ _ _ ((check i).mp ((e w s).mpr ((check j).mpr rfl))))
  rw [(size d).1,(size d).1] at k
  exact k

theorem inventory (cop : Coprime r d) (k : Nat) (a : Lead r) (p : List (Letter r)) (b : Body) :
    Examples (divisor r d k) (rank (.app d)+k) a p b := by
  induction k with
  | zero => exact start cop a p b
  | succ k ih =>
    obtain ⟨w,t,l,y,z⟩ := fresh cop (k+1) a p b
    obtain ⟨rep,s,sep⟩ := ih
    refine ⟨grow w rep,?_,?_⟩
    · rintro ⟨i,g⟩
      cases i with
      | zero => exact ⟨t,l,z⟩
      | succ i =>
        obtain ⟨v,e,q⟩ := s ⟨i,Nat.lt_of_succ_lt_succ g⟩
        exact ⟨v,e,fun u=> q (strip u)⟩
    rintro ⟨i,g⟩ ⟨j,q⟩ e
    cases i <;> cases j
    · rfl
    · next j => exact False.elim ((s ⟨j,Nat.lt_of_succ_lt_succ q⟩).2.2 ((e [] Tiny.nil).mp y))
    · next i => exact False.elim ((s ⟨i,Nat.lt_of_succ_lt_succ g⟩).2.2 ((e [] Tiny.nil).mpr y))
    · next i j =>
        have v := sep ⟨i,Nat.lt_of_succ_lt_succ g⟩ ⟨j,Nat.lt_of_succ_lt_succ q⟩ (fun u tu =>
          (last_zero _ _ _).symm.trans ((e (zero r::u) (Tiny.z tu)).trans (last_zero _ _ _)))
        exact Fin.ext (congrArg Nat.succ (congrArg Fin.val v))

theorem minimum (cop : Coprime r d) (k : Nat) (a : Lead r) (p : List (Letter r))
    (b : Body) {A : Type} (f : Letter r → A → A) (init : A) (P : A → Prop)
    (correct : ∀ u, Tiny u → PrefixLE b (value a (u ++ p)) →
      (P (run f init u) ↔ D (divisor r d k) a (u ++ p))) :
    ∃ embed : Fin (rank (.app d)+k) → A, ∀ i j, embed i = embed j → i=j := by
  obtain ⟨rep,h,z⟩ := inventory cop k a p b
  refine ⟨fun i => run f init (rep i),?_⟩
  intro i j e
  dsimp only at e
  apply z
  intro w s
  have check (l) : P (run f (run f init (rep l)) w) ↔
      D (divisor r d k) a (w ++ (rep l ++ p)) := by
    have bound : PrefixLE b (value a ((w ++ rep l) ++ p)) := by
      rw [join]
      exact RadixReader.later b _ _ (h l).2.1 w
    rw [←append]
    apply (correct _ (merge s (h l).1) bound).trans
    rw [join]
  apply (check _).symm.trans
  apply Iff.trans _ (check _)
  rw [e]

#print axioms start
#print axioms inventory
#print axioms minimum

structure Machine (r m : Body) (n : Nat) where
  edge : Letter r → Fin n → Fin n
  accept : Fin n
  spec : ∀ a : Lead r, ∀ w, run edge (edge a.val accept) w = accept ↔ D m a w

def initial (r d : Body) : Machine r (.app d) (rank (.app d)) :=
  ⟨RadixReader.advance,index (home d),RadixReader.finite d⟩

def lower (z : Fin n) : Fin (n+1) → Fin n
  | ⟨0,_⟩ => z
  | ⟨i+1,h⟩ => ⟨i,Nat.lt_of_succ_lt_succ h⟩

private def finalIndex (n : Nat) : Fin (n+1) := ⟨0,Nat.succ_pos _⟩

def edge (M : Machine r m n) (c : Letter r) (i : Fin (n+1)) : Fin (n+1) :=
  letI : DecidableEq Body := bodyEq
  if c.val=.x ∧ lower M.accept i = M.accept then finalIndex n
  else (M.edge c (lower M.accept i)).succ

theorem split_spec (M : Machine r m n) (a : Lead r) (w : List (Letter r)) :
    lower M.accept (run (edge M) (edge M a.val (finalIndex n)) w) =
      run M.edge (M.edge a.val M.accept) w ∧
    (run (edge M) (edge M a.val (finalIndex n)) w = finalIndex n ↔ D (scale r m) a w) := by
  have src : edge M a.val (finalIndex n) = (M.edge a.val M.accept).succ := by
    unfold edge
    split
    next h => exact False.elim (a.property h.1)
    next => rfl
  rw [src]
  induction w with
  | nil =>
    refine ⟨rfl,?_,?_⟩
    · intro e
      exact False.elim (Nat.noConfusion (congrArg Fin.val e : (M.edge a.val M.accept).val.succ = 0))
    · intro h
      exact False.elim (small a.val a.property m h)
  | cons c w ih =>
    rw [run]
    rw [edge,ih.1]
    split
    next p =>
      have h : D (scale r m) a (c::w) := by
        have eq : c = zero r := Subtype.ext p.1
        rw [eq]
        exact (last_zero _ _ _).mpr ((M.spec a w).mp p.2)
      exact ⟨((M.spec a _).mpr (strip h)).symm,⟨fun _=>h,fun _=>rfl⟩⟩
    next p =>
      refine ⟨rfl,?_,?_⟩
      · intro e
        exact False.elim (Nat.noConfusion (congrArg Fin.val e :
          (M.edge c (run M.edge (M.edge a.val M.accept) w)).val.succ = 0))
      intro h
      cases bodyEq c.val .x with
      | isFalse ne => exact False.elim (nonzero _ _ _ _ ne h)
      | isTrue e =>
        have eq : c = zero r := Subtype.ext e
        rw [eq] at h
        exact False.elim (p ⟨e,(M.spec _ _).mpr ((last_zero _ _ _).mp h)⟩)

def lift (M : Machine r m n) : Machine r (scale r m) (n+1) :=
  ⟨edge M,finalIndex n,fun a w => (split_spec M a w).2⟩

def compile (r d : Body) : (k : Nat) → Machine r (divisor r d k) (rank (.app d)+k)
  | 0 => initial r d
  | k+1 => lift (compile r d k)

def test (M : Machine r m n) (a : Lead r) (w : List (Letter r)) :=
  decide (run M.edge (M.edge a.val M.accept) w = M.accept)

theorem test_iff (M : Machine r m n) (a : Lead r) (w : List (Letter r)) :
    test M a w = true ↔ D m a w := by
  apply Iff.trans _ (M.spec a w)
  exact ⟨of_decide_eq_true,decide_eq_true⟩

#print axioms initial
#print axioms split_spec
#print axioms lift
#print axioms compile
#print axioms test_iff

theorem slots_needed (cop : Coprime r d) (k : Nat) (a : Lead r) (p : List (Letter r))
    (b : Body) {n : Nat} (f : Letter r → Fin n → Fin n) (init : Fin n) (P : Fin n → Prop)
    (correct : ∀ u, Tiny u → PrefixLE b (value a (u ++ p)) →
      (P (run f init u) ↔ D (divisor r d k) a (u ++ p))) :
    (rank (.app d)+k) ≤ n := by
  obtain ⟨e,inj⟩ := minimum cop k a p b f init P correct
  rcases Nat.lt_or_ge n ((rank (.app d)+k)) with l|l
  · let liftIndex : Nat → Fin ((rank (.app d)+k)) := fun i =>
      if h : i ≤ n then ⟨i,Nat.le_trans (Nat.succ_le_succ h) l⟩ else ⟨n,l⟩
    have idx (i : Nat) (hi : i ≤ n) : (liftIndex i).val = i := by
      unfold liftIndex;rw [dif_pos hi]
    obtain ⟨i,j,g,t,u⟩ := PrimeOrbit.pigeon n (fun i => (e (liftIndex i)).val)
      (fun _ _ => Fin.isLt _)
    have q := congrArg Fin.val (inj (liftIndex i) (liftIndex j) (Fin.ext u))
    rw [idx i (Nat.le_trans (Nat.le_of_lt g) t),idx j t] at q
    exact False.elim (Nat.ne_of_lt g q)
  exact l


-- Decimal modulus 300. Test 300, 30, 310, 900, 100.
private def eight := PrimeOrbit.body 8
private def three : Lead eight := ⟨⟨.app double,⟨PrimeOrbit.body 6,rfl⟩⟩,fun q=>nomatch q⟩
private def nine : Lead eight := ⟨RadixPhase.top _,fun q=>nomatch q⟩
private theorem check_coprime : Coprime eight double := rfl
#eval let f := test (compile eight double 2)
      let z := zero eight
      (rank (divisor eight double 2), rank (.app double)+2, f three [z,z], f three [z],
       f three [z,one _],f nine [z,z],f (first _) [z,z])
#print axioms slots_needed
#print axioms check_coprime
end FreeProofAction.RadixChain
