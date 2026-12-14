import RadixChain
/- For B≥2, m positive coprime to B, h a nonunit divisor of B:
   m h B^k admits a minimal m+1+k state machine. Upper construction
   also works when h=1, without a minimality claim in that case.
   Input stored in reverse list order, read from the leading digit. -/
set_option autoImplicit false
namespace FreeProofAction.RadixPartial
open ActionPrimes
open RadixPhase (Letter Lead value run append base digit first)
open RadixReader (Tiny Coprime zero one merge reach step inject separate)

open RadixChain (scale D last_zero nonzero strip Examples Machine initial lower lift test)
variable {r d m h : Body} {n : Nat}

def mix (m h : Body) := substituteArrow m h

theorem both (cop : Coprime r d) (hv : FactorsInto h (base r)) (t : Body) :
    FactorsInto (mix (.app d) h) t ↔ FactorsInto (.app d) t ∧ FactorsInto h t := by
  constructor
  · intro x
    exact ⟨factors_trans ⟨h,rfl⟩ x, factors_trans ⟨.app d, scale_comm _ _⟩ x⟩
  rintro ⟨x,g,e⟩
  rw [←e] at x
  obtain ⟨s,p⟩ := hv
  have c : FactorsInto (.app d) g := by
    apply RadixReader.unscale cop
    rw [←p,substitute_assoc,scale_comm s g,←substitute_assoc]
    exact factor_scale_right_body x s
  obtain ⟨z,q⟩ := c
  exact ⟨z,by unfold mix; rw [scale_comm (.app d) h,substitute_assoc,q,e]⟩

theorem digit_iff (cop : Coprime r d) (hv : FactorsInto h (base r))
    (a : Lead r) (w : List (Letter r)) (c : Letter r) :
    D (mix (.app d) h) a (c::w) ↔ D (.app d) a (c::w) ∧ FactorsInto h c.val := by
  apply (both cop hv _).trans
  have j := factor_scale_right_body hv (value a w)
  exact ⟨fun x => ⟨x.1,factor_suffix_body (splice_comm _ c.val) j x.2⟩,
    fun x => ⟨x.1,factor_splice_body x.2 j⟩⟩

theorem unlock (cop : Coprime r d) (hv : FactorsInto h (base r))
    (a : Lead r) (w : List (Letter r)) :
    D (mix (.app d) h) a (zero r::w) ↔ D (.app d) a w := by
  apply (both cop hv _).trans
  refine ⟨fun x => RadixReader.unscale cop x.1,fun x => ⟨?_,factor_scale_right_body hv _⟩⟩
  change FactorsInto (.app d) (substituteArrow (base r) (value a w))
  rw [scale_comm]
  exact factor_scale_right_body x _

theorem miss (cop : Coprime r d) (hv : FactorsInto h (base r)) (hu : h ≠ unit)
    (a : Lead r) (w : List (Letter r)) : ¬ D (mix (.app d) h) a (one r::w) := by
  intro x
  obtain ⟨_,e⟩ := ((digit_iff cop hv a w (one r)).mp x).2
  exact hu (product_unit_left_body e)

private def finalIndex (n : Nat) : Fin (n+1) := ⟨0,Nat.succ_pos _⟩

def edge (M : Machine r m n) (h : Body) (c : Letter r) (i : Fin (n+1)) : Fin (n+1) :=
  letI := factorDecision h c.val
  let old := M.edge c (lower M.accept i)
  if old = M.accept ∧ FactorsInto h c.val then finalIndex n else old.succ

theorem edge_spec (M : Machine r m n) (h : Body) (c : Letter r) (i : Fin (n+1)) :
    lower M.accept (edge M h c i) = M.edge c (lower M.accept i) ∧
    (edge M h c i = finalIndex n ↔ M.edge c (lower M.accept i) = M.accept ∧ FactorsInto h c.val) := by
  unfold edge
  dsimp only
  split
  next p => exact ⟨p.1.symm, fun _ => p,fun _ => rfl⟩
  next p =>
    refine ⟨rfl, ?_, fun x => False.elim (p x)⟩
    intro e
    exact False.elim (Nat.noConfusion (congrArg Fin.val e :
      (M.edge c (lower M.accept i)).val.succ = 0))

theorem split_spec (cop : Coprime r d) (hv : FactorsInto h (base r))
    (M : Machine r (.app d) n) (a : Lead r) (w : List (Letter r)) :
    lower M.accept (run (edge M h) (edge M h a.val (finalIndex n)) w) =
      run M.edge (M.edge a.val M.accept) w ∧
    (run (edge M h) (edge M h a.val (finalIndex n)) w = finalIndex n ↔ D (mix (.app d) h) a w) := by
  induction w with
  | nil =>
    refine ⟨(edge_spec M h a.val _).1,?_⟩
    apply (edge_spec M h a.val _).2.trans
    apply Iff.trans _ (both cop hv _).symm
    exact ⟨fun x => ⟨(M.spec a []).mp x.1,x.2⟩,fun x => ⟨(M.spec a []).mpr x.1,x.2⟩⟩
  | cons c w ih =>
    rw [run]
    constructor
    · rw [(edge_spec M h c _).1, ih.1];rfl
    apply (edge_spec M h c _).2.trans
    rw [ih.1]
    apply Iff.trans _ (digit_iff cop hv a w c).symm
    exact ⟨fun x => ⟨(M.spec a (c::w)).mp x.1,x.2⟩,fun x => ⟨(M.spec a (c::w)).mpr x.1,x.2⟩⟩

def divisor (r d h : Body) : Nat → Body
  | 0 => mix (.app d) h
  | k+1 => scale r (divisor r d h k)

def compile (cop : Coprime r d) (hv : FactorsInto h (base r)) :
    (k : Nat) → Machine r (divisor r d h k) (rank (.app d)+1+k)
  | 0 => ⟨edge (initial r d) h,finalIndex _,fun a w=> (split_spec cop hv _ a w).2⟩
  | k+1 => lift (compile cop hv k)

#print axioms both
#print axioms digit_iff
#print axioms unlock
#print axioms miss
#print axioms edge_spec
#print axioms split_spec
#print axioms compile
private theorem join {T : Type} (u v w : List T) : (u ++ v) ++ w = u ++ (v ++ w) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons a) ih

private theorem later (b : Body) (a : Lead r) (w : List (Letter r)) (h : PrefixLE b (value a w))
    (c : Letter r) : PrefixLE b (value a (c::w)) :=
  RadixReader.later b a w h [c]

-- A witness that belongs to one layer but not its successor, for every
-- cutoff and every initial prefix. Only digits 0,1 need be appended.
theorem fresh (cop : Coprime r d) (hv : FactorsInto h (base r)) (hu : h ≠ unit) (k : Nat) (a : Lead r) (p : List (Letter r)) (b : Body) :
    ∃ w, Tiny w ∧ PrefixLE b (value a (w ++ p)) ∧ D (divisor r d h k) a (w ++ p) ∧
      ¬D (divisor r d h (k+1)) a (w ++ p) := by
  induction k with
  | zero =>
    let last : Slot d := ⟨d,prefix_refl _⟩
    obtain ⟨u,_,e⟩ := RadixReader.undo cop last
    obtain ⟨w,t,l,h⟩ := reach cop a p b (run step last u)
    refine ⟨zero r :: one r :: w,Tiny.z (Tiny.o t),later b a _ (later b a _ l _) _,?_,
      fun q => miss cop hv hu a (w ++ p) ((last_zero _ _ _).mp q)⟩
    apply (unlock cop hv a (one r :: (w ++ p))).mpr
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


theorem start (cop : Coprime r d) (hv : FactorsInto h (base r)) (hu : h ≠ unit) (a : Lead r) (p : List (Letter r)) (b : Body) :
    Examples (mix (.app d) h) (rank (.app d)+1) a p b := by
  obtain ⟨rep,hh⟩ := choose (rank (.app d)) (fun i u => Tiny u ∧
    PrefixLE b (value a (u ++ p)) ∧
    run step (state d a.val.val) (u ++ p) = place d i)
    (fun i => reach cop a p b (place d i))
  obtain ⟨u,t,l,y,z⟩ := fresh cop hv hu 0 a p b
  refine ⟨grow u (fun i => one r :: rep i),?_,?_⟩
  · rintro ⟨i,g⟩
    cases i with
    | zero => exact ⟨t,l,z⟩
    | succ i =>
      obtain ⟨v,e,_⟩ := hh ⟨i,Nat.lt_of_succ_lt_succ g⟩
      exact ⟨Tiny.o v,later b a _ e _,nonzero _ _ _ (one r) (fun q=>nomatch q)⟩
  have distinct (i j : Fin (rank (.app d)))
      (e : ∀ w, Tiny w → (D (.app d) a (w ++ ((one r::rep i) ++ p)) ↔
        D (.app d) a (w ++ ((one r::rep j) ++ p)))) : i=j := by
    obtain ⟨w,s,z⟩ := separate cop (step (one r) (place d j))
    have check (l : Fin (rank (.app d))) :
        D (.app d) a (w ++ ((one r::rep l) ++ p)) ↔
          step (one r) (place d l) = step (one r) (place d j) := by
      apply (RadixReader.exact_test d _ _).symm.trans
      rw [append]
      change marked (run step (step (one r) (run step (state d a.val.val) (rep l ++ p))) w) ↔ _
      rw [(hh l).2.2]
      exact z _
    have k := congrArg index (inject cop _ _ _ ((check i).mp ((e w s).mpr ((check j).mpr rfl))))
    rw [(size d).1,(size d).1] at k
    exact k
  rintro ⟨i,g⟩ ⟨j,q⟩ e
  cases i <;> cases j
  · rfl
  · next j => exact False.elim (miss cop hv hu a (rep ⟨j,Nat.lt_of_succ_lt_succ q⟩ ++ p) ((e [] Tiny.nil).mp y))
  · next i => exact False.elim (miss cop hv hu a (rep ⟨i,Nat.lt_of_succ_lt_succ g⟩ ++ p) ((e [] Tiny.nil).mpr y))
  · next i j =>
      have v := distinct ⟨i,Nat.lt_of_succ_lt_succ g⟩ ⟨j,Nat.lt_of_succ_lt_succ q⟩ (fun w tw =>
        (unlock cop hv _ _).symm.trans ((e (zero r::w) (Tiny.z tw)).trans (unlock cop hv _ _)))
      exact Fin.ext (congrArg Nat.succ (congrArg Fin.val v))

#print axioms fresh
theorem inventory (cop : Coprime r d) (hv : FactorsInto h (base r)) (hu : h ≠ unit) (k : Nat) (a : Lead r) (p : List (Letter r)) (b : Body) :
    Examples (divisor r d h k) (rank (.app d)+1+k) a p b := by
  induction k with
  | zero => exact start cop hv hu a p b
  | succ k ih =>
    obtain ⟨w,t,l,y,z⟩ := fresh cop hv hu (k+1) a p b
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

theorem minimum (cop : Coprime r d) (hv : FactorsInto h (base r)) (hu : h ≠ unit) (k : Nat) (a : Lead r) (p : List (Letter r))
    (b : Body) {A : Type} (f : Letter r → A → A) (init : A) (P : A → Prop)
    (correct : ∀ u, Tiny u → PrefixLE b (value a (u ++ p)) →
      (P (run f init u) ↔ D (divisor r d h k) a (u ++ p))) :
    ∃ embed : Fin (rank (.app d)+1+k) → A, ∀ i j, embed i = embed j → i=j := by
  obtain ⟨rep,hh,z⟩ := inventory cop hv hu k a p b
  refine ⟨fun i => run f init (rep i),?_⟩
  intro i j e
  dsimp only at e
  apply z
  intro w s
  have check (l) : P (run f (run f init (rep l)) w) ↔
      D (divisor r d h k) a (w ++ (rep l ++ p)) := by
    have bound : PrefixLE b (value a ((w ++ rep l) ++ p)) := by
      rw [join]
      exact RadixReader.later b _ _ (hh l).2.1 w
    rw [←append]
    apply (correct _ (merge s (hh l).1) bound).trans
    rw [join]
  apply (check _).symm.trans
  apply Iff.trans _ (check _)
  rw [e]

#print axioms start
#print axioms inventory
#print axioms minimum
theorem slots_needed (cop : Coprime r d) (hv : FactorsInto h (base r)) (hu : h ≠ unit) (k : Nat) (a : Lead r) (p : List (Letter r))
    (b : Body) {n : Nat} (f : Letter r → Fin n → Fin n) (init : Fin n) (P : Fin n → Prop)
    (correct : ∀ u, Tiny u → PrefixLE b (value a (u ++ p)) →
      (P (run f init u) ↔ D (divisor r d h k) a (u ++ p))) :
    (rank (.app d)+1+k) ≤ n := by
  obtain ⟨e,inj⟩ := minimum cop hv hu k a p b f init P correct
  rcases Nat.lt_or_ge n ((rank (.app d)+1+k)) with l|l
  · let liftIndex : Nat → Fin ((rank (.app d)+1+k)) := fun i =>
      if h : i ≤ n then ⟨i,Nat.le_trans (Nat.succ_le_succ h) l⟩ else ⟨n,l⟩
    have idx (i : Nat) (hi : i ≤ n) : (liftIndex i).val = i := by
      unfold liftIndex;rw [dif_pos hi]
    obtain ⟨i,j,g,t,u⟩ := PrimeOrbit.pigeon n (fun i => (e (liftIndex i)).val)
      (fun _ _ => Fin.isLt _)
    have q := congrArg Fin.val (inj (liftIndex i) (liftIndex j) (Fin.ext u))
    rw [idx i (Nat.le_trans (Nat.le_of_lt g) t),idx j t] at q
    exact False.elim (Nat.ne_of_lt g q)
  exact l


#print axioms slots_needed

-- Decimal modulus 60. Test 60, 6, 120, 90, 30, 601.
private def eight := PrimeOrbit.body 8
private def three : Lead eight := ⟨⟨.app double,⟨PrimeOrbit.body 6,rfl⟩⟩,fun q=>nomatch q⟩
private def six : Lead eight := ⟨⟨PrimeOrbit.body 6,⟨PrimeOrbit.body 3,rfl⟩⟩,fun q=>nomatch q⟩
private def two : Letter eight := ⟨double,⟨PrimeOrbit.body 7,rfl⟩⟩
private def nine : Lead eight := ⟨RadixPhase.top _,fun q=>nomatch q⟩
private theorem coprime : Coprime eight double := rfl
private theorem divides : FactorsInto double (base eight) := ⟨PrimeOrbit.body 5,rfl⟩
private theorem empty (w : List (Letter eight)) : w ++ [] = w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact congrArg (List.cons x) ih
theorem sixty {n : Nat} (f : Letter eight → Fin n → Fin n) (i : Fin n) (P : Fin n → Prop)
    (ok : ∀ u, Tiny u → (P (run f i u) ↔ D (PrimeOrbit.body 60) six u)) : 5 ≤ n :=
  slots_needed coprime divides (fun x=>nomatch x) 1 six [] .x f i P
    (fun u t _ => by rw [empty];exact ok u t)
#eval let f := test (compile coprime divides 1)
      let z := zero eight
      (rank (divisor eight double double 1),rank (.app double)+1+1,
       f six [z],f six [],f (first _) [z,two],f nine [z],f three [z],f six [one _,z])
#print axioms sixty
end FreeProofAction.RadixPartial
