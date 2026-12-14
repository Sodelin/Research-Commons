import RadixWords
set_option autoImplicit false
namespace FreeProofAction.RadixReader
open ActionPrimes
open RadixPhase (Letter Lead value run append base digit first shift)
open BinaryPhase (difference)

variable {r d : Body}

def Coprime (r d : Body) := bodyGCD (.app d) (base r) = unit
def zero (r : Body) : Letter r := home _
def one (r : Body) : Letter r := (first r).val
def step (b : Letter r) (s : Slot d) := state d (digit b s.val)

inductive Tiny : List (Letter r) → Prop
  | nil : Tiny []
  | z {w} : Tiny w → Tiny (zero r :: w)
  | o {w} : Tiny w → Tiny (one r :: w)

theorem merge {w v : List (Letter r)} (h : Tiny w) (g : Tiny v) : Tiny (w ++ v) := by
  induction h with
  | nil => exact g
  | z _ ih => exact Tiny.z ih
  | o _ ih => exact Tiny.o ih

private theorem lift {u v : Body} (b : Letter r) (e : state d u = state d v) :
    state d (digit b u) = state d (digit b v) := by
  have f (a t : Body) (h : state d (splice a t) = state d a) :
      state d (digit b (splice a t)) = state d (digit b a) := by
    rw [← shift]
    apply (difference _ _).mpr
    rw [scale_comm]
    exact factor_scale_right_body ((difference _ _).mp h) _
  rcases cut_compare u v with ⟨t,h⟩ | ⟨t,h⟩
  · rw [← (cut_iff_splice _ _ _).mp h] at e ⊢
    exact (f u t e.symm).symm
  rw [← (cut_iff_splice _ _ _).mp h] at e ⊢
  exact f v t e

theorem trace (d : Body) (a : Lead r) (w : List (Letter r)) :
    run step (state d a.val.val) w = state d (value a w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [run,ih]
    exact lift b (reaches _)

theorem exact_test (d : Body) (a : Lead r) (w : List (Letter r)) :
    marked (run step (state d a.val.val) w) ↔ FactorsInto (.app d) (value a w) := by
  rw [trace]
  exact (observe _ _).trans (entails_iff _ _)

theorem unscale (cop : Coprime r d) {t : Body}
    (h : FactorsInto (.app d) (substituteArrow (base r) t)) : FactorsInto (.app d) t := by
  have q := bodyGCD_transport (.app d) (base r) (.app d) t ⟨t,rfl⟩ h
  unfold Coprime at cop
  rw [cop] at q
  change FactorsInto (.app d) (splice t .x) at q
  rwa [splice_zero_right] at q

theorem inject (cop : Coprime r d) (b : Letter r) (s t : Slot d)
    (h : step b s = step b t) : s=t := by
  have f (a u : Body) (e : state d (digit b (splice a u)) = state d (digit b a)) :
      state d (splice a u) = state d a := by
    rw [← shift] at e
    exact (difference _ _).mpr (unscale cop ((difference _ _).mp e))
  rw [← reaches s,← reaches t]
  unfold step at h
  rcases cut_compare s.val t.val with ⟨u,k⟩ | ⟨u,k⟩
  · rw [← (cut_iff_splice _ _ _).mp k] at h ⊢
    exact (f _ _ h.symm).symm
  rw [← (cut_iff_splice _ _ _).mp k] at h ⊢
  exact f _ _ h

theorem unroll (cop : Coprime r d) (w : List (Letter r)) (s t : Slot d)
    (h : run step s w = run step t w) : s=t := by
  induction w with
  | nil => exact h
  | cons b w ih => exact ih (inject cop b _ _ h)

private def zeros (r : Body) : Body → List (Letter r)
  | .x => []
  | .app w => zero r :: zeros r w

private theorem tiny (r u : Body) : Tiny (zeros r u) := by
  induction u with
  | x => exact Tiny.nil
  | app u ih => exact Tiny.z ih

private theorem walk (r u : Body) (s : Slot d) :
    run step s (zeros r u) = interpret (step (zero r)) s u := by
  induction u with
  | x => rfl
  | app u ih => exact congrArg (step (zero r)) ih

theorem undo (cop : Coprime r d) (s : Slot d) :
    ∃ w : List (Letter r), Tiny w ∧ step (zero r) (run step s w) = s := by
  obtain ⟨i,_,k,_,_,_,e⟩ := PrimeOrbit.loops (step (zero r)) s index (fun u v h =>
    ((size d).2 u).symm.trans ((congrArg (place d) h).trans ((size d).2 v)))
  rw [splice_comm,interpret_splice] at e
  refine ⟨zeros r k,tiny _ _,?_⟩
  rw [walk]
  apply unroll cop (zeros r (PrimeOrbit.body i))
  rw [walk,walk]
  exact e

theorem emulate (cop : Coprime r d) (s : Slot d) (u : Body) :
    ∃ w : List (Letter r), Tiny w ∧ run step s w = interpret tick s u := by
  induction u with
  | x => exact ⟨[],Tiny.nil,rfl⟩
  | app u ih =>
    obtain ⟨w,t,h⟩ := ih
    obtain ⟨v,z,e⟩ := undo cop (run step s w)
    refine ⟨one r :: (v ++ w),Tiny.o (merge z t),?_⟩
    rw [run,append]
    exact congrArg tick (e.trans h)

theorem complete (cop : Coprime r d) (s : Slot d) :
    ∃ w : List (Letter r), Tiny w ∧ run step s w = home d := by
  obtain ⟨l,k⟩ := s.property
  obtain ⟨w,t,h⟩ := emulate cop s (.app l)
  refine ⟨w,t,h.trans ?_⟩
  have j : splice (.app l) s.val = .app d := congrArg Body.app ((splice_comm l _).trans k)
  calc
    _ = interpret tick (state d s.val) (.app l) := congrArg (fun t => interpret tick t (.app l)) (reaches s).symm
    _ = state d (.app d) := by unfold state;rw [← interpret_splice,j]
    _ = home d := Subtype.ext ((observe d _).mpr (propagate (factors_refl_body _)))

theorem separate (cop : Coprime r d) (s : Slot d) :
    ∃ w : List (Letter r), Tiny w ∧ ∀ t : Slot d, marked (run step t w) ↔ t=s := by
  obtain ⟨w,g,e⟩ := complete cop s
  refine ⟨w,g,fun t => ⟨fun h => unroll cop w t s ((Subtype.ext h : run step t w = home d).trans e.symm),?_⟩⟩
  intro h
  rw [h,e]
  rfl

theorem connect (cop : Coprime r d) (s t : Slot d) :
    ∃ w : List (Letter r), Tiny w ∧ run step s w = t := by
  obtain ⟨w,g,e⟩ := complete cop s
  obtain ⟨u,h,q⟩ := emulate cop (home d) t.val
  refine ⟨u ++ w,merge h g,?_⟩
  rw [append,e,q]
  exact reaches _

#print axioms merge
#print axioms trace
#print axioms exact_test
#print axioms unscale
#print axioms inject
#print axioms unroll
#print axioms undo
#print axioms emulate
#print axioms complete
#print axioms separate
#print axioms connect

private theorem join {T : Type} (u v w : List T) : (u ++ v) ++ w = u ++ (v ++ w) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons a) ih

theorem later (b : Body) (a : Lead r) (w : List (Letter r)) (h : PrefixLE b (value a w))
    (v : List (Letter r)) : PrefixLE b (value a (v ++ w)) := by
  cases v with
  | nil => exact h
  | cons u v =>
    obtain ⟨l,e⟩ := RadixPhase.grows a (u::v) w (fun q=>nomatch q)
    exact prefix_trans_body h ⟨.app l,e⟩

private theorem large (b : Body) (a : Lead r) (w : List (Letter r)) :
    PrefixLE b (value a (zeros r b ++ w)) := by
  induction b with
  | x => exact zero_prefix _
  | app b ih =>
    obtain ⟨l,e⟩ := RadixPhase.up (RadixPhase.positive a (zeros r b ++ w)) (zero r)
    obtain ⟨t,f⟩ := ih
    refine ⟨splice t l,?_⟩
    change Body.app (splice b (splice t l)) = _
    rw [←splice_assoc,f]
    exact (splice_right_app _ _).symm.trans e

-- Even a prescribed prefix leaves enough freedom to reach every residue,
-- above an arbitrary numeric cutoff, using only the two smallest symbols.
theorem reach (cop : Coprime r d) (a : Lead r) (p : List (Letter r))
    (b : Body) (s : Slot d) :
    ∃ u, Tiny u ∧ PrefixLE b (value a (u ++ p)) ∧
      run step (state d a.val.val) (u ++ p) = s := by
  obtain ⟨w,h,e⟩ := connect cop (run step (state d a.val.val) (zeros r b ++ p)) s
  refine ⟨w ++ zeros r b,merge h (tiny _ _),?_⟩
  rw [join]
  exact ⟨later b _ _ (large b a p) w,by rw [append];exact e⟩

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

theorem minimum (cop : Coprime r d) (a : Lead r) (p : List (Letter r))
    (b : Body) {A : Type} (f : Letter r → A → A) (init : A) (P : A → Prop)
    (correct : ∀ u, Tiny u → PrefixLE b (value a (u ++ p)) →
      (P (run f init u) ↔ FactorsInto (.app d) (value a (u ++ p)))) :
    ∃ embed : Fin (rank (.app d)) → A, ∀ i j, embed i = embed j → i=j := by
  obtain ⟨rep,h⟩ := choose (rank (.app d)) (fun i u => Tiny u ∧
    PrefixLE b (value a (u ++ p)) ∧
    run step (state d a.val.val) (u ++ p) = place d i)
    (fun i => reach cop a p b (place d i))
  refine ⟨fun i => run f init (rep i),?_⟩
  intro i j e
  dsimp only at e
  obtain ⟨w,s,z⟩ := separate cop (place d j)
  have check (l : Fin (rank (.app d))) :
      P (run f (run f init (rep l)) w) ↔ place d l = place d j := by
    have bound : PrefixLE b (value a ((w ++ rep l) ++ p)) := by
      rw [join]
      exact later b _ _ (h l).2.1 w
    rw [←append]
    apply (correct _ (merge s (h l).1) bound).trans
    rw [join]
    apply (exact_test _ _ _).symm.trans
    rw [append,(h l).2.2]
    exact z _
  have k := congrArg index ((check i).mp (by rw [e];exact (check j).mpr rfl))
  rw [(size d).1,(size d).1] at k
  exact k

#print axioms later
#print axioms reach
#print axioms minimum

def advance (b : Letter r) (i : Fin (rank (.app d))) :=
  index (step b (place d i))

theorem finite (d : Body) (a : Lead r) (w : List (Letter r)) :
    run (advance (d:=d)) (advance a.val (index (home d))) w = index (home d) ↔
      FactorsInto (.app d) (value a w) := by
  have t : run (advance (d:=d)) (advance a.val (index (home d))) w =
      index (run step (state d a.val.val) w) := by
    induction w with
    | nil =>
      rw [run,run,advance,(size d).2]
      change index (state d (splice a.val.val (substituteArrow (base r) .x))) = _
      rw [mul_zero_right,splice_zero_right]
    | cons b w ih =>
      rw [run,ih,advance,(size d).2]
      rfl
  rw [t]
  apply Iff.trans _ (exact_test _ _ _)
  constructor
  · intro k
    have h := congrArg (place d) k
    rw [(size d).2,(size d).2] at h
    rw [h]
    rfl
  · intro k
    exact congrArg index (Subtype.ext k)

theorem slots_needed (cop : Coprime r d) (a : Lead r) (p : List (Letter r))
    (b : Body) {n : Nat} (f : Letter r → Fin n → Fin n) (init : Fin n) (P : Fin n → Prop)
    (correct : ∀ u, Tiny u → PrefixLE b (value a (u ++ p)) →
      (P (run f init u) ↔ FactorsInto (.app d) (value a (u ++ p)))) :
    rank (.app d) ≤ n := by
  obtain ⟨e,inj⟩ := minimum cop a p b f init P correct
  rcases Nat.lt_or_ge n (rank (.app d)) with l|l
  · let liftIndex : Nat → Fin (rank (.app d)) := fun i =>
      if h : i ≤ n then ⟨i,Nat.le_trans (Nat.succ_le_succ h) l⟩ else ⟨n,l⟩
    have idx (i : Nat) (hi : i ≤ n) : (liftIndex i).val = i := by
      unfold liftIndex;rw [dif_pos hi]
    obtain ⟨i,j,g,t,u⟩ := PrimeOrbit.pigeon n (fun i => (e (liftIndex i)).val)
      (fun _ _ => Fin.isLt _)
    have q := congrArg Fin.val (inj (liftIndex i) (liftIndex j) (Fin.ext u))
    rw [idx i (Nat.le_trans (Nat.le_of_lt g) t),idx j t] at q
    exact False.elim (Nat.ne_of_lt g q)
  exact l

-- Decimal radix and composite modulus nine: 11, 111111111 and 901.
private def eight := PrimeOrbit.body 8
private def nine : Lead eight := ⟨RadixPhase.top _,fun q=>nomatch q⟩
private def dec (a : Lead eight) (w : List (Letter eight)) :=
  (run (advance (d:=eight)) (advance a.val (index (home eight))) w).val
#eval (dec (first _) [one _],dec (first _) (List.replicate 8 (one _)),dec nine [one _, zero _])

#print axioms finite
#print axioms slots_needed
end FreeProofAction.RadixReader
