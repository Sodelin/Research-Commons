import BinaryLoop
set_option autoImplicit false
namespace FreeProofAction.OddObserver
open ActionPrimes
open BinaryPhase (digit run value append difference shift)
variable {d : Body}

-- One slot per residue. No primality hypothesis on the modulus.
def step (b : Bool) (s : Slot d) := state d (digit b s.val)
def Odd (d : Body) := ¬ FactorsInto double (.app d)

private theorem lift {u v : Body} (b : Bool) (e : state d u = state d v) :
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

theorem trace (d : Body) (w : List Bool) :
    run step (state d unit) w = state d (value w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [run,ih]
    exact lift b (reaches _)

theorem exact_test (d : Body) (w : List Bool) :
    marked (run step (state d unit) w) ↔ FactorsInto (.app d) (value w) := by
  rw [trace]
  exact (observe _ _).trans (entails_iff _ _)

theorem halve (odd : Odd d) {t : Body}
    (h : FactorsInto (.app d) (substituteArrow double t)) : FactorsInto (.app d) t := by
  let E := euclidBodyData (.app d) double (fun q=>nomatch q)
  have q := E.transport (.app d) t ⟨t,rfl⟩ h
  rcases double_irreducible.2.2 E.g E.right with e|e
  · rw [e] at q
    change FactorsInto (.app d) (splice t .x) at q
    rwa [splice_zero_right] at q
  exact False.elim (odd (e ▸ E.left))

theorem inject (odd : Odd d) (b : Bool) (s t : Slot d)
    (h : step b s = step b t) : s=t := by
  have f (a u : Body) (e : state d (digit b (splice a u)) = state d (digit b a)) :
      state d (splice a u) = state d a := by
    rw [← shift] at e
    exact (difference _ _).mpr (halve odd ((difference _ _).mp e))
  rw [← reaches s,← reaches t]
  unfold step at h
  rcases cut_compare s.val t.val with ⟨u,k⟩ | ⟨u,k⟩
  · rw [← (cut_iff_splice _ _ _).mp k] at h ⊢
    exact (f _ _ h.symm).symm
  rw [← (cut_iff_splice _ _ _).mp k] at h ⊢
  exact f _ _ h

theorem unroll (odd : Odd d) (w : List Bool) (s t : Slot d)
    (h : run step s w = run step t w) : s=t := by
  induction w with
  | nil => exact h
  | cons b w ih => exact ih (inject odd b _ _ h)

private def zeros : Body → List Bool
  | .x => []
  | .app w => false :: zeros w

private theorem walk (u : Body) (s : Slot d) : run step s (zeros u) = interpret (step false) s u := by
  induction u with
  | x => rfl
  | app u ih => exact congrArg (step false) ih

theorem undo (odd : Odd d) (s : Slot d) : ∃ w, step false (run step s w) = s := by
  obtain ⟨i,_,k,_,_,_,e⟩ := PrimeOrbit.loops (step false) s index (fun u v h =>
    ((size d).2 u).symm.trans ((congrArg (place d) h).trans ((size d).2 v)))
  rw [splice_comm,interpret_splice] at e
  refine ⟨zeros k,?_⟩
  rw [walk]
  apply unroll odd (zeros (PrimeOrbit.body i))
  rw [walk,walk]
  exact e

theorem emulate (odd : Odd d) (s : Slot d) (u : Body) :
    ∃ w, run step s w = interpret tick s u := by
  induction u with
  | x => exact ⟨[],rfl⟩
  | app u ih =>
    obtain ⟨w,h⟩ := ih
    obtain ⟨v,e⟩ := undo odd (run step s w)
    refine ⟨true :: (v ++ w),?_⟩
    rw [run,append]
    exact congrArg tick (e.trans h)

theorem complete (odd : Odd d) (s : Slot d) : ∃ w, run step s w = home d := by
  obtain ⟨l,k⟩ := s.property
  obtain ⟨w,h⟩ := emulate odd s (.app l)
  refine ⟨w,h.trans ?_⟩
  have j : splice (.app l) s.val = .app d := congrArg Body.app ((splice_comm l _).trans k)
  calc
    _ = interpret tick (state d s.val) (.app l) := congrArg (fun t => interpret tick t (.app l)) (reaches s).symm
    _ = state d (.app d) := by unfold state;rw [← interpret_splice,j]
    _ = home d := Subtype.ext ((observe d _).mpr (propagate (factors_refl_body _)))

#print axioms trace
#print axioms exact_test
#print axioms halve
#print axioms inject
#print axioms unroll
#print axioms undo
#print axioms emulate
#print axioms complete

-- The accepting word for s doubles as a separating continuation against
-- every other slot, not only a particular opponent.
theorem separate (odd : Odd d) (s : Slot d) :
    ∃ w, ∀ t : Slot d, marked (run step t w) ↔ t=s := by
  obtain ⟨w,e⟩ := complete odd s
  refine ⟨w,fun t => ⟨fun h => unroll odd w t s ((Subtype.ext h : run step t w = home d).trans e.symm),?_⟩⟩
  intro h
  rw [h,e]
  rfl

-- Explicit representative, avoiding choice over even the finite slot type.
private def encode : Body → List Bool
  | .x => []
  | .app u => BinaryPhase.bump (encode u)

private theorem encoded (u : Body) : value (encode u) = .app u := by
  induction u with
  | x => rfl
  | app u ih => exact (BinaryPhase.increment _).trans (congrArg Body.app ih)

def representative (b : Body) (s : Slot d) :=
  encode (splice d (splice (substituteArrow b (.app d)) s.val))

theorem reach (b : Body) (s : Slot d) :
    PrefixLE b (value (representative b s)) ∧ run step (state d unit) (representative b s) = s := by
  unfold representative
  rw [trace,encoded]
  change PrefixLE b (splice (.app d) (splice (substituteArrow b (.app d)) s.val)) ∧
    state d (splice (.app d) (splice (substituteArrow b (.app d)) s.val)) = s
  constructor
  · have k : PrefixLE b (substituteArrow b (.app d)) := by
      rw [scale_comm]
      exact ⟨substituteArrow d b,rfl⟩
    exact prefix_trans_body k (prefix_trans_body ⟨s.val,rfl⟩ ⟨.app d,splice_comm ..⟩)
  · rw [← splice_assoc,splice_comm _ s.val]
    exact ((difference _ _).mpr (factor_splice_body (factors_refl_body _)
      ⟨b,scale_comm _ _⟩)).trans (reaches s)

private theorem later {w : List Bool} (b : Body) (h : PrefixLE b (value w)) (v : List Bool) :
    PrefixLE b (value (v ++ w)) := by
  cases v with
  | nil => exact h
  | cons a v =>
    obtain ⟨l,e⟩ := BinaryPhase.grows (a::v) w (fun q=>nomatch q)
    exact prefix_trans_body h ⟨.app l,e⟩

theorem classify (odd : Odd d) (u v : List Bool) :
    state d (value u) = state d (value v) ↔
      ∀ w, FactorsInto (.app d) (value (w ++ u)) ↔ FactorsInto (.app d) (value (w ++ v)) := by
  rw [← trace,← trace]
  constructor
  · intro e w
    apply (exact_test _ _).symm.trans
    apply Iff.trans _ (exact_test _ _)
    rw [append,append,e]
  intro e
  obtain ⟨w,h⟩ := separate odd (run step (state d unit) v)
  have j := (exact_test d _).trans ((e w).trans (exact_test d _).symm)
  rw [append,append] at j
  exact (h _).mp (j.mpr ((h _).mpr rfl))

theorem minimum (odd : Odd d) {A : Type} (f : Bool → A → A) (a : A)
    (P : A → Prop) (b : Body)
    (correct : ∀ w, PrefixLE b (value w) → (P (run f a w) ↔ FactorsInto (.app d) (value w))) :
    ∃ embed : Fin (rank (.app d)) → A, ∀ i j, embed i = embed j → i=j := by
  refine ⟨fun i => run f a (representative b (place d i)),?_⟩
  intro i j e
  dsimp only at e
  have eq : state d (value (representative b (place d i))) =
      state d (value (representative b (place d j))) := by
    apply (classify odd _ _).mpr
    intro w
    apply (correct _ (later b (reach b (place d i)).1 w)).symm.trans
    apply Iff.trans _ (correct _ (later b (reach b (place d j)).1 w))
    rw [append,append,e]
  rw [←trace,←trace,(reach _ _).2,(reach _ _).2] at eq
  have k := congrArg index eq
  rw [(size _).1,(size _).1] at k
  exact k

-- Modulus nine (odd and composite): binary 1001 yes, 1010 no, 10010 yes.
def bit (d : Body) (w : List Bool) : Bool :=
  match (run step (state d unit) w).val with
  | .x => true
  | .app _ => false

theorem bit_iff (d : Body) (w : List Bool) : bit d w=true ↔ FactorsInto (.app d) (value w) := by
  unfold bit
  apply Iff.trans _ (exact_test d w)
  unfold marked
  cases (run step (state d unit) w).val with
  | x => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | app _ => exact ⟨(fun g=>nomatch g),fun g=>nomatch g⟩

#eval let check := bit (PrimeOrbit.body 8)
      (check [true,false,false],check [false,true,false],check [false,true,false,false])

#print axioms separate
#print axioms reach
#print axioms classify
#print axioms minimum
#print axioms bit_iff
end FreeProofAction.OddObserver
