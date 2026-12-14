import FiniteLabels
set_option autoImplicit false
namespace FreeProofAction.ActionPrimes

-- External state-count audit only. No rank enters the observer.
def rank : Body → Nat
  | .x => 0
  | .app t => (rank t).succ

private def unary : Nat → Body
  | 0 => .x
  | .succ n => .app (unary n)

private theorem read_unary (n : Nat) : rank (unary n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem write_unary (n : Body) : unary (rank n)=n := by
  induction n with
  | x => rfl
  | app n ih => exact congrArg Body.app ih

theorem rank_iff (u v : Body) : PrefixLE u v ↔ rank u ≤ rank v := by
  induction u generalizing v with
  | x => exact ⟨fun _ => Nat.zero_le _,fun _ => zero_prefix _⟩
  | app u ih =>
    cases v with
    | x => exact ⟨(fun h => nomatch prefix_zero_only h),fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
    | app v =>
      constructor
      · exact fun h => Nat.succ_le_succ ((ih v).mp (prefix_strip_app_body h))
      intro h
      obtain ⟨t,k⟩ := (ih v).mpr (Nat.le_of_succ_le_succ h)
      exact ⟨t,congrArg Body.app k⟩

variable {d : Body}
def index (s : Slot d) : Fin (rank (.app d)) :=
  ⟨rank s.val,Nat.succ_le_succ ((rank_iff _ _).mp s.property)⟩

def place (d : Body) (i : Fin (rank (.app d))) : Slot d :=
  ⟨unary i.val,(rank_iff _ _).mpr (by rw [read_unary]; exact Nat.le_of_succ_le_succ i.isLt)⟩

theorem size (d : Body) : (∀ i, index (place d i)=i) ∧
    (∀ s : Slot d, place d (index s)=s) :=
  ⟨fun i => Fin.ext (read_unary i.val),fun s => Subtype.ext (write_unary s.val)⟩

theorem lower_bound {A : Type} (f : A → A) (x : A) (P : A → Prop)
    (exactly : ∀ n, P (interpret f x n) ↔ Entails (.app d) n) :
    ∃ embed : Fin (rank (.app d)) → A, ∀ i j, embed i=embed j → i=j := by
  refine ⟨fun i => interpret f x (place d i).val,?_⟩
  intro i j h
  have w := congrArg index (sharp f x P exactly (place d i) (place d j) h)
  rw [(size d).1,(size d).1] at w
  exact w

theorem residual (d u v : Body) :
    state d u=state d v ↔
      ∀ a, Entails (.app d) (splice a u) ↔ Entails (.app d) (splice a v) := by
  have move (a m : Body) : Entails (.app d) (splice a m) ↔
      marked (interpret tick (state d m) a) := by
    apply (observe _ _).symm.trans
    unfold state
    rw [interpret_splice]
  constructor
  · intro e a
    exact (move a u).trans (by rw [e]; exact (move a v).symm)
  intro e
  apply distinguish_slots
  intro a
  apply (move _ _).trans
  rw [reaches]
  apply (move a u).symm.trans
  apply (e a).trans
  apply (move a v).trans
  exact (by apply Iff.trans _ (move _ _).symm; rw [reaches])

def readBit (d n : Body) : Bool := match (state d n).val with
  | .x => true
  | .app _ => false

theorem readBit_iff (d n : Body) : readBit d n=true ↔ Entails (.app d) n := by
  apply Iff.trans _ (observe d n)
  unfold readBit marked
  cases (state d n).val with
  | x => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | app v => exact ⟨(fun e => nomatch e),fun e => nomatch e⟩

#print axioms rank_iff
#print axioms size
#print axioms lower_bound
#print axioms residual
#print axioms readBit_iff

-- Divisor three, input bodies zero, four, six.
#eval (readBit double .x,readBit double latticeSampleFour,readBit double latticeSampleSix)
end FreeProofAction.ActionPrimes
