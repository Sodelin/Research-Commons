import Init
namespace RootResidual

def twice (x : Nat) : Nat := x+x
def quad (x : Nat) : Nat := twice (twice x)

structure State where
  a : Nat
  e : Nat

def Ready (s : State) : Prop := s.e≤twice s.a

/-- Interpret the independent certificate in the literal squared bracket.
    The scale D is not needed by the refinement program below. -/
def AtScale (D : Nat) (s : State) : Prop :=
  s.a*s.a+s.e=2*(D*D) ∧ Ready s

def bit (s : State) : Bool := decide (s.a<s.e)

def advance (s : State) : State :=
  if s.a<s.e then ⟨twice s.a+1, quad s.e-(quad s.a+1)⟩
  else ⟨twice s.a, quad s.e⟩

private theorem square_succ (a : Nat) :
    (a+1)*(a+1)=a*a+twice a+1 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,twice]
  ac_rfl

private theorem twice_square (a : Nat) :
    twice a*twice a=quad (a*a) := by
  simp only [twice,quad,Nat.add_mul,Nat.mul_add]

private theorem center_doubles (D : Nat) :
    2*(twice D*twice D)=quad (2*(D*D)) := by
  rw [twice_square]
  simp only [quad,twice,Nat.mul_add]

private theorem quad_add (x y : Nat) : quad (x+y)=quad x+quad y := by
  unfold quad twice
  omega

private theorem middle_square (a : Nat) :
    (twice a+1)*(twice a+1)=quad (a*a)+(quad a+1) := by
  rw [square_succ,twice_square]
  unfold quad twice
  omega

theorem atScale_iff {D : Nat} {s : State} :
    AtScale D s ↔
      s.a*s.a≤2*(D*D) ∧ 2*(D*D)<(s.a+1)*(s.a+1) ∧ s.e=2*(D*D)-s.a*s.a := by
  unfold AtScale Ready twice
  rw [square_succ]
  unfold twice
  constructor
  · rintro ⟨eq,cap⟩
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨lower,upper,eq⟩
    exact ⟨by omega,by omega⟩

theorem midpoint_tie_impossible (a D : Nat) :
    (twice a+1)*(twice a+1)≠2*(twice D*twice D) := by
  rw [middle_square,center_doubles]
  unfold quad twice
  intro eq
  omega

/-- The exact decision is a comparison of saved remainder and left endpoint.
    Equality at the midpoint is arithmetically impossible. -/
theorem midpoint_guard_from_exact_error {D : Nat} {s : State}
    (eq : s.a*s.a+s.e=2*(D*D)) :
    (twice s.a+1)*(twice s.a+1)≤2*(twice D*twice D) ↔ s.a<s.e := by
  rw [middle_square,center_doubles,←eq,quad_add]
  unfold quad twice
  constructor
  · intro h
    omega
  · intro h
    omega

theorem midpoint_guard {D : Nat} {s : State} (h : AtScale D s) :
    ((twice s.a+1)*(twice s.a+1)≤2*(twice D*twice D) ↔ s.a<s.e) ∧
    (twice s.a+1)*(twice s.a+1)≠2*(twice D*twice D) :=
  ⟨midpoint_guard_from_exact_error h.1,midpoint_tie_impossible _ _⟩

theorem midpoint_guard_strict {D : Nat} {s : State} (h : AtScale D s) :
    (twice s.a+1)*(twice s.a+1)<2*(twice D*twice D) ↔ s.a<s.e := by
  have guard := midpoint_guard h
  exact ⟨fun e => guard.1.mp (Nat.le_of_lt e),
    fun e => Nat.lt_of_le_of_ne (guard.1.mpr e) guard.2⟩

theorem advance_ready {s : State} (h : Ready s) : Ready (advance s) := by
  unfold Ready twice at h
  by_cases b : s.a<s.e
  · simp only [Ready,advance,if_pos b,quad,twice]
    omega
  · simp only [Ready,advance,if_neg b,quad,twice]
    omega

theorem advance_atScale {D : Nat} {s : State} (h : AtScale D s) :
    AtScale (twice D) (advance s) := by
  refine ⟨?_,advance_ready h.2⟩
  rw [center_doubles,←h.1,quad_add]
  by_cases b : s.a<s.e
  · simp only [advance,if_pos b,middle_square]
    unfold quad twice
    omega
  · simp only [advance,if_neg b,twice_square]

theorem residual_start : AtScale 1 ⟨1,1⟩ := by
  unfold AtScale Ready twice
  decide

theorem selected_child (s : State) :
    (advance s).a=twice s.a+if bit s then 1 else 0 := by
  by_cases h : s.a<s.e <;> simp [advance,bit,h]

def ParentAmbiguity (observe : Nat → State → Nat × Nat × Nat) : Prop :=
  ∃ D E : Nat, ∃ s t : State, AtScale D s ∧ AtScale E t ∧
    observe D s=observe E t ∧ bit s≠bit t

/-- Both are genuine dyadic inputs. Equal saved remainder and equal two
    low bits of both a and D still do not determine the next bit. -/
theorem exact_remainder_and_low_bits_blind :
    ParentAmbiguity (fun D s => (s.e,s.a%4,D%4)) := by
  refine ⟨16,256,⟨22,28⟩,⟨362,28⟩,?_⟩
  unfold AtScale Ready twice bit
  decide

theorem no_low_bits_observer (g : Nat × Nat × Nat → Bool) :
    ¬∀ D s, AtScale D s → g (s.e,s.a%4,D%4)=bit s := by
  intro h
  obtain ⟨D,E,s,t,hs,ht,obs,sep⟩ := exact_remainder_and_low_bits_blind
  exact sep ((h D s hs).symm.trans ((congrArg g obs).trans (h E t ht)))

#print axioms atScale_iff
#print axioms midpoint_tie_impossible
#print axioms midpoint_guard_from_exact_error
#print axioms midpoint_guard
#print axioms midpoint_guard_strict
#print axioms advance_ready
#print axioms advance_atScale
#print axioms no_low_bits_observer
end RootResidual
