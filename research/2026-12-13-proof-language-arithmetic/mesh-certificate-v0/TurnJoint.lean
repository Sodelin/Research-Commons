import TurnPivot
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}



def Joint (n : Nat) (X : Vertices) :=
  ∃ S, Circle S ∧ ∀ j, j≤n → Positive S (X j)

def RationalJoint (n : Nat) (X : Vertices) :=
  ∃ U, UnitVertex U ∧ ∀ j, j≤n → Positive (embed U) (X j)

def pass (k : Int) (U : Vertex) (F : Nat → Vertex) : Nat → Bool
  | 0 => true
  | j+1 => if U.den*(F j).den ≤ k*det U.num (F j).num then pass k U F j else false

theorem pass_iff : pass k U F n=true ↔ ∀ j, j<n → hit k U (F j) := by
  induction n with
  | zero => exact ⟨fun _ _ l => False.elim (Nat.not_lt_zero _ l),fun _ => rfl⟩
  | succ n ih =>
    rw [pass]
    split
    next h =>
      constructor
      · intro e j l
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with r|r
        · rw [r];exact h
        exact ih.mp e j r
      exact fun u => ih.mpr (fun j l => u j (Nat.lt_succ_of_lt l))
    next h =>
      exact ⟨fun t => Bool.noConfusion t,fun u => False.elim (h (u n (Nat.lt_succ_self _)))⟩

def encloseAll (n : Nat) (k : Int) (F : Nat → Vertex) : Option Vertex :=
  if 0<k then
    let U := pivot n k F
    if pass (effort k) U F (n+1) then some U else none
  else none

theorem encloseAll_ok (p : Frame n X (effort k) F) (e : encloseAll n k F=some U) :
    UnitVertex U ∧ ∀ j, j≤n → Positive (embed U) (X j) := by
  unfold encloseAll at e
  split at e
  · dsimp only at e
    split at e
    next t =>
      cases e
      have u := pivot_unit (fun j l => (p j l).1) k
      exact ⟨u,fun j l => realize (effort_pos k) (RealTurn.fix u (ChartOrder.prec (effort_pos k)))
        (p j l) (pass_iff.mp t j (Nat.succ_le_succ l))⟩
    contradiction
  contradiction

theorem together (h : ∀ j, j≤n → Positive S (X j)) :
    ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F U, Frame n X k F → Sample (precision k) S U →
      ∀ j, j≤n → hit k U (F j) := by
  induction n with
  | zero =>
    obtain ⟨m,p,r⟩ := eventually_hit (h 0 (Nat.le_refl _))
    refine ⟨m,p,?_⟩
    intro k l F U f u j z
    rw [Nat.eq_zero_of_le_zero z]
    exact r k l _ _ u (f 0 (Nat.le_refl _))
  | succ n ih =>
    obtain ⟨m,p,r⟩ := ih (fun i j => h i (Nat.le_succ_of_le j))
    obtain ⟨b,_,q⟩ := eventually_hit (h _ (Nat.le_refl _))
    obtain ⟨t,s,w⟩ := over m b
    refine ⟨t,tri p s,?_⟩
    intro k l F U f u j z
    rcases Nat.eq_or_lt_of_le z with e|e
    · rw [e];exact q _ (tri w l) _ _ u (f _ (Nat.le_refl _))
    exact r _ (tri s l) F U (fun i a => f i (Nat.le_succ_of_le a)) u j (Nat.le_of_lt_succ e)

theorem encloseAll_eventual (a : Joint n X) :
    ∃ m : Int, 0<m ∧ ∀ k, m≤k → ∀ F, Frame n X (effort k) F →
      encloseAll n k F=some (pivot n k F) := by
  obtain ⟨S,s,w⟩ := a
  obtain ⟨m,p,r⟩ := together w
  refine ⟨m,p,?_⟩
  intro k l F f
  have hk : 0<k := tri p l
  obtain ⟨U,u⟩ := RealTurn.dense s _ (ChartOrder.prec hk)
  have g := r k l F U (fun i t => trimSample hk (leverage hk) (f i t)) u
  have v := pivot_gain u.1 (fun i t => (f i t).1) hk g
  have y := (pass_iff (n:=n+1)).mpr (fun j t => v j (Nat.le_of_lt_succ t))
  rw [encloseAll,if_pos hk]
  dsimp only
  rw [if_pos y]

theorem joint_iff (c : ∀ j, j≤n → Circle (X j)) :
    Joint n X ↔ ∃ k F U, Frame n X (effort k) F ∧ encloseAll n k F=some U := by
  constructor
  · intro h
    obtain ⟨m,_,r⟩ := encloseAll_eventual h
    obtain ⟨F,l⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _
      (ChartOrder.prec (effort_pos m))
    have f : Frame n X (effort m) F := fun j q => l j (Nat.succ_le_succ q)
    exact ⟨m,F,_,f,r m (refl _) F f⟩
  rintro ⟨_,_,_,p,e⟩
  obtain ⟨u,t⟩ := encloseAll_ok p e
  exact ⟨_,RealTurn.embedded u,t⟩

theorem rational_iff (c : ∀ j, j≤n → Circle (X j)) :
    Joint n X ↔ RationalJoint n X := by
  constructor
  · intro h
    obtain ⟨_,_,_,p,e⟩ := (joint_iff c).mp h
    exact ⟨_,encloseAll_ok p e⟩
  rintro ⟨_,u,t⟩
  exact ⟨_,RealTurn.embedded u,t⟩

#print axioms pass_iff
#print axioms encloseAll_ok
#print axioms together
#print axioms encloseAll_eventual
#print axioms joint_iff
#print axioms rational_iff
end TurnFlux
