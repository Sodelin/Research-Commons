import RationalVerifier
import StepMesh
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open StepMesh (Grid ordered)
variable {f g : Form}

def widen : Form → Form
  | .input => .input
  | .const x => .const x
  | .sum f g => .sum (widen f) (widen g)
  | .prod f g => .prod (widen f) (widen g)
  | .recip n f => .recip (2*n) (widen f)

theorem identical (f : Form) (x : Value) : eval (widen f) x = eval f x := by
  induction f with
  | input | const => rfl
  | sum _ _ i j | prod _ _ i j => rw [widen,eval,eval,i,j]
  | recip _ _ i => rw [widen,eval,eval,i]

def effort (a b : Value) : Form → Int
  | .input | .const _ => 1
  | .sum f g | .prod f g => effort a b f + effort a b g
  | .recip n f => effort a b f + need a b (widen f) (2*n)

def tree : {x y : Value} → Grid k x y → Tree
  | _,_,.leaf _ _ => .leaf
  | _,_,@Grid.join _ _ m _ L R => .split m (tree L) (tree R)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have w := scale x.pos q
  apply unscale y.pos
  simp only [slide,switch,timesComm] at v w ⊢
  exact tri v w

theorem sufficient (v : ∀ r, In a b r → Away n (eval f r))
    (p : 0<m) (w : m≤k) (s : Grid k x y) (ax : le a x) (yb : le y b) :
    scan (widen f) (2*n) m (tree s) x y = true := by
  induction s with
  | @leaf x y l r =>
    have t : ¬x.d*y.d≤m*(y.v*x.d-x.v*y.d) :=
      fun e => r (tri e (rightScale ((gap _ _).mp (RelationalTail.pos p e)) w))
    have u : far (2*n) (eval f x)=true := by
      apply decide_eq_true
      rcases v x ⟨ax,trans l yb⟩ with q|q
      · exact .inl (by rw [slide];exact scale (positive 1) q)
      exact .inr (by rw [slide];exact scale (positive 1) q)
    rw [tree,scan,identical,u,decide_eq_true t]; rfl
  | @join x y z L R i j =>
    have o : x.v*y.d≤y.v*x.d ∧ y.v*z.d≤z.v*y.d := ⟨ordered L,ordered R⟩
    rw [tree,scan,decide_eq_true o,i ax (trans (ordered R) yb),j (trans ax (ordered L)) yb]
    rfl

theorem compile (h : Safe a b f) :
    Safe a b (widen f) ∧ 0<effort a b f ∧
    ∀ k, effort a b f ≤ k → ∀ s : Grid k a b, verify a b (tree s) (widen f) = true := by
  induction f with
  | input => exact ⟨True.intro,positive 0,fun _ _ _ => rfl⟩
  | const => exact ⟨True.intro,positive 0,fun _ _ _ => rfl⟩
  | sum _ _ i j | prod _ _ i j =>
    obtain ⟨l,p,u⟩ := i h.1
    obtain ⟨r,q,v⟩ := j h.2
    obtain ⟨z,t,m⟩ := both p q
    refine ⟨⟨l,r⟩,z,?_⟩
    intro k e s
    rw [widen,verify,u k (tri t e) s,v k (tri m e) s]
    rfl
  | recip n f i =>
    obtain ⟨l,p,u⟩ := i h.1
    have q : 0<2*n := mulPos (positive 1) h.2.1
    have d := (modulus l q).1
    obtain ⟨z,t,m⟩ := both p d
    refine ⟨⟨l,q,?_⟩,z,?_⟩
    · intro x e
      rw [identical]
      have v := rightScale (eval f x).pos (show (1:Int)≤2 by decide)
      rw [Int.one_mul] at v
      rcases h.2.2 x e with g|g
      · exact .inl (tri v (by rw [slide];exact scale (positive 1) g))
      exact .inr (tri v (by rw [slide];exact scale (positive 1) g))
    intro k e s
    rw [widen,verify,u _ (tri t e) s,decide_eq_true q,
      sufficient h.2.2 d (tri m e) s (refl _) (refl _)]
    rfl

theorem complete (ab : le a b) (h : Safe a b f) :
    ∃ s, verify a b s (widen f) = true := by
  obtain ⟨s⟩ := StepMesh.supply ab (effort a b f)
  exact ⟨_,(compile h).2.2 _ (refl _) s⟩


-- Forget only the positive denominator budgets, never the rational literals.
def erase : Form → Form
  | .input => .input
  | .const x => .const x
  | .sum f g => .sum (erase f) (erase g)
  | .prod f g => .prod (erase f) (erase g)
  | .recip _ f => .recip 1 (erase f)

theorem forget (f : Form) (x : Value) : eval (erase f) x=eval f x := by
  induction f with
  | input | const => rfl
  | sum _ _ i j | prod _ _ i j => rw [erase,eval,eval,i,j]
  | recip _ _ i => rw [erase,eval,eval,i]

theorem forget_widen (f : Form) : erase (widen f)=erase f := by
  induction f with
  | input | const => rfl
  | sum _ _ i j | prod _ _ i j => rw [widen,erase,erase,i,j]
  | recip _ _ i => rw [widen,erase,erase,i]

theorem exact_criterion (ab : le a b) (f : Form) :
    (∃ g, erase g=erase f ∧ Safe a b g) ↔
    ∃ g s, erase g=erase f ∧ verify a b s g=true ∧ ∀ x, eval g x=eval f x := by
  constructor
  · rintro ⟨g,e,h⟩
    obtain ⟨s,v⟩ := complete ab h
    refine ⟨widen g,s,(forget_widen g).trans e,v,?_⟩
    intro x
    rw [identical,←forget g x,e,forget]
  rintro ⟨g,s,e,h,_⟩
  exact ⟨g,e,sound h⟩

#print axioms exact_criterion
#print axioms identical
#print axioms sufficient
#print axioms compile
#print axioms complete
end RationalProgram
