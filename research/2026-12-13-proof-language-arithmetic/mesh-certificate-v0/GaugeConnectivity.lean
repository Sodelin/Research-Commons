import GaugeFront
set_option autoImplicit false
namespace GaugeConnectivity
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeChain GaugeFront
open WindowSlope (le)
variable {a b x y z u v t : Value} {R : Value → Nat → Prop} {n m k : Nat}

-- Centers are allowed to lie OUTSIDE local patches, and may be visited
-- in arbitrary order. Neither an ordering nor a single tag bound is given.
def Ball (n m : Nat) (t x : Value) :=
  closeAt n m x t ∧ closeAt n m t x

def Patch (a b : Value) (R : Value → Nat → Prop) (n : Nat) (x y : Value) :=
  ∃ t m, le a t ∧ le t b ∧ R t m ∧ Ball n m t x ∧ Ball n m t y

-- Constructive connectedness: no decision procedure for predicates required.
def Connected (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∀ C : Value → Prop, C a → (∀ x y, le y b → Patch a b R n x y → C x → C y) → C b

-- Finite arbitrary walks are one source, but not a premise of cover.
theorem walk (x : Nat → Value) (N : Nat) (h : x 0=a) (g : x N=b)
    (p : ∀ i, i<N → le (x (i+1)) b ∧ Patch a b R n (x i) (x (i+1))) :
    Connected a b R n := by
  intro C start next
  have aux (i : Nat) (hi : i ≤ N) : C (x i) := by
    induction i with
    | zero => rw [h]; exact start
    | succ i ih =>
      obtain ⟨ub,e⟩ := p i hi
      exact next _ _ ub e (ih (Nat.le_of_lt hi))
  exact g ▸ aux N (Nat.le_refl _)

theorem fill (c : Connected a b R n) : Past a b R n b := by
  refine c (Past a b R n) ⟨_,.start,refl _⟩ ?_
  rintro x y yb ⟨t,m,at',tb,r,⟨xt,_⟩,⟨_,ty⟩⟩ ⟨v,e,xv⟩
  have tv : Past a b R n t := by
    by_cases w : v.v*t.d<t.v*v.d
    · have g : closeAt n m v t := by
        have shrink {i : Int} (hi : 0<i) (s : Sep i v t) : Sep i x t := by
          have p := scale x.pos s
          have q := scale (mulPos hi t.pos) xv
          unfold RelationalTail.Sep
          apply unscale v.pos
          simp only [timesSub,slide,timesComm,switch] at p q ⊢
          exact tri p (orderJoin (refl _) (negOrder q))
        exact ⟨fun j => xt.1 (shrink (positive n) j),fun j => xt.2 (shrink (positive m) j)⟩
      exact ⟨_,.grow e (weak w) tb g (.inr r),refl _⟩
    exact ⟨_,e,order w⟩
  obtain ⟨z,u,tz⟩ := tv
  by_cases w : t.v*y.d<y.v*t.d
  · exact spill u at' (weak w) yb r ty tz
  have p := scale z.pos (order w)
  have q := scale y.pos tz
  apply Exists.intro z
  refine ⟨u,?_⟩
  apply unscale t.pos
  simp only [slide,timesComm,switch] at p q ⊢
  exact tri p q

theorem cover {G : Value → Value → Prop} (ab : le a b) (f : ∀ n, Connected a b R n)
    (rb : ∃ m, R b m)
    (stable : ∀ x y m, R x m → AdjacentSplice.Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, AdjacentSplice.Sat G x y) :
    GaugeWindow.Cover G a b R := by
  apply GaugeChain.cover _ stable s
  intro n
  obtain ⟨v,e,bv⟩ := fill (f n)
  obtain ⟨m,rm⟩ := rb
  have vb : le v b := by cases e with
                          | start => exact ab
                          | grow _ _ vb _ _ => exact vb
  have c : closeAt n m v b :=
    ⟨fun q => noLt bv (RelationalTail.pos (positive n) q),
     fun q => noLt bv (RelationalTail.pos (positive m) q)⟩
  exact realizable (.grow e vb (refl _) c (.inr rm))

#print axioms walk
#print axioms fill
#print axioms cover
end GaugeConnectivity
