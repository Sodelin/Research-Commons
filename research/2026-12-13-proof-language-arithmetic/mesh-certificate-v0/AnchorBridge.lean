import AnchoredMean
set_option autoImplicit false
namespace AnchorBridge
open ModulusZone (Value)
open RelationalTail (Family Late Below Sep Supply lower_cutoff)
open AnchoredMean (Rise Up)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
variable {a b : Value} {A B C : Family} {F : Value → Family}

-- Arbitrarily late pairs, only a one-sided order check, no chosen paths.
def Compatible (A B : Family) :=
  ∀ k : Int, 0<k → ∀ n, ∃ x y, Late A n x ∧ Late B n y ∧ ¬Sep k y x

def M (A B : Family) : Family := fun n x =>
  Late A n x ∧ ∃ y, Late B n y ∧ ¬Sep (Int.ofNat n+1) y x

theorem supply (h : Compatible A B) : Supply (M A B) := by
  intro n
  obtain ⟨x,y,f,g,w⟩ := h _ (positive n) n
  exact ⟨x,n,Nat.le_refl _,f,y,g,w⟩

private theorem first {x : Value} {n : Nat} (h : Late (M A B) n x) : Late A n x := by
  obtain ⟨i,t,p,_⟩ := h
  exact lower_cutoff t p

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem second {x : Value} {k : Int} {n m : Nat}
    (e : k=Int.ofNat (n+1)) (hk : 0<k) (w : Late (M A B) (n+m) x) :
    ∃ y, Late B m y ∧ ¬Sep k y x := by
  obtain ⟨i,g,_,y,hy,r⟩ := w
  refine ⟨y,lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) g) hy,?_⟩
  intro bad
  have t : k≤Int.ofNat i+1 := by
    rw [e]
    exact castLe (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) g))
  exact r (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) t))

theorem below (h : Below B C) : Below (M A B) C := by
  intro k hk
  have d := mulPos (positive 1) hk
  obtain ⟨n,e⟩ := oneRep d
  obtain ⟨m,f⟩ := h _ d
  refine ⟨n+m,?_⟩
  intro x z g p bad
  obtain ⟨y,l,t⟩ := second e d g
  exact (RelationalTail.split bad y).elim (f y z l (lower_cutoff (Nat.le_add_left _ _) p)) t

theorem up (h : Up B C) : Up (M A B) C := by
  obtain ⟨k,hk,m,f⟩ := h
  have d := mulPos (positive 1) hk
  obtain ⟨n,e⟩ := oneRep d
  refine ⟨_,d,n+m,?_⟩
  intro x z g p
  obtain ⟨y,l,t⟩ := second e d g
  exact (RelationalTail.split (f y z l (lower_cutoff (Nat.le_add_left _ _) p)) x).resolve_left t

def Split (F : Value → Family) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q A B, L p ∧ U q ∧ Compatible A B ∧
      (∀ x, le a x → lt p x → ¬U x → Below (F x) A ∧ (L x → Up (F x) A)) ∧
      (∀ y, le y b → lt y q → ¬L y → Below B (F y) ∧ (U y → Up B (F y)))

theorem criterion : Rise F a b ↔ Split F a b := by
  constructor
  · intro h L U c l r
    obtain ⟨p,q,T,lp,uq,s,f,g⟩ := h L U c l r
    refine ⟨p,q,T,T,lp,uq,?_,f,g⟩
    intro k hk n
    obtain ⟨x,t⟩ := s n
    exact ⟨x,x,t,t,fun e => noLt (refl _) (RelationalTail.pos hk e)⟩
  intro h L U c l r
  obtain ⟨p,q,X,Y,lp,uq,s,f,g⟩ := h L U c l r
  refine ⟨p,q,M X Y,lp,uq,supply s,?_,?_⟩
  · intro x ax px u
    obtain ⟨a',b'⟩ := f x ax px u
    constructor
    · intro k hk
      obtain ⟨m,t⟩ := a' k hk
      exact ⟨m,fun v w i j => t v w i (first j)⟩
    · intro z
      obtain ⟨k,hk,m,t⟩ := b' z
      exact ⟨k,hk,m,fun v w i j => t v w i (first j)⟩
  intro y yb yq u
  obtain ⟨a',b'⟩ := g y yb yq u
  exact ⟨below a',fun z => up (b' z)⟩

def atom (z : Int) : Family := fun _ x => x=⟨z,1,positive 0⟩

private theorem hit (z : Int) (n : Nat) : Late (atom z) n ⟨z,1,positive 0⟩ :=
  ⟨n,Nat.le_refl _,rfl⟩

-- Two supplied but incompatible anchors can claim a strict gain over zero twice.
theorem bad : Supply (atom 1) ∧ Supply (atom (-1)) ∧ Up (atom 0) (atom 1) ∧
    Up (atom (-1)) (atom 0) ∧ ¬Compatible (atom 1) (atom (-1)) ∧ ¬Up (atom 0) (atom 0) := by
  refine ⟨fun n => ⟨_,hit _ n⟩,fun n => ⟨_,hit _ n⟩,
    ⟨1,positive 0,0,?_⟩,⟨1,positive 0,0,?_⟩,?_,?_⟩
  · rintro x y ⟨_,_,f⟩ ⟨_,_,g⟩
    unfold atom at f g
    rw [f,g]; unfold RelationalTail.Sep; decide
  · rintro x y ⟨_,_,f⟩ ⟨_,_,g⟩
    unfold atom at f g
    rw [f,g]; unfold RelationalTail.Sep; decide
  · intro c
    obtain ⟨x,y,⟨_,_,f⟩,⟨_,_,g⟩,u⟩ := c 1 (positive 0) 0
    unfold atom at f g
    apply u
    rw [f,g]; unfold RelationalTail.Sep; decide
  · rintro ⟨k,h,i,t⟩
    exact noLt (refl _) (RelationalTail.pos h (t _ _ (hit 0 i) (hit 0 i)))

#print axioms bad
#print axioms supply
#print axioms below
#print axioms up
#print axioms criterion
end AnchorBridge
