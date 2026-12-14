import MovingNames
set_option autoImplicit false
namespace OrderedNames
open SignedOrderCore RelationalTail ModulusZone MovingNames
open NamedGraph (Agree)

-- If A and B name the same real, every raw A may be strictly above
-- every raw B. Retain both allowable orientations instead of assuming a
-- cofinal set of correctly ordered samples or choosing a sequence.
def Ordered (A B : Family) (n : Nat) (x y : Value) :=
  x.v*y.d ≤ y.v*x.d ∧ ((Late A n x ∧ Late B n y) ∨ (Late A n y ∧ Late B n x))

def low (A B : Family) : Family := fun n x => ∃ y, Ordered A B n x y
def high (A B : Family) : Family := fun n y => ∃ x, Ordered A B n x y

variable {A B C D : Family} {n : Nat} {x y : Value} {R : Value → Prop} {F : Surface}

private theorem reduce {i : Nat} (h : n≤i) (p : Ordered A B i x y) : Ordered A B n x y :=
  ⟨p.1,p.2.imp (fun a => ⟨lower_cutoff h a.1,lower_cutoff h a.2⟩)
    (fun a => ⟨lower_cutoff h a.1,lower_cutoff h a.2⟩)⟩

private theorem getLow (s : Late (low A B) n x) :
    (Late A n x ∨ Late B n x) ∧ ∃ a, Late A n a ∧ x.v*a.d≤a.v*x.d := by
  obtain ⟨i,h,y,o⟩ := s
  obtain ⟨t,p⟩ := reduce h o
  cases p with
  | inl q => exact ⟨.inl q.1,x,q.1,refl _⟩
  | inr q => exact ⟨.inr q.2,y,q.1,t⟩

private theorem getHigh (s : Late (high A B) n y) :
    (Late A n y ∨ Late B n y) ∧ ∃ b, Late B n b ∧ b.v*y.d≤y.v*b.d := by
  obtain ⟨i,h,x,o⟩ := s
  obtain ⟨t,p⟩ := reduce h o
  cases p with
  | inl q => exact ⟨.inr q.2,y,q.2,refl _⟩
  | inr q => exact ⟨.inl q.1,x,q.2,t⟩

theorem low_same (a : Cauchy A) (ab : Below A B) : Agree (low A B) A := by
  constructor
  · intro k hk
    have p := mulPos (positive 1) hk
    obtain ⟨i,t⟩ := a _ p
    refine ⟨i,?_⟩
    intro x y hx hy bad
    obtain ⟨z,u,v⟩ := (getLow hx).2
    exact (RelationalTail.split bad z).elim (t _ _ u hy)
      (fun e => noLt v (RelationalTail.pos p e))
  · intro k hk
    obtain ⟨i,t⟩ := a k hk
    obtain ⟨j,w⟩ := ab k hk
    refine ⟨i+j,?_⟩
    intro x y hx hy bad
    cases (getLow hy).1 with
    | inl h => exact t _ _ (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) h) bad
    | inr h => exact w _ _ (lower_cutoff (Nat.le_add_left _ _) hx) (lower_cutoff (Nat.le_add_left _ _) h) bad

theorem high_same (b : Cauchy B) (ab : Below A B) : Agree (high A B) B := by
  constructor
  · intro k hk
    obtain ⟨i,t⟩ := b k hk
    obtain ⟨j,w⟩ := ab k hk
    refine ⟨i+j,?_⟩
    intro x y hx hy bad
    cases (getHigh hx).1 with
    | inl h => exact w _ _ (lower_cutoff (Nat.le_add_left _ _) h) (lower_cutoff (Nat.le_add_left _ _) hy) bad
    | inr h => exact t _ _ (lower_cutoff (Nat.le_add_right _ _) h) (lower_cutoff (Nat.le_add_right _ _) hy) bad
  · intro k hk
    have p := mulPos (positive 1) hk
    obtain ⟨i,t⟩ := b _ p
    refine ⟨i,?_⟩
    intro x y hx hy bad
    obtain ⟨z,u,v⟩ := (getHigh hy).2
    exact (RelationalTail.split bad z).elim
      (fun e => noLt v (RelationalTail.pos p e)) (t _ _ hx u)

def Available (R : Value → Prop) (A : Family) := ∀ n, ∃ x, Late A n x ∧ R x
def readout (R : Value → Prop) (F : Surface) (A B : Family) :=
  pair (guard R F) (low A B) (high A B)

theorem supply (a : Available R A) (b : Available R B)
    (s : ∀ x y, R x → R y → x.v*y.d≤y.v*x.d → Supply (F x y)) :
    Supply (readout R F A B) := by
  apply (guarded_supply s).mpr
  intro i
  obtain ⟨x,hx,u⟩ := a i
  obtain ⟨y,hy,v⟩ := b i
  have make {r t : Value} (m : Ordered A B i r t) :
      Late (low A B) i r ∧ Late (high A B) i t :=
    ⟨⟨i,Nat.le_refl _,t,m⟩,⟨i,Nat.le_refl _,r,m⟩⟩
  by_cases z : x.v*y.d<y.v*x.d
  · have l := make (r:=x) (t:=y) ⟨weak z,.inl ⟨hx,hy⟩⟩
    exact ⟨x,y,l.1,l.2,u,v,weak z⟩
  have l := make (r:=y) (t:=x) ⟨order z,.inr ⟨hx,hy⟩⟩
  exact ⟨y,x,l.1,l.2,v,u,order z⟩

theorem cauchy (e : OrderedEnvelope R F) (a : Cauchy A) (b : Cauchy B) (ab : Below A B)
    (sa : Supply A) (sb : Supply B) : Cauchy (readout R F A B) := by
  have l := low_same a ab
  have r := high_same b ab
  exact guarded_cauchy e (NamedGraph.trans sa l ⟨l.2,l.1⟩).1 (NamedGraph.trans sb r ⟨r.2,r.1⟩).1

private theorem bridge {X Y P Q : Family} (x : Supply X) (y : Supply Y)
    (p : Agree P X) (q : Agree Q Y) (h : Agree X Y) : Agree P Q :=
  NamedGraph.trans y (NamedGraph.trans x p h) ⟨q.2,q.1⟩

theorem congr (e : OrderedEnvelope R F)
    (a : Cauchy A) (b : Cauchy B) (c : Cauchy C) (d : Cauchy D)
    (ab : Below A B) (cd : Below C D)
    (sa : Supply A) (sb : Supply B) (sc : Supply C) (sd : Supply D)
    (ac : Agree A C) (bd : Agree B D) :
    Agree (readout R F A B) (readout R F C D) :=
  guarded_congr e (bridge sa sc (low_same a ab) (low_same c cd) ac)
    (bridge sb sd (high_same b ab) (high_same d cd) bd)

#print axioms low_same
#print axioms high_same
#print axioms supply
#print axioms cauchy
#print axioms congr
end OrderedNames
