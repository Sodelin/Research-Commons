import NamedGraph
set_option autoImplicit false
namespace MovingNames
open ModulusZone RelationalTail SignedOrderCore
open NamedGraph (Agree)

abbrev Surface := Value → Value → Family

-- At arbitrary positive output resolution, a detectable discrepancy
-- between two late readings forces a detectable endpoint discrepancy.
def Envelope (F : Surface) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∃ n : Nat, ∀ a b c d x y : Value,
    Late (F a b) n x → Late (F c d) n y → Sep k y x →
    Sep m c a ∨ Sep m a c ∨ Sep m d b ∨ Sep m b d

-- Indices of the left endpoint, right endpoint, and reading need not agree.
def pair (F : Surface) (A B : Family) : Family :=
  fun n x => ∃ a b, Late A n a ∧ Late B n b ∧ Late (F a b) n x

-- Allow any cofinal pace, avoiding chosen schedules or selected samples.
def Tracks (F : Surface) (A B U : Family) :=
  ∀ n, ∃ i, ∀ x, Late U i x → pair F A B n x

variable {F : Surface} {A B C D U V : Family} {k : Int}

theorem lower_pair {n i : Nat} {x : Value} (h : n≤i) (t : pair F A B i x) :
    pair F A B n x := by
  obtain ⟨a,b,l,r,f⟩ := t
  exact ⟨a,b,lower_cutoff h l,lower_cutoff h r,lower_cutoff h f⟩

theorem tracks_pair (F : Surface) (A B : Family) : Tracks F A B (pair F A B) := by
  intro n
  refine ⟨n,?_⟩
  rintro x ⟨_,h,t⟩
  exact lower_pair h t

theorem supply_iff :
    Supply (pair F A B) ↔ ∀ n, ∃ a b, Late A n a ∧ Late B n b ∧ ∃ x, Late (F a b) n x := by
  constructor
  · intro s n
    obtain ⟨x,i,h,t⟩ := s n
    obtain ⟨a,b,l,r,u⟩ := lower_pair h t
    exact ⟨a,b,l,r,x,u⟩
  · intro h n
    obtain ⟨a,b,l,r,x,w⟩ := h n
    exact ⟨x,n,Nat.le_refl _,a,b,l,r,w⟩

private theorem close (e : Agree A C) (hk : 0<k) :
    ∃ n, ∀ a c, Late A n a → Late C n c → ¬Sep k c a ∧ ¬Sep k a c := by
  obtain ⟨i,p⟩ := e.1 k hk
  obtain ⟨j,q⟩ := e.2 k hk
  refine ⟨i+j,?_⟩
  intro a c u v
  exact ⟨p _ _ (lower_cutoff (Nat.le_add_right _ _) u) (lower_cutoff (Nat.le_add_right _ _) v),
    q _ _ (lower_cutoff (Nat.le_add_left _ _) v) (lower_cutoff (Nat.le_add_left _ _) u)⟩

theorem below (e : Envelope F) (l : Agree A C) (r : Agree B D)
    (u : Tracks F A B U) (v : Tracks F C D V) : Below U V := by
  intro k hk
  obtain ⟨m,hm,n,p⟩ := e k hk
  obtain ⟨i,a⟩ := close l hm
  obtain ⟨j,b⟩ := close r hm
  obtain ⟨s,g⟩ := u (n+(i+j))
  obtain ⟨t,h⟩ := v (n+(i+j))
  refine ⟨s+t,?_⟩
  intro x y hx hy sep
  obtain ⟨x₁,x₂,h₁,h₂,h₃⟩ := g x (lower_cutoff (Nat.le_add_right _ _) hx)
  obtain ⟨y₁,y₂,k₁,k₂,k₃⟩ := h y (lower_cutoff (Nat.le_add_left _ _) hy)
  have il := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left (i+j) n)
  have jr := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left (i+j) n)
  have lc := a _ _ (lower_cutoff il h₁) (lower_cutoff il k₁)
  have rc := b _ _ (lower_cutoff jr h₂) (lower_cutoff jr k₂)
  have w := p x₁ x₂ y₁ y₂ x y (lower_cutoff (Nat.le_add_right _ _) h₃)
    (lower_cutoff (Nat.le_add_right _ _) k₃) sep
  exact rc.2 (((w.resolve_left lc.1).resolve_left lc.2).resolve_left rc.1)

theorem congr (e : Envelope F) (l : Agree A C) (r : Agree B D)
    (u : Tracks F A B U) (v : Tracks F C D V) : Agree U V :=
  ⟨below e l r u v,below e ⟨l.2,l.1⟩ ⟨r.2,r.1⟩ v u⟩

theorem cauchy (e : Envelope F) (l : Cauchy A) (r : Cauchy B) (u : Tracks F A B U) :
    Cauchy U := below e ⟨l,l⟩ ⟨r,r⟩ u u

theorem pair_cauchy (e : Envelope F) (l : Cauchy A) (r : Cauchy B) :
    Cauchy (pair F A B) := cauchy e l r (tracks_pair F A B)

theorem pair_congr (e : Envelope F) (l : Agree A C) (r : Agree B D) :
    Agree (pair F A B) (pair F C D) := congr e l r (tracks_pair F A B) (tracks_pair F C D)


def OrderedEnvelope (R : Value → Prop) (F : Surface) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∃ n : Nat, ∀ a b c d x y : Value,
    R a → R b → R c → R d → a.v*b.d≤b.v*a.d → c.v*d.d≤d.v*c.d →
    Late (F a b) n x → Late (F c d) n y → Sep k y x →
    Sep m c a ∨ Sep m a c ∨ Sep m d b ∨ Sep m b d

def guard (R : Value → Prop) (F : Surface) : Surface :=
  fun a b n x => R a ∧ R b ∧ a.v*b.d≤b.v*a.d ∧ F a b n x

variable {R : Value → Prop}

theorem guarded (h : OrderedEnvelope R F) : Envelope (guard R F) := by
  intro k hk
  obtain ⟨m,hm,n,p⟩ := h k hk
  refine ⟨m,hm,n,?_⟩
  rintro a b c d x y ⟨i,t,ha,hb,ab,u⟩ ⟨j,w,hc,hd,cd,v⟩
  exact p a b c d x y ha hb hc hd ab cd ⟨i,t,u⟩ ⟨j,w,v⟩

theorem guarded_cauchy (h : OrderedEnvelope R F) (l : Cauchy A) (r : Cauchy B) :
    Cauchy (pair (guard R F) A B) := pair_cauchy (guarded h) l r

theorem guarded_congr (h : OrderedEnvelope R F) (l : Agree A C) (r : Agree B D) :
    Agree (pair (guard R F) A B) (pair (guard R F) C D) := pair_congr (guarded h) l r

-- Exact supply gate for guarded pairs when each admitted row is supplied.
theorem guarded_supply (s : ∀ a b, R a → R b → a.v*b.d≤b.v*a.d → Supply (F a b)) :
    Supply (pair (guard R F) A B) ↔
      ∀ n, ∃ a b, Late A n a ∧ Late B n b ∧ R a ∧ R b ∧ a.v*b.d≤b.v*a.d := by
  apply Iff.trans supply_iff
  constructor
  · intro h n
    obtain ⟨a,b,l,r,_,_,_,ha,hb,ab,_⟩ := h n
    exact ⟨a,b,l,r,ha,hb,ab⟩
  · intro h n
    obtain ⟨a,b,l,r,ha,hb,ab⟩ := h n
    obtain ⟨x,i,t,q⟩ := s a b ha hb ab n
    exact ⟨a,b,l,r,x,i,t,ha,hb,ab,q⟩

#print axioms lower_pair
#print axioms tracks_pair
#print axioms supply_iff
#print axioms below
#print axioms congr
#print axioms cauchy
#print axioms pair_cauchy
#print axioms pair_congr
#print axioms guarded
#print axioms guarded_cauchy
#print axioms guarded_congr
#print axioms guarded_supply
end MovingNames
