import WindowSlope
import NamedGraph
set_option autoImplicit false
namespace WidthCancel
open ModulusZone SignedOrderCore PairArithmetic AdjacentSplice RelationalTail WindowSlope

/-- A single admissible pair with uniformly positive width arbitrarily late
is enough for reflection. This asks for neither exact representatives nor
a synchronized sample stream, nor even a modulus on the endpoints. -/
def Wide (A B : Family) :=
  ∃ m : Int, 0 < m ∧ ∀ n, ∃ a b, Late A n a ∧ Late B n b ∧ Sep m a b

def scaled (A B X : Family) : Family := fun n z =>
  ∃ a b x, Late A n a ∧ Late B n b ∧ Late X n x ∧ z = area a b x

variable {A B X Y I : Family} {a b x y : Value} {k m : Int}

theorem apart (sa : Supply A) (sb : Supply B)
    (hm : 0<m) (h : ∃ n, ∀ a b, Late A n a → Late B n b → Sep m a b) : Wide A B := by
  obtain ⟨i,t⟩ := h
  refine ⟨m,hm,?_⟩
  intro n
  obtain ⟨a,p⟩ := sa (n+i)
  obtain ⟨b,q⟩ := sb (n+i)
  exact ⟨a,b,lower_cutoff (Nat.le_add_right _ _) p,lower_cutoff (Nat.le_add_right _ _) q,
    t a b (lower_cutoff (Nat.le_add_left _ _) p) (lower_cutoff (Nat.le_add_left _ _) q)⟩

theorem propagate (w : Sep m a b) (s : Sep k x y) :
    Sep (m*k) (area a b x) (area a b y) := by
  have t := rightScale (mulPos x.pos y.pos) w
  have u := scale (tri (show 1≤a.d*b.d from mulPos a.pos b.pos) w) s
  have p := scale (mulPos b.pos a.pos) (tri t u)
  unfold RelationalTail.Sep area delta
  simp only [timesSub,slide,timesComm,switch] at p ⊢
  exact p

theorem reflect (w : Wide A B) (h : Below (scaled A B X) (scaled A B Y)) : Below X Y := by
  obtain ⟨m,hm,hw⟩ := w
  intro k hk
  obtain ⟨n,t⟩ := h (m*k) (mulPos hm hk)
  obtain ⟨a,b,ha,hb,s⟩ := hw n
  refine ⟨n,?_⟩
  intro x y p q e
  exact t _ _ ⟨n,Nat.le_refl _,a,b,x,ha,hb,p,rfl⟩
    ⟨n,Nat.le_refl _,a,b,y,ha,hb,q,rfl⟩ (propagate s e)

theorem squeeze (w : Wide A B) (s : Supply I)
    (u : Below (scaled A B X) I) (v : Below I (scaled A B Y)) : Below X Y := by
  apply reflect w
  intro k hk
  have hk' := mulPos (positive 1) hk
  obtain ⟨i,a⟩ := u (2*k) hk'
  obtain ⟨j,b⟩ := v (2*k) hk'
  obtain ⟨z,hz⟩ := s (i+j)
  refine ⟨i+j,?_⟩
  intro x y p q e
  rcases RelationalTail.split e z with l | r
  · exact b z y (lower_cutoff (Nat.le_add_left _ _) hz) (lower_cutoff (Nat.le_add_left _ _) q) l
  · exact a x z (lower_cutoff (Nat.le_add_right _ _) p) (lower_cutoff (Nat.le_add_right _ _) hz) r

/-- No prior Cauchy or common representative requirement on either rate. -/
theorem unique (w : Wide A B) (s : Supply I)
    (u : NamedGraph.Agree (scaled A B X) I) (v : NamedGraph.Agree (scaled A B Y) I) :
    NamedGraph.Agree X Y :=
  ⟨squeeze w s u.1 v.2, squeeze w s v.1 u.2⟩

theorem regular (w : Wide A B) (s : Supply I)
    (u : NamedGraph.Agree (scaled A B X) I) : Cauchy X :=
  squeeze w s u.1 u.2

#print axioms apart
#print axioms propagate
#print axioms reflect
#print axioms squeeze
#print axioms unique
#print axioms regular
end WidthCancel
