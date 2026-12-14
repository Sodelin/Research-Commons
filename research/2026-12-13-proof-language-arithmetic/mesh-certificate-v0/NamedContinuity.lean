import RateContinuity
set_option autoImplicit false
namespace NamedContinuity
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open NamedGraph (constant Agree)
open ReverseLocal (atPoint)
open MetricChart (Close)
open RateContinuity (Continuous)
variable {X F Y G M : Family} {P : Value → Family} {a b : Value} {k m : Int}

def Center (a b : Value) (Y : Family) :=
  Supply Y ∧ Cauchy Y ∧ (∀ x, lt x a → Lower Y x) ∧ (∀ x, lt b x → Upper Y x)

/-- No canonical expansion: every permitted center can be sampled from
    within the rational interval, even at a coincident boundary. -/
theorem approximate (ab : le a b) (h : Center a b Y) (hk : 0<k) :
    ∃ x, le a x ∧ le x b ∧ Close k Y (constant x) := by
  obtain ⟨sy,cy,lo,hi⟩ := h
  obtain ⟨p,q,l,u,f⟩ := MetricChart.chart sy cy hk
  have c := MetricChart.core sy cy
  have pb : le p b := order (fun e => c.apart _ l (hi _ e))
  have aq : le a q := order (fun e => c.apart _ (lo _ e) u)
  by_cases e : p.v*a.d < a.v*p.d
  · exact ⟨_,refl _,ab,f a (weak e) aq⟩
  exact ⟨_,order e,pb,f p (refl _) (weak (CutAudit.separated c l u))⟩

theorem reverse (h : Close k X Y) : Close k Y X := by
  obtain ⟨n,f⟩ := h
  exact ⟨n,fun y x hy hx => ⟨(f x y hx hy).2,(f x y hx hy).1⟩⟩

theorem join (sy : Supply Y) (u : Close (2*k) X Y) (v : Close (2*k) Y M) :
    Close k X M := by
  obtain ⟨n,f⟩ := u
  obtain ⟨j,g⟩ := v
  obtain ⟨y,hy⟩ := sy (n+j)
  refine ⟨n+j,?_⟩
  intro x z hx hz
  have l := f _ _ (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) hy)
  have r := g _ _ (lower_cutoff (Nat.le_add_left _ _) hy) (lower_cutoff (Nat.le_add_left _ _) hz)
  exact ⟨fun e => (RelationalTail.split e y).elim l.1 r.1,
    fun e => (RelationalTail.split e y).elim r.2 l.2⟩

theorem clip (hm : 0<m) (w : m≤k) (h : Close k X Y) : Close m X Y := by
  obtain ⟨n,t⟩ := h
  have grow {x y : Value} (e : Sep m x y) : Sep k x y :=
    tri e (rightScale ((gap _ _).mp (RelationalTail.pos hm e)) w)
  exact ⟨n,fun _ _ x y => ⟨fun e => (t _ _ x y).1 (grow e),fun e => (t _ _ x y).2 (grow e)⟩⟩

theorem both (ab : le a b) (h : Center a b Y) (hk : 0<k) (hm : 0<m) :
    ∃ x, le a x ∧ le x b ∧ Close k Y (constant x) ∧ Close m Y (constant x) := by
  have u := orderJoin (refl k) (weak hm)
  rw [Int.add_zero] at u
  have v := orderJoin (refl m) (weak hk)
  rw [Int.add_zero,comm m] at v
  obtain ⟨x,l,r,w⟩ := approximate ab h (tri hk u)
  exact ⟨x,l,r,clip hk u w,clip hm v w⟩

/-- The radius depends only on the base center and the requested error,
    not on the approaching pair's own continuity modulus. In particular
    this does not assume a common selector, compatibility across irrational
    centers, or a uniform continuity hypothesis. -/
theorem extend (ab : le a b) (s : EndpointTest.Supplied P a b)
    (u : Continuous P a b X F) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ Y G, Center a b Y → Continuous P a b Y G →
      Close m X Y → Close k F G := by
  have hd := mulPos (positive 1) hk
  obtain ⟨n,hn,f⟩ := u _ hd
  have hp := mulPos (positive 1) hn
  refine ⟨_,hp,?_⟩
  intro Y G cy v near
  obtain ⟨j,hj,g⟩ := v _ hd
  obtain ⟨x,l,r,p,q⟩ := both ab cy hp hj
  exact join (s x l r) (f x l r (join cy.1 near p)) (reverse (g x l r q))

theorem close_of_agree (e : Agree X Y) (hk : 0<k) : Close k X Y := by
  obtain ⟨n,f⟩ := e.1 _ hk
  obtain ⟨j,g⟩ := e.2 _ hk
  refine ⟨n+j,?_⟩
  intro x y a' b'
  exact ⟨g _ _ (lower_cutoff (Nat.le_add_left _ _) b') (lower_cutoff (Nat.le_add_left _ _) a'),
    f _ _ (lower_cutoff (Nat.le_add_right _ _) a') (lower_cutoff (Nat.le_add_right _ _) b')⟩

theorem unique (ab : le a b) (s : EndpointTest.Supplied P a b)
    (u : Continuous P a b X F) (cy : Center a b Y) (v : Continuous P a b Y G)
    (e : Agree X Y) : Agree F G := by
  have z (k : Int) (hk : 0<k) : Close k F G := by
    obtain ⟨m,p,t⟩ := extend ab s u hk
    exact t Y G cy v (close_of_agree e p)
  constructor <;> intro k hk <;> obtain ⟨n,f⟩ := z k hk
  · exact ⟨n,fun x y a' b' => (f x y a' b').2⟩
  exact ⟨n,fun y x b' a' => (f x y a' b').1⟩

#print axioms approximate
#print axioms reverse
#print axioms join
#print axioms clip
#print axioms both
#print axioms extend
#print axioms close_of_agree
#print axioms unique

variable {H : Value → Value → Prop}

def ValueAt (P : Value → Family) (a b : Value) (X F : Family) :=
  Supply F ∧ Cauchy F ∧ Continuous P a b X F

theorem total (d : MetricProbe.Derivative P H a b) (s : EndpointTest.Supplied P a b)
    (h : Center a b X) : ∃ F, ValueAt P a b X F := by
  obtain ⟨Z,F,_,sz,cz,r,sf,cf,_,_,_,_,u⟩ :=
    RateContinuity.at_center d s (MetricChart.core h.1 h.2.1) h.2.2.1 h.2.2.2
  have e := (RelationalTail.same_iff sz h.1 cz h.2.1).mpr (fun x => (r x).1)
  refine ⟨F,sf,cf,?_⟩
  intro k hk
  obtain ⟨m,hm,f⟩ := u k hk
  have h2 := mulPos (positive 1) hm
  exact ⟨_,h2,fun x ax xb v => f x ax xb (join h.1 (close_of_agree e h2) v)⟩

/-- Totality up to agreement and continuity on all named approaches,
    with no need to select a total real function. -/
theorem completion (ab : le a b) (d : MetricProbe.Derivative P H a b)
    (s : EndpointTest.Supplied P a b) (h : Center a b X) :
    ∃ F, ValueAt P a b X F ∧
      (∀ Y G, Center a b Y → ValueAt P a b Y G → Agree X Y → Agree F G) ∧
      (∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ Y G,
        Center a b Y → ValueAt P a b Y G → Close m X Y → Close k F G) := by
  obtain ⟨F,u⟩ := total d s h
  refine ⟨F,u,fun _ _ cy v => unique ab s u.2.2 cy v.2.2,?_⟩
  intro k hk
  obtain ⟨m,hm,f⟩ := extend ab s u.2.2 hk
  exact ⟨m,hm,fun Y G cy v => f Y G cy v.2.2⟩

#print axioms total
#print axioms completion
end NamedContinuity
