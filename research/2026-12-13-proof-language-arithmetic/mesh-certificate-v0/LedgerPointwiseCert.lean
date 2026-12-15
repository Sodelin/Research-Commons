import LedgerCheckerTagGap
set_option autoImplicit false
namespace LedgerPointwiseCert
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval lift liftOther)
open AdjacentSplice (Sat Same same_trans)
open ArbitraryTag (Table)
open LedgerPartitionSupport (vertex)
open LedgerOverlayBridge (Compatible)
open OverlayGeometry (mass overlap)
open SignedOrderCore PairArithmetic

structure Layout (p q : Native) : Prop where
  count : p.last=q.last
  nodes : ∀ i,i≤p.last → Same (vertex p i) (vertex q i)

def Layout.span {p q : Native} (h : Layout p q) : SameInterval p q := by
  refine ⟨h.nodes 0 (Nat.zero_le _),?_⟩
  have e := h.nodes p.last (Nat.le_refl _)
  change p.node p.last*q.stock=q.node p.last*p.stock at e
  rw [h.count] at e
  -- Re-express only the right occurrence of the final index.
  change p.node p.last*q.stock=q.node q.last*p.stock
  have e := h.nodes p.last (Nat.le_refl _)
  change p.node p.last*q.stock=q.node p.last*p.stock at e
  exact e.trans (congrArg (fun n=>q.node n*p.stock) h.count)

private theorem node_order (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

private theorem no_cross {p q : Native} (h : Layout p q) {i j : Nat}
    (hi : i<p.last) (hj : j<q.last) (pos : 0<mass (lift p q) (liftOther p q h.span) i j) :
    i=j := by
  have z := WindowGeometry.left_witness pos
  dsimp only [lift,liftOther] at z
  have jp : j<p.last := h.count.symm ▸ hj
  have e (k : Nat) (km : k≤p.last) : p.node k*q.stock=q.node k*p.stock := h.nodes k km
  cases Nat.lt_trichotomy i j with
  | inl a =>
    have b := rightScale q.stockPos (node_order p (Nat.succ_le_of_lt a) (Nat.le_of_lt jp))
    rw [e j (Nat.le_of_lt jp)] at b
    exact False.elim (noLt (tri b z.2.2.1) z.2.1)
  | inr r =>
    cases r with
    | inl e => exact e
    | inr a =>
      have b := rightScale p.stockPos (node_order q (Nat.succ_le_of_lt a) (h.count ▸ Nat.le_of_lt hi))
      rw [←e i (Nat.le_of_lt hi)] at b
      exact False.elim (noLt (tri b z.1) z.2.2.2)

private theorem diagonal {p q : Native} (h : Layout p q) {i : Nat} (hi : i<p.last)
    (pos : p.node i<p.node (i+1)) :
    0<mass (lift p q) (liftOther p q h.span) i i := by
  have e (k : Nat) (kr : k≤p.last) : p.node k*q.stock=q.node k*p.stock := h.nodes k kr
  change 0<overlap (p.node i*q.stock) (p.node (i+1)*q.stock) (q.node i*p.stock) (q.node (i+1)*p.stock)
  rw [←e i (Nat.le_of_lt hi),←e (i+1) hi]
  unfold overlap
  have t : p.node i*q.stock<p.node (i+1)*q.stock := by
    rw [timesComm (p.node i),timesComm (p.node (i+1))]
    exact ltScale q.stockPos pos
  rw [if_neg (noLt (refl _)),if_neg (noLt (refl _)),if_neg (noLt (weak t))]
  exact (gap _ _).mp t

private theorem overlap_positive {p q : Native} (h : Layout p q) {i : Nat}
    (pos : 0<mass (lift p q) (liftOther p q h.span) i i) : p.node i<p.node (i+1) := by
  have z := WindowGeometry.left_witness pos
  dsimp only [lift,liftOther] at z
  have t := weakStrict z.1 z.2.1
  rw [timesComm (p.node i),timesComm (p.node (i+1))] at t
  exact ltUnscale q.stockPos t

/-- Exact extra output information for aligned finite layouts: compare
    ordinates at every positive original position only. -/
theorem compatible_iff {G H : Value → Value → Prop} {p q : Native} (h : Layout p q)
    (A : Table G p) (B : Table H q) :
    Compatible h.span A B ↔
      ∀ i,i<p.last → p.node i<p.node (i+1) → A.val i*B.S=B.val i*A.S := by
  constructor
  · intro u i hi pos
    exact u i hi i (h.count ▸ hi) (diagonal h hi pos)
  intro u i hi j hj pos
  obtain rfl := no_cross h hi hj pos
  exact u i hi (overlap_positive h pos)

def Functional (G : Value → Value → Prop) :=
  ∀ x y a b, G x a → G y b → Same x y → Same a b

/-- Identical rational input tags on retained positive cells suffice.
    The original graph need only respect aliases by Functional; its
    spelling-sensitive native representation need not be normalized. -/
theorem tags_suffice {G : Value → Value → Prop} {p q : Native} (h : Layout p q)
    (A : Table (Sat G) p) (B : Table (Sat G) q) (f : Functional G)
    (tags : ∀ i,i<p.last → p.node i<p.node (i+1) →
      Same ⟨A.tag i,p.stock,p.stockPos⟩ ⟨B.tag i,q.stock,q.stockPos⟩) :
    Compatible h.span A B := by
  apply (compatible_iff h A B).mpr
  intro i hi pos
  obtain ⟨x,a,g,xt,ar⟩ := A.valid i hi
  obtain ⟨y,b,j,yt,br⟩ := B.valid i (h.count ▸ hi)
  have e := same_trans xt (same_trans (tags i hi pos) yt.symm)
  exact same_trans ar.symm (same_trans (f _ _ _ _ g j e) br)

#print axioms compatible_iff
#print axioms tags_suffice
end LedgerPointwiseCert
