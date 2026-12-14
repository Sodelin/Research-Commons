import NamedRate
import PureSeam
import SecantPaths
set_option autoImplicit false
namespace NamedFTC
open ModulusZone (Value)
open SignedOrderCore PairArithmetic AdjacentSplice RelationalTail WindowSlope
open NamedSlope (Quotients)
open MovingWindow (atom Regular)
open NamedGraph (Agree)
open OrderedNames (Available)
open SortedMovingCut (name)

variable {a b x y p q : Value} {M k m : Int} {A B C E : Family}
variable {D : Value → Prop} {G : Value → Value → Prop}


open WidthCancel (scaled)
open MovingWindow (Near)
open MovingSeam (PlusCuts)

-- Same extraction as in NamedRate, now used to decouple the widths.
private theorem extract (r : Regular D G M) {n : Nat}
    (hm : 0<m) (ord : ∀ a b, Late A n a → Late B n b → Sep m a b)
    (hx : Late (Quotients D G A B) n x) :
    ∃ a b u, Late A n a ∧ Late B n b ∧ Sep m a b ∧ Late (name D G A B) n u ∧
      Same (area a b x) u ∧ le (atom (-M)) x ∧ le x (atom M) := by
  obtain ⟨i,ni,a,b,u,f,g,t,h,e⟩ := hx
  have hu : Late (name D G A B) n u := ⟨i,ni,a,b,f,g,t⟩
  have ha : Late A n a := by
    obtain ⟨j,ij,w,az,d⟩ := f
    have l := Nat.le_trans ni ij
    rcases d with h|h
    · exact lower_cutoff l h.1
    exact False.elim (noLt az (RelationalTail.pos hm
      (ord w a (lower_cutoff l h.1) (lower_cutoff l h.2))))
  have hb : Late B n b := by
    obtain ⟨j,ij,w,az,d⟩ := g
    have l := Nat.le_trans ni ij
    rcases d with h|h
    · exact lower_cutoff l h.2
    exact False.elim (noLt az (RelationalTail.pos hm
      (ord b w (lower_cutoff l h.1) (lower_cutoff l h.2))))
  have ht := t
  obtain ⟨_,_,da,db,ab,_⟩ := ht
  exact ⟨a,b,u,ha,hb,ord a b ha hb,hu,e,NamedSlope.finite (r a b da db ab).2.2
    (refl _) (refl _) t h e⟩


private theorem available {X : Family} (s : Available D X) : Supply X := by
  intro n
  obtain ⟨x,h,_⟩ := s n
  exact ⟨x,h⟩

private theorem joined {z : Value} (i : Near (2*k) x y) (j : Near (2*k) y z) :
    Near k x z :=
  ⟨fun e => j.1 ((RelationalTail.split e y).resolve_left i.1),
    fun e => i.2 ((RelationalTail.split e y).resolve_left j.2)⟩

private theorem equal (hk : 0<k) (e : Same x y) : Near k x y := by
  unfold Same at e
  constructor
  · intro h
    have t := RelationalTail.pos hk h
    rw [e] at t
    exact noLt (refl _) t
  · intro h
    have t := RelationalTail.pos hk h
    rw [e] at t
    exact noLt (refl _) t

private theorem product_near (hk : 0<k) {c d z : Value}
    (h : le (atom (-M)) z ∧ le z (atom M))
    (u : Near (2*k*M) a c) (v : Near (2*k*M) b d) :
    Near k (area a b z) (area c d z) := by
  have i := mulPos (positive 1) hk
  apply joined (y:=area c b z)
  · exact ⟨fun e => (RateMotion.left i h e).elim u.2 u.1,
      fun e => (RateMotion.left i h e).elim u.1 u.2⟩
  · exact ⟨fun e => (RateMotion.right i h e).elim v.1 v.2,
      fun e => (RateMotion.right i h e).elim v.2 v.1⟩

-- A quotient reading may be combined with independently chosen late
-- endpoint readings, not necessarily the ones used in that quotient.
theorem product (r : Regular D G M) (hm : 0<M)
    (sa : Available D A) (sb : Available D B) (ca : Cauchy A) (cb : Cauchy B)
    (ha : Upper A p) (hb : Lower B p) :
    Agree (scaled A B (Quotients D G A B)) (name D G A B) := by
  have cw := OrderedNames.cauchy (MovingWindow.envelope r hm)
    ca cb (NamedRate.below_sep ha hb) (available sa) (available sb)
  obtain ⟨m,t,n,f⟩ := NamedPositiveWidth.cutoff ha hb
  have both (k : Int) (hk : 0<k) :
      ∃ N, ∀ x y, Late (scaled A B (Quotients D G A B)) N x →
        Late (name D G A B) N y → Near k x y := by
    have i := mulPos (positive 1) hk
    have j := mulPos (positive 1) i
    have d := mulPos (mulPos (positive 1) j) hm
    obtain ⟨u,g⟩ := ca _ d
    obtain ⟨v,h⟩ := cb _ d
    obtain ⟨w,o⟩ := cw _ i
    let N := n+u+(v+w)
    have nn : n≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have nu : u≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have nv : v≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have nw : w≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    refine ⟨N,?_⟩
    rintro x y ⟨l,h',a,b,z,la,lb,lz,rfl⟩ ly
    obtain ⟨c,e,s,lc,le,_,ls,bound,mag⟩ := extract r t
      (fun _ _ a' b' => f _ _ (lower_cutoff nn a') (lower_cutoff nn b')) (lower_cutoff h' lz)
    have a' := lower_cutoff (Nat.le_trans nu h') la
    have b' := lower_cutoff (Nat.le_trans nv h') lb
    have c' := lower_cutoff nu lc
    have e' := lower_cutoff nv le
    have x' := lower_cutoff nw ls
    have y' := lower_cutoff nw ly
    have p' : Near _ a c := ⟨g _ _ c' a',g _ _ a' c'⟩
    have q' : Near _ b e := ⟨h _ _ e' b',h _ _ b' e'⟩
    exact joined (joined (product_near j mag p' q') (equal j bound))
      ⟨o _ _ y' x',o _ _ x' y'⟩
  constructor <;> intro k hk <;> obtain ⟨i,g⟩ := both k hk
  · exact ⟨i,fun _ _ x' y' => (g _ _ x' y').2⟩
  · exact ⟨i,fun _ _ y' x' => (g _ _ x' y').1⟩

#print axioms product

theorem unique (r : Regular D G M) (hm : 0<M)
    (sa : Available D A) (sb : Available D B) (ca : Cauchy A) (cb : Cauchy B)
    (ha : Upper A p) (hb : Lower B p) {F : Family}
    (s : Agree (scaled A B F) (name D G A B)) :
    Agree F (Quotients D G A B) := by
  obtain ⟨j,h,f⟩ := NamedPositiveWidth.cutoff ha hb
  have w := WidthCancel.apart (available sa) (available sb) h f
  exact WidthCancel.unique w (SortedMovingCut.supply r sa sb) s
    (product r hm sa sb ca cb ha hb)

def Tends (P : Nat → Family) (X : Family) :=
  ∀ l u, NamedSlope.Inside X l u → ∃ N, ∀ n, N≤n → NamedSlope.Inside (P n) l u

def Point (D : Value → Prop) (A : Family) := Available D A ∧ Cauchy A

def Positive (D : Value → Prop) (A B : Family) :=
  Point D A ∧ Point D B ∧ ∃ p, Upper A p ∧ Lower B p

-- The completed secant slope solves width times rate = interval mass.
-- Competing names need not be assumed Cauchy for uniqueness.
def Solves (D : Value → Prop) (G : Value → Value → Prop) (A B Q : Family) :=
  CutShape.IsCut Q ∧ Supply Q ∧ Cauchy Q ∧
  Agree (scaled A B Q) (name D G A B) ∧
  (∀ F, Agree (scaled A B F) (name D G A B) → Agree F Q) ∧
  ∀ F, Supply F → Agree (scaled A B F) (name D G A B) →
    ∀ p, (Lower F p ↔ Lower Q p) ∧ (Upper F p ↔ Upper Q p)

theorem solves (r : Regular D G M) (hm : 0<M) (s : Positive D A B) :
    Solves D G A B (Quotients D G A B) := by
  obtain ⟨⟨sa,ca⟩,⟨sb,cb⟩,_,ha,hb⟩ := s
  exact ⟨NamedRate.cut r hm sa sb ca cb ha hb,NamedSlope.available r sa sb ha hb,
    NamedRate.cauchy r hm sa sb ca cb ha hb,product r hm sa sb ca cb ha hb,
    (fun _ => unique r hm sa sb ca cb ha hb),fun _ sf e =>
    FixedSorted.both sf (NamedSlope.available r sa sb ha hb) (unique r hm sa sb ca cb ha hb e)⟩

-- Neither path has to be the center.  The gap may shrink without
-- a uniform positive lower bound, and no sequence of sample choices occurs.
theorem derivative {X Y : Family} {P Q : Nat → Family}
    (r : Regular D G M) (hm : 0<M)
    (h : NamedSlope.Trap G X Y) (sy : Supply Y) (cy : Cauchy Y)
    (d : ∀ n, Positive D (P n) (Q n)) (a' : Tends P X) (b' : Tends Q X) :
    (∀ n, Solves D G (P n) (Q n) (Quotients D G (P n) (Q n))) ∧
    Tends (fun n => Quotients D G (P n) (Q n)) Y := by
  refine ⟨fun n => solves r hm (d n),?_⟩
  intro l u f
  obtain ⟨i,j,g,t⟩ := NamedSlope.all_secants D h sy cy f.1 f.2
  obtain ⟨m,s⟩ := a' i j g
  obtain ⟨n,z⟩ := b' i j g
  exact ⟨m+n,fun w e => t _ _ (s w (Nat.le_trans (Nat.le_add_right _ _) e))
    (z w (Nat.le_trans (Nat.le_add_left _ _) e))⟩

#print axioms unique
#print axioms solves
#print axioms derivative
end NamedFTC
