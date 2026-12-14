import RateMotion
import CleanCut
set_option autoImplicit false
namespace NamedRate
open ModulusZone SignedOrderCore PairArithmetic AdjacentSplice RelationalTail WindowSlope
open NamedSlope (Quotients)
open MovingWindow (atom Regular)
open NamedGraph (Agree)
open OrderedNames (Available)
open SortedMovingCut (name)

variable {a b x y p q : Value} {M k m : Int} {A B C E : Family}
variable {D : Value → Prop} {G : Value → Value → Prop}

theorem below_sep (h : Upper A p) (l : Lower B p) : Below A B := by
  obtain ⟨n,f⟩ := OrderedNames.eventually_ordered h l
  exact fun _ hk => ⟨n,fun x y a b s => noLt (weak (f x y a b)) (RelationalTail.pos hk s)⟩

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

private theorem tight {F H : Family} (g : Agree F H) (hk : 0<k) :
    ∃ n, ∀ x y, Late F n x → Late H n y → MovingWindow.Near k x y := by
  obtain ⟨i,u⟩ := g.1 k hk
  obtain ⟨j,v⟩ := g.2 k hk
  exact ⟨i+j,fun x y a b => ⟨v y x (lower_cutoff (Nat.le_add_left _ _) b)
    (lower_cutoff (Nat.le_add_left _ _) a),u x y (lower_cutoff (Nat.le_add_right _ _) a)
    (lower_cutoff (Nat.le_add_right _ _) b)⟩⟩

private theorem liftSep {u v : Value} (hk : 0<k) (a : Same x u) (b : Same y v)
    (h : Sep k x y) : Sep (2*(2*k)) u v := by
  have s := mulPos (positive 1) hk
  have t := mulPos (positive 1) s
  have i := (RelationalTail.split h u).resolve_left (fun p =>
    noLt (show u.v*x.d≤x.v*u.d from a ▸ refl _) (RelationalTail.pos s p))
  exact (RelationalTail.split i v).resolve_right (fun p =>
    noLt (show y.v*v.d≤v.v*y.d from b ▸ refl _) (RelationalTail.pos t p))

theorem below (r : Regular D G M) (hm : 0<M)
    (ha : Upper A p) (hb : Lower B p) (hc : Upper C q) (he : Lower E q)
    (ac : Agree A C) (be : Agree B E) (g : Below (name D G A B) (name D G C E)) :
    Below (Quotients D G A B) (Quotients D G C E) := by
  obtain ⟨m,h,na,ta⟩ := NamedPositiveWidth.cutoff ha hb
  obtain ⟨j,hj,nc,tc⟩ := NamedPositiveWidth.cutoff hc he
  intro k hk
  have h1 := mulPos (positive 1) (mulPos h hk)
  have h2 := mulPos (positive 1) h1
  have h3 := mulPos (positive 1) h2
  obtain ⟨u,f⟩ := tight ac (mulPos h2 hm)
  obtain ⟨v,l⟩ := tight be (mulPos h2 hm)
  obtain ⟨w,t⟩ := g _ h3
  let N := (na+nc)+(u+v)+w
  have a1 : na+nc≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have a2 : u+v≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have a3 : w≤N := Nat.le_add_left _ _
  have cl := Nat.le_trans (Nat.le_add_right _ _) a2
  have cr := Nat.le_trans (Nat.le_add_left _ _) a2
  have i := Nat.le_trans (Nat.le_add_right _ _) a1
  have j' := Nat.le_trans (Nat.le_add_left _ _) a1
  refine ⟨N,?_⟩
  intro x y hx hy bad
  obtain ⟨a,b,s,aa,bb,sp,hs,xs,_⟩ := extract r h
    (fun a b z w => ta a b (lower_cutoff i z) (lower_cutoff i w)) hx
  obtain ⟨c,d,z,cc,dd,_,hz,yz,hy'⟩ := extract r hj
    (fun a b z w => tc a b (lower_cutoff j' z) (lower_cutoff j' w)) hy
  rcases RelationalTail.split (WidthCancel.propagate sp bad) (area c d y) with move | discrepancy
  · rcases RelationalTail.split move (area c b y) with left | right
    · have e := f a c (lower_cutoff cl aa) (lower_cutoff cl cc)
      exact (RateMotion.left h2 hy' left).elim e.2 e.1
    · have e := l b d (lower_cutoff cr bb) (lower_cutoff cr dd)
      exact (RateMotion.right h2 hy' right).elim e.1 e.2
  · exact t s z (lower_cutoff a3 hs) (lower_cutoff a3 hz) (liftSep h1 yz xs discrepancy)

/-- Strictly separated endpoint names may be recoded independently. -/
theorem agree (r : Regular D G M) (hm : 0<M)
    (sa : Available D A) (sb : Available D B) (sc : Available D C) (se : Available D E)
    (ca : Cauchy A) (cb : Cauchy B) (cc : Cauchy C) (ce : Cauchy E)
    (ha : Upper A p) (hb : Lower B p) (hc : Upper C q) (he : Lower E q)
    (ac : Agree A C) (be : Agree B E) :
    Agree (Quotients D G A B) (Quotients D G C E) := by
  have g := SortedMovingCut.agree r hm sa sb sc se ca cb cc ce
    (below_sep ha hb) (below_sep hc he) ac be
  exact ⟨below r hm ha hb hc he ac be g.1,
    below r hm hc he ha hb ⟨ac.2,ac.1⟩ ⟨be.2,be.1⟩ g.2⟩

theorem cauchy (r : Regular D G M) (hm : 0<M)
    (sa : Available D A) (sb : Available D B) (ca : Cauchy A) (cb : Cauchy B)
    (ha : Upper A p) (hb : Lower B p) : Cauchy (Quotients D G A B) :=
  (agree r hm sa sb sa sb ca cb ca cb ha hb ha hb ⟨ca,ca⟩ ⟨cb,cb⟩).1

theorem cut (r : Regular D G M) (hm : 0<M)
    (sa : Available D A) (sb : Available D B) (ca : Cauchy A) (cb : Cauchy B)
    (ha : Upper A p) (hb : Lower B p) : CutShape.IsCut (Quotients D G A B) :=
  CleanCut.cut (NamedSlope.available r sa sb ha hb) (cauchy r hm sa sb ca cb ha hb)

#print axioms below_sep
#print axioms below
#print axioms agree
#print axioms cauchy
#print axioms cut
end NamedRate
