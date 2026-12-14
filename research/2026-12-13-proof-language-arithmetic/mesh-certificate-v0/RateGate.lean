import RateMarkov
set_option autoImplicit false
namespace RateGate
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open NamedGraph (constant Agree)
open MetricChart (Close)
open SignedQuotient (rate Apart)
open MovingWindow (Near)
open PrimitiveRecode (mix)
variable {X Y F G A B R T : Family} {x y : Value} {k : Int} {n : Nat}

-- One decidable integer determinant check; no sign supplied.
def check (k : Int) (x y : Value) : Bool :=
  decide (x.d*y.d ≤ k*(y.v*x.d-x.v*y.d) ∨ y.d*x.d ≤ k*(x.v*y.d-y.v*x.d))

private theorem exactDecision (P : Prop) [d : Decidable P] : decide P = true ↔ P := by
  cases d with
  | isTrue h => exact ⟨fun _ => h,fun _ => rfl⟩
  | isFalse h => exact ⟨(fun e => nomatch e),fun e => False.elim (h e)⟩

theorem check_iff : check k x y = true ↔ Sep k x y ∨ Sep k y x :=
  exactDecision _

private theorem double (h : 0<k) : 0<2*k := mulPos (positive 1) h

private theorem weaken (hk : 0<k) : k≤2*k := by
  have h := orderJoin (refl k) (weak hk)
  rw [Int.add_zero] at h
  change k≤(1+1)*k
  rw [distributeLeft,Int.one_mul]
  exact h

-- Supplied readings lie inside independently certified rational tubes.
-- The magnitude of a passed gate yields a uniform signed gap.
private theorem gap_left (hk : 0<k)
    (p : Close (2*(2*k)) X (constant x)) (q : Close (2*(2*k)) Y (constant y))
    (h : Sep k x y) :
    ∃ n, ∀ u v, Late X n u → Late Y n v → Sep (2*(2*k)) u v := by
  obtain ⟨i,f⟩ := NamedContinuity.clip (double hk) (weaken (double hk)) p
  obtain ⟨j,g⟩ := q
  refine ⟨i+j,?_⟩
  intro u v r t
  have s := (f u x (lower_cutoff (Nat.le_add_right _ _) r) ⟨i,Nat.le_refl _,rfl⟩).2
  have b := (g v y (lower_cutoff (Nat.le_add_left _ _) t) ⟨j,Nat.le_refl _,rfl⟩).1
  exact (RelationalTail.split ((RelationalTail.split h u).resolve_left s) v).resolve_right b

theorem accept (sx : Supply X) (sy : Supply Y) (hk : 0<k)
    (p : Close (2*(2*k)) X (constant x)) (q : Close (2*(2*k)) Y (constant y))
    (h : check k x y = true) : Apart X Y := by
  apply RateMarkov.apart sx sy
  rcases check_iff.mp h with a|b
  · exact .inl ⟨_,double (double hk),gap_left hk p q a⟩
  exact .inr ⟨_,double (double hk),gap_left hk q p b⟩


private theorem fixed (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

-- Failure does not assert equality: it has a certified metric meaning.
theorem reject (hk : 0<k)
    (p : Close (2*(2*k)) X (constant x)) (q : Close (2*(2*k)) Y (constant y))
    (h : check (2*(2*k)) x y ≠ true) : Close k X Y := by
  have g : Close (2*(2*k)) (constant x) (constant y) := by
    refine ⟨0,?_⟩
    rintro u v ⟨_,_,r⟩ ⟨_,_,t⟩
    change u=x at r
    change v=y at t
    subst u v
    exact ⟨fun e => h (check_iff.mpr (.inl e)),fun e => h (check_iff.mpr (.inr e))⟩
  exact NamedContinuity.join (fixed y) (NamedContinuity.join (fixed x) p g)
    (NamedContinuity.reverse (NamedContinuity.clip (double hk) (weaken (double hk)) q))

/-- Completeness independent of which approximants were returned. -/
theorem detect (s : Apart X Y) :
    ∃ k : Int, 0<k ∧ ∀ x y, Close (2*(2*k)) X (constant x) →
      Close (2*(2*k)) Y (constant y) → check k x y = true := by
  obtain ⟨k,hk,bad⟩ := s
  have h := double (double hk)
  have w := tri (weaken h) (weaken (double h))
  refine ⟨_,h,?_⟩
  intro x y p q
  by_cases e : check (2*(2*k)) x y = true
  · exact e
  exact False.elim (bad (reject hk (NamedContinuity.clip h w p) (NamedContinuity.clip h w q) e))

#print axioms check_iff
#print axioms accept
#print axioms reject
#print axioms detect

def Ready (X : Family) := Supply X ∧ Cauchy X

theorem recode (sa : Supply A) (sb : Supply B)
    (p : Agree X A) (q : Agree Y B) (u : Apart X Y) : Apart A B := by
  obtain ⟨k,h,bad⟩ := u
  have j := double h
  have v := double j
  refine ⟨_,v,?_⟩
  intro e
  exact bad (NamedContinuity.join sb
    (NamedContinuity.join sa (NamedContinuity.close_of_agree p v) e)
    (NamedContinuity.reverse (NamedContinuity.close_of_agree q j)))

private theorem mixed (s : Ready X) (p : Agree X A) : Ready (mix X A) :=
  ⟨fun n => by
    obtain ⟨x,i,h,u⟩ := s.1 n
    exact ⟨x,i,h,.inl u⟩, PrimitiveRecode.bridge s.1 s.2 p⟩

private theorem inject {x : Value} (a : Late X n x) : Late (mix X A) n x := by
  obtain ⟨i,h,p⟩ := a
  exact ⟨i,h,.inl p⟩

private theorem insertNew {x : Value} (a : Late A n x) : Late (mix X A) n x := by
  obtain ⟨i,h,p⟩ := a
  exact ⟨i,h,.inr p⟩

theorem quotient (x' : Ready X) (f : Ready F) (y' : Ready Y) (g : Ready G)
    (u : Apart X Y) : Ready (rate X F Y G) :=
  NamedSecant.quotient x'.1 x'.2 f.1 f.2 y'.1 y'.2 g.1 g.2 u

theorem preserve (cx : Ready X) (cf : Ready F) (cy : Ready Y) (cg : Ready G)
    (p : Agree X A) (q : Agree Y B) (r : Agree F R) (t : Agree G T) (u : Apart X Y) :
    Agree (rate X F Y G) (rate A R B T) := by
  have apart : Apart (mix X A) (mix Y B) := by
    obtain ⟨k,h,bad⟩ := u
    refine ⟨k,h,?_⟩
    rintro ⟨i,v⟩
    exact bad ⟨i,fun _ _ a b => v _ _ (inject a) (inject b)⟩
  have c := (quotient (mixed cx p) (mixed cf r) (mixed cy q) (mixed cg t) apart).2
  let W := rate (mix X A) (mix F R) (mix Y B) (mix G T)
  have old {i z} (e : Late (rate X F Y G) i z) : Late W i z := by
    obtain ⟨_,_,_,_,x1,x2,x3,x4,ne,eq⟩ := SignedQuotient.late.mp e
    exact SignedQuotient.late.mpr ⟨_,_,_,_,inject x1,inject x2,inject x3,inject x4,ne,eq⟩
  have new {i z} (e : Late (rate A R B T) i z) : Late W i z := by
    obtain ⟨_,_,_,_,x1,x2,x3,x4,ne,eq⟩ := SignedQuotient.late.mp e
    exact SignedQuotient.late.mpr ⟨_,_,_,_,insertNew x1,insertNew x2,
      insertNew x3,insertNew x4,ne,eq⟩
  constructor <;> intro k hk <;> obtain ⟨i,h⟩ := c k hk
  · exact ⟨i,fun _ _ a b => h _ _ (old a) (new b)⟩
  exact ⟨i,fun _ _ a b => h _ _ (new a) (old b)⟩

private theorem copy (u : Ready X) (v : Supply A) (p : Agree X A) : Ready A :=
  ⟨v,WeakAnchored.through u.1 p.2 p.1⟩

/-- A single passed gate certifies the signed quotient for every
    independent supplied recoding, including both strict cuts. -/
theorem transport (cx : Ready X) (cf : Ready F) (cy : Ready Y) (cg : Ready G)
    (hk : 0<k) (e : Close (2*(2*k)) X (constant x)) (j : Close (2*(2*k)) Y (constant y))
    (h : check k x y = true)
    (sa : Supply A) (sr : Supply R) (sb : Supply B) (st : Supply T)
    (p : Agree X A) (q : Agree Y B) (r : Agree F R) (t : Agree G T) :
    Ready (rate X F Y G) ∧ Ready (rate A R B T) ∧
      ∀ z, (Lower (rate X F Y G) z ↔ Lower (rate A R B T) z) ∧
        (Upper (rate X F Y G) z ↔ Upper (rate A R B T) z) := by
  have v := accept cx.1 cy.1 hk e j h
  have a' := quotient cx cf cy cg v
  have b' := quotient (copy cx sa p) (copy cf sr r) (copy cy sb q) (copy cg st t)
    (recode sa sb p q v)
  exact ⟨a',b',FixedSorted.both a'.1 b'.1 (preserve cx cf cy cg p q r t v)⟩

#print axioms recode
#print axioms quotient
#print axioms preserve
#print axioms transport

theorem tube (s : Ready X) (hk : 0<k) :
    ∃ n, ∀ x, Late X n x → Close k X (constant x) := by
  obtain ⟨n,f⟩ := s.2 k hk
  refine ⟨n,?_⟩
  intro x hx
  refine ⟨n,?_⟩
  rintro y z hy ⟨_,_,h⟩
  change z=x at h
  subst z
  exact ⟨f _ _ hx hy,f _ _ hy hx⟩

/-- Completeness on actual late reports, with no fixed approximation
    procedure or common cutoff across the two names. -/
theorem readings (cx : Ready X) (cy : Ready Y) :
    Apart X Y ↔ ∃ k : Int, 0<k ∧ ∃ i j, ∀ x y, Late X i x → Late Y j y →
      Close (2*(2*k)) X (constant x) ∧ Close (2*(2*k)) Y (constant y) ∧
      check k x y = true := by
  constructor
  · intro a'
    obtain ⟨k,h,t⟩ := detect a'
    have u := double (double h)
    obtain ⟨i,f⟩ := tube cx u
    obtain ⟨j,g⟩ := tube cy u
    exact ⟨k,h,i,j,fun x y p q => ⟨f x p,g y q,t x y (f x p) (g y q)⟩⟩
  rintro ⟨k,h,i,j,t⟩
  obtain ⟨x,p⟩ := cx.1 i
  obtain ⟨y,q⟩ := cy.1 j
  obtain ⟨l,r,v⟩ := t x y p q
  exact accept cx.1 cy.1 h l r v

#print axioms tube
#print axioms readings
end RateGate
