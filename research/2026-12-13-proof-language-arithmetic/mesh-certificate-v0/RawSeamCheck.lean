import ZeroSeamCriterion
set_option autoImplicit false
namespace RawSeamCheck
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same)
open MovingWindow (atom)
open CompletedPacket (increment)
open Spike.Stack (transV)
open GlobalSeamJumps (Tree raw normalized prefixSum positive_span)
open ZeroSeamCriterion (Quiet AllRaw)
variable {a b c d x y : Value}

def sameBit (x y : Value) : Bool := decide (x.v*y.d=y.v*x.d)

theorem sameBit_iff (x y : Value) : sameBit x y=true ↔ Same x y :=
  by unfold sameBit Same;exact ⟨of_decide_eq_true,decide_eq_true⟩

def check : {a b : Value} → Tree a b → Bool
  | _,_,.leaf _ _ => true
  | _,_,@Tree.join _ m _ L R =>
    if sameBit (raw L m) (raw R m)=true then
      if check L=true then check R else false
    else false

theorem check_quiet (p : Tree a b) : check p=true ↔ Quiet p := by
  induction p with
  | leaf _ _ => exact ⟨fun _=>True.intro,fun _=>rfl⟩
  | @join a m b L R l r =>
    change (if sameBit (raw L m) (raw R m)=true then
      if check L=true then check R else false else false)=true ↔
      Quiet L ∧ Quiet R ∧ Same (raw L m) (raw R m)
    constructor
    · intro e
      by_cases z : sameBit (raw L m) (raw R m)=true
      · rw [if_pos z] at e
        by_cases t : check L=true
        · rw [if_pos t] at e
          exact ⟨l.mp t,r.mp e,(sameBit_iff _ _).mp z⟩
        rw [if_neg t] at e
        exact nomatch e
      rw [if_neg z] at e
      exact nomatch e
    · rintro ⟨p,q,e⟩
      rw [if_pos ((sameBit_iff _ _).mpr e),if_pos (l.mpr p)]
      exact r.mpr q

theorem sound_complete (p : Tree a b) : check p=true ↔ AllRaw p :=
  (check_quiet p).trans (ZeroSeamCriterion.all_iff p).symm

def sites : {a b : Value} → Tree a b → List Value
  | _,_,.leaf _ _ => []
  | _,_,@Tree.join _ m _ L R => sites L ++ m::sites R

private theorem mem_left {u v : List Value} (h : x∈u) : x∈u++v := by
  induction h with
  | head _ => exact .head _
  | tail _ _ p => exact .tail _ p

private theorem mem_right (u : List Value) {v : List Value} (h : x∈v) : x∈u++v := by
  induction u with
  | nil => exact h
  | cons _ _ p => exact .tail _ p

private theorem mem_split (u v : List Value) (h : x∈u++v) : x∈u ∨ x∈v := by
  induction u with
  | nil => exact .inr h
  | cons _ _ p =>
    cases h with
    | head _ => exact .inl (.head _)
    | tail _ q => exact (p q).imp_left (List.Mem.tail _)

theorem bounds (p : Tree a b) (h : x∈sites p) : lt a x ∧ lt x b := by
  induction p with
  | leaf _ _ => exact nomatch h
  | @join a m b L R l r =>
    cases mem_split (sites L) (m::sites R) h with
    | inl h =>
      obtain ⟨ax,xm⟩ := l h
      exact ⟨ax,TubePatch.smaller xm (weak (positive_span R))⟩
    | inr h =>
      cases h with
      | head _ => exact ⟨positive_span L,positive_span R⟩
      | tail _ p =>
        obtain ⟨mx,xb⟩ := r p
        exact ⟨TubePatch.larger (weak (positive_span L)) mx,xb⟩

/-- A prefix takes only finitely many values: initial zero or the value
    at a seam already passed. No search over rational coordinates. -/
theorem sample (p : Tree a b) (ax : le a x) (xb : le x b) :
    ∃ z, le z x ∧ (z=a ∨ z∈sites p) ∧ prefixSum p x=prefixSum p z := by
  induction p with
  | leaf _ _ => exact ⟨_,ax,.inl rfl,rfl⟩
  | @join a m b L R l r =>
    by_cases e : x.v*m.d<m.v*x.d
    · obtain ⟨z,zx,p,q⟩ := l ax (weak e)
      have em : z.v*m.d<m.v*z.d := TubePatch.larger zx e
      refine ⟨z,zx,p.imp_right mem_left,?_⟩
      change (if x.v*m.d<m.v*x.d then _ else _)=(if z.v*m.d<m.v*z.d then _ else _)
      rw [if_pos e,if_pos em,q]
    obtain ⟨z,zx,p,q⟩ := r (order e) xb
    have mz : le m z := p.elim (fun h=>h.symm ▸ refl _) (fun h=>weak (bounds R h).1)
    refine ⟨z,zx,.inr (mem_right (sites L) (p.elim (fun h=>h.symm ▸ List.Mem.head _)
      (fun h=>List.Mem.tail _ h))),?_⟩
    change (if x.v*m.d<m.v*x.d then _ else _)=(if z.v*m.d<m.v*z.d then _ else _)
    rw [if_neg e,if_neg (fun h=>noLt mz h),q]

def findBad (f : Value → Value) : List Value → Option Value
  | [] => none
  | x::xs => if sameBit (f x) (atom 0)=true then findBad f xs else some x

private theorem find_none {f : Value → Value} (xs : List Value) (h : findBad f xs=none) :
    ∀ x, x∈xs → Same (f x) (atom 0) := by
  induction xs with
  | nil => exact fun _ p=>nomatch p
  | cons y ys ih =>
    change (if sameBit (f y) (atom 0)=true then findBad f ys else some y)=none at h
    by_cases e : sameBit (f y) (atom 0)=true
    · rw [if_pos e] at h
      intro x mem
      cases mem with
      | head _ => exact (sameBit_iff _ _).mp e
      | tail _ p => exact ih h x p
    rw [if_neg e] at h
    exact nomatch h

private theorem find_some {f : Value → Value} (xs : List Value) (h : findBad f xs=some x) :
    x∈xs ∧ ¬Same (f x) (atom 0) := by
  induction xs with
  | nil => exact nomatch h
  | cons y ys ih =>
    change (if sameBit (f y) (atom 0)=true then findBad f ys else some y)=some x at h
    by_cases e : sameBit (f y) (atom 0)=true
    · rw [if_pos e] at h
      obtain ⟨p,q⟩ := ih h
      exact ⟨.tail _ p,q⟩
    rw [if_neg e] at h
    cases h
    exact ⟨.head _,fun z=>e ((sameBit_iff _ _).mpr z)⟩

def rejection (p : Tree a b) : Option Value := findBad (prefixSum p) (sites p)

theorem rejects (p : Tree a b) (h : check p=false) :
    ∃ x, rejection p=some x ∧ lt a x ∧ lt x b ∧
      ¬Same (increment (raw p) a x) (increment (normalized p) a x) := by
  cases e : rejection p with
  | none =>
    have all : ZeroSeamCriterion.ZeroPrefixes p := by
      intro x ax xb
      obtain ⟨z,_,m,eq⟩ := sample p ax xb
      rw [eq]
      cases m with
      | inl r => rw [r,GlobalSeamJumps.prefix_left];exact rfl
      | inr r => exact find_none (sites p) e z r
    have t := (check_quiet p).mpr (ZeroSeamCriterion.prefixes_quiet p all)
    rw [h] at t
    exact nomatch t
  | some x =>
    obtain ⟨m,bad⟩ := find_some (sites p) e
    obtain ⟨ax,xb⟩ := bounds p m
    refine ⟨x,rfl,ax,xb,?_⟩
    intro pq
    have h := AdjacentSplice.same_trans (GlobalSeamJumps.interval_identity p a x).symm pq.symm
    change Same (EndpointMotion.add (increment (raw p) a x) (increment (prefixSum p) a x)) _ at h
    unfold increment at h
    rw [GlobalSeamJumps.prefix_left] at h
    have zero (v : Value) : Same (EndpointMotion.add v (atom 0)) v := by
      dsimp only [Same,EndpointMotion.add,AdjacentSplice.plus,atom]
      rw [zeroTimes,Int.add_zero,timesComm _ 1,Int.one_mul,timesComm v.d 1,Int.one_mul]
    have c := AdjacentSplice.same_trans h (zero _).symm
    have d := GaugeReplay.carryAdd c
      (show Same (OrientedCut.neg (increment (raw p) a x)) _ from rfl)
    have s := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel
    exact bad (AdjacentSplice.same_trans (zero _).symm
      (AdjacentSplice.same_trans (s _ _).symm (AdjacentSplice.same_trans d (s _ _))))

private theorem rotate_quiet (P : Tree a b) (Q : Tree b c) (R : Tree c d) :
    Quiet (.join (.join P Q) R) ↔ Quiet (.join P (.join Q R)) := by
  change ((Quiet P ∧ Quiet Q ∧ Same (raw P b) (raw Q b)) ∧ Quiet R ∧
    Same (PiecewiseCheckedQuotient.piece b (raw P) (raw Q) c) (raw R c)) ↔
      (Quiet P ∧ (Quiet Q ∧ Quiet R ∧ Same (raw Q c) (raw R c)) ∧
      Same (raw P b) (PiecewiseCheckedQuotient.piece c (raw Q) (raw R) b))
  unfold PiecewiseCheckedQuotient.piece
  have h : b.v*c.d<c.v*b.d := positive_span Q
  rw [if_neg (fun e=>noLt (weak h) e),if_pos h]
  exact ⟨fun ⟨⟨p,q,b⟩,r,c⟩=>⟨p,⟨q,r,c⟩,b⟩,fun ⟨p,⟨q,r,c⟩,b⟩=>⟨⟨p,q,b⟩,r,c⟩⟩

private theorem rotate_raw (P : Tree a b) (Q : Tree b c) (R : Tree c d) (x : Value) :
    raw (.join (.join P Q) R) x=raw (.join P (.join Q R)) x := by
  change PiecewiseCheckedQuotient.piece c (PiecewiseCheckedQuotient.piece b (raw P) (raw Q)) (raw R) x
    = PiecewiseCheckedQuotient.piece b (raw P) (PiecewiseCheckedQuotient.piece c (raw Q) (raw R)) x
  unfold PiecewiseCheckedQuotient.piece
  by_cases e : x.v*b.d<b.v*x.d
  · have f : x.v*c.d<c.v*x.d := TubePatch.smaller e (weak (positive_span Q))
    rw [if_pos f,if_pos e,if_pos e]
  rw [if_neg e]
  by_cases z : x.v*c.d<c.v*x.d
  · rw [if_pos z,if_neg e]
  rw [if_neg z,if_neg e]

/-- Arbitrary finite sequences of rotations, including rotations deep
    inside the tree. Leaves remain in the same order. -/
inductive Rebracket : {a b : Value} → Tree a b → Tree a b → Prop
  | refl {a b : Value} (P : Tree a b) : Rebracket P P
  | rotate {a b c d : Value} (P : Tree a b) (Q : Tree b c) (R : Tree c d) :
      Rebracket (.join (.join P Q) R) (.join P (.join Q R))
  | join {a b c : Value} {P P' : Tree a b} {Q Q' : Tree b c} : Rebracket P P' → Rebracket Q Q' →
      Rebracket (.join P Q) (.join P' Q')
  | symm {a b : Value} {P Q : Tree a b} : Rebracket P Q → Rebracket Q P
  | trans {a b : Value} {P Q R : Tree a b} : Rebracket P Q → Rebracket Q R → Rebracket P R

theorem invariant {P Q : Tree a b} (h : Rebracket P Q) :
    (∀ x,raw P x=raw Q x) ∧ (Quiet P ↔ Quiet Q) := by
  induction h with
  | refl _ => exact ⟨fun _=>rfl,Iff.rfl⟩
  | rotate P Q R => exact ⟨rotate_raw P Q R,rotate_quiet P Q R⟩
  | @join a b c P P' Q Q' _ _ p q =>
    constructor
    · intro x
      change PiecewiseCheckedQuotient.piece b (raw P) (raw Q) x=
        PiecewiseCheckedQuotient.piece b (raw P') (raw Q') x
      unfold PiecewiseCheckedQuotient.piece
      rw [p.1 x,q.1 x]
    change Quiet P ∧ Quiet Q ∧ Same (raw P b) (raw Q b) ↔
      Quiet P' ∧ Quiet Q' ∧ Same (raw P' b) (raw Q' b)
    rw [p.1 b,q.1 b]
    exact and_congr p.2 (and_congr q.2 Iff.rfl)
  | symm _ v => exact ⟨fun x=>(v.1 x).symm,v.2.symm⟩
  | trans _ _ u v => exact ⟨fun x=>(u.1 x).trans (v.1 x),u.2.trans v.2⟩

theorem rebracket_check {P Q : Tree a b} (h : Rebracket P Q) : check P=check Q := by
  have v := (check_quiet P).trans ((invariant h).2.trans (check_quiet Q).symm)
  cases p : check P <;> cases q : check Q
  · rfl
  · exact False.elim (Bool.noConfusion (p.symm.trans (v.mpr q)))
  · exact False.elim (Bool.noConfusion (q.symm.trans (v.mp p)))
  · rfl

open OrdinaryTag (ordinary)
open NamedGraph (Agree constant)
open GlobalSeamJumps (Certified)

private theorem constant_iff : Agree (constant x) (constant y) ↔ Same x y := by
  have sep {u v : Value} (h : lt u v) : RelationalTail.Sep (u.d*v.d) u v := by
    have q := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
    rw [timesComm _ 1,Int.one_mul] at q
    exact q
  constructor
  · intro s
    apply anti
    · apply order
      intro h
      obtain ⟨n,p⟩ := s.1 _ (mulPos y.pos x.pos)
      exact p x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (sep h)
    · apply order
      intro h
      obtain ⟨n,p⟩ := s.2 _ (mulPos x.pos y.pos)
      exact p y x ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (sep h)
  · intro s
    constructor
    · intro k hk
      refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ f
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep s.symm rfl f))
    · intro k hk
      refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ f
      exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep rfl s.symm f))

private theorem interval_receipt_iff {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    Agree (ordinary G x y) (constant (increment (raw p) x y)) ↔
      Same (increment (raw p) x y) (increment (normalized p) x y) := by
  obtain ⟨g,e⟩ := NormalizedSeamQuotients.exact (GlobalSeamJumps.unaligned h)
  have r := e x y ax xy yb
  have d := (OrdinaryTag.supply.mp g.1).2
  have s := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  constructor
  · intro k
    exact constant_iff.mp (NamedGraph.trans s ⟨k.2,k.1⟩ r)
  · intro k
    have sup : RelationalTail.Supply (constant (increment (normalized p) x y)) :=
      fun n=>⟨_,n,Nat.le_refl _,rfl⟩
    exact NamedGraph.trans sup r (constant_iff.mpr k.symm)

theorem checked_receipts {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G) :
    check p=true ↔ RationalCancellationTransfer.RationalExact G a b (increment (raw p)) := by
  constructor
  · intro z x y ax xy yb
    exact (interval_receipt_iff h ax xy yb).mpr ((sound_complete p).mp z x y ax xy yb)
  · intro z
    apply (sound_complete p).mpr
    exact fun x y ax xy yb=>(interval_receipt_iff h ax xy yb).mp (z x y ax xy yb)

theorem rejected_receipt {p : Tree a b} {G : RationalDensity.Graph} (h : Certified p G)
    (bad : check p=false) :
    ∃ x, rejection p=some x ∧ lt a x ∧ lt x b ∧
      ¬Agree (ordinary G a x) (constant (increment (raw p) a x)) := by
  obtain ⟨x,e,ax,xb,f⟩ := rejects p bad
  exact ⟨x,e,ax,xb,fun q=>f ((interval_receipt_iff h (refl _) ax (weak xb)).mp q)⟩

#print axioms checked_receipts
#print axioms rejected_receipt
#print axioms check_quiet
#print axioms sound_complete
#print axioms sample
#print axioms rejects
#print axioms invariant
#print axioms rebracket_check
end RawSeamCheck
