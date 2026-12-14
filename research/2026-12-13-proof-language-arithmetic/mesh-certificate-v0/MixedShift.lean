import MixedCriterion
set_option autoImplicit false
namespace MixedShift
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open RelationalTail (Sep)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

-- Rational order arithmetic from IntrinsicGauge.
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]


private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩


open RelationalTail (lower_cutoff)
variable {G : Graph} {F : Step a c} {L W : Family}

-- Neither family is assumed to be inhabited, single-valued or Cauchy.
-- A paired sample must remain late at the given cutoff, not just
-- somewhere in the family. The common mesh makes this possible.
def Tracks (L W : Family) (t : Value) :=
  ∀ k : Int, 0<k → ∀ m, ∃ n,
    (∀ x, Late L n x → ∃ y, Late W m y ∧ Near k (add x t) y) ∧
    (∀ y, Late W n y → ∃ x, Late L m x ∧ Near k (add x t) y)

theorem paired (G : Graph) (F : Step a c) : Tracks (base G a c) (mixed G F) (total F) := by
  intro k hk m
  obtain ⟨n,p⟩ := approx F hk
  have close {i : Nat} (h : m+n≤i) (g : Grid (stage i) a c) (u v : Value)
      (f : Sample g F v) : Near k (add u (total F)) (add u v) := by
    obtain ⟨lo,hi⟩ := p v ⟨i,Nat.le_trans (Nat.le_add_left _ _) h,g,f⟩
    rw [sym u,sym u]
    exact ⟨fun bad => hi ((shiftSep _ _ _ _).mp bad),fun bad => lo ((shiftSep _ _ _ _).mp bad)⟩
  refine ⟨m+n,?_,?_⟩
  · rintro x ⟨i,h,g,e⟩
    obtain ⟨v,f⟩ := StepMesh.supplied g F
    exact ⟨_,⟨i,Nat.le_trans (Nat.le_add_right _ _) h,g,x,v,e,f,rfl⟩,close h g x v f⟩
  rintro y ⟨i,h,g,x,v,e,f,rfl⟩
  exact ⟨_,⟨i,Nat.le_trans (Nat.le_add_right _ _) h,g,e⟩,close h g x v f⟩

theorem translate {t : Value} (h : Tracks L W t) (p : Value) :
    (Lower W (add p t) ↔ Lower L p) ∧ (Upper W (add p t) ↔ Upper L p) := by
  constructor
  · constructor
    · rintro ⟨k,hk,n,r⟩
      have g := mulPos (positive 1) hk
      obtain ⟨m,u,_⟩ := h _ g n
      refine ⟨_,g,m,?_⟩
      intro x e
      obtain ⟨y,f,q,_⟩ := u x e
      exact (shiftSep _ _ _ _).mp ((RelationalTail.split (r y f) (add x t)).resolve_right q)
    rintro ⟨k,hk,n,r⟩
    have g := mulPos (positive 1) hk
    obtain ⟨m,_,u⟩ := h _ g n
    refine ⟨_,g,m,?_⟩
    intro y e
    obtain ⟨x,f,_,q⟩ := u y e
    exact (RelationalTail.split ((shiftSep p x t _).mpr (r x f)) y).resolve_right q
  constructor
  · rintro ⟨k,hk,n,r⟩
    have g := mulPos (positive 1) hk
    obtain ⟨m,u,_⟩ := h _ g n
    refine ⟨_,g,m,?_⟩
    intro x e
    obtain ⟨y,f,_,q⟩ := u x e
    exact (shiftSep _ _ _ _).mp ((RelationalTail.split (r y f) (add x t)).resolve_left q)
  rintro ⟨k,hk,n,r⟩
  have g := mulPos (positive 1) hk
  obtain ⟨m,_,u⟩ := h _ g n
  refine ⟨_,g,m,?_⟩
  intro y e
  obtain ⟨x,f,q,_⟩ := u y e
  exact (RelationalTail.split ((shiftSep x p t _).mpr (r x f)) y).resolve_left q

theorem strict (G : Graph) (F : Step a c) (p : Value) :
    (Lower (mixed G F) (add p (total F)) ↔ Lower (base G a c) p) ∧
    (Upper (mixed G F) (add p (total F)) ↔ Upper (base G a c) p) :=
  translate (paired G F) p

#print axioms paired
#print axioms translate
#print axioms strict

open OrientedCut (neg)
open AdjacentSplice (Same)
open CutShape (IsCut)

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g





private theorem offset (p t : Value) : Same (add (add p (neg t)) t) p := by
  rw [assoc]
  have z : (add (neg t) t).v=0 := by
    dsimp only [add,AdjacentSplice.plus,OrientedCut.neg]
    rw [timesComm (-t.v),timesNeg,timesComm t.d t.v,comm,inverse]
  unfold Same
  change (p.v*(add (neg t) t).d+(add (neg t) t).v*p.d)*p.d=
    p.v*(p.d*(add (neg t) t).d)
  rw [z,zeroTimes,Int.add_zero,slide,timesComm _ p.d]

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

private theorem shiftLt (x y z : Value) : lt (add x z) (add y z) ↔ lt x y :=
  ⟨fun h => RelationalTail.pos (mulPos (add x z).pos (add y z).pos)
    ((shiftSep x y z _).mp (gapSep h)),fun h => RelationalTail.pos (mulPos x.pos y.pos)
    ((shiftSep x y z _).mpr (gapSep h))⟩

def Tests (L W : Family) (t : Value) :=
  ∀ p, (Lower W (add p t) ↔ Lower L p) ∧ (Upper W (add p t) ↔ Upper L p)

theorem reflect {t : Value} (e : Tests L W t) : Tests W L (neg t) := by
  intro p
  have f := asle (offset p t)
  have g := asle (show Same _ _ from (offset p t).symm)
  exact ⟨(e (add p (neg t))).1.symm.trans
    ⟨CleanCut.lower_closed g,CleanCut.lower_closed f⟩,
    (e (add p (neg t))).2.symm.trans ⟨CleanCut.upper_closed f,CleanCut.upper_closed g⟩⟩

theorem pullback {t : Value} (e : Tests L W t) (w : IsCut W) : IsCut L := by
  have f := reflect e
  obtain ⟨x,h⟩ := w.inhabited_lower
  obtain ⟨y,g⟩ := w.inhabited_upper
  refine ⟨⟨_,(f x).1.mpr h⟩,⟨_,(f y).2.mpr g⟩,fun _ _ => CleanCut.lower_closed,
    fun _ _ => CleanCut.upper_closed,?_,?_,?_,?_⟩
  · intro p l
    obtain ⟨q,u,v⟩ := w.rounded_lower _ ((e p).1.mpr l)
    exact ⟨_,(shiftLt _ _ _).mp (tt u (asle (show Same _ _ from (offset q t).symm))),(f q).1.mpr v⟩
  · intro p l
    obtain ⟨q,u,v⟩ := w.rounded_upper _ ((e p).2.mpr l)
    exact ⟨_,(shiftLt _ _ _).mp (tl (asle (offset q t)) u),(f q).2.mpr v⟩
  · intro p q l u
    exact (shiftLt p q t).mp (w.separated _ _ ((e p).1.mpr l) ((e q).2.mpr u))
  intro p q pq
  exact (w.located _ _ ((shiftLt p q t).mpr pq)).imp (e p).1.mp (e q).2.mp

theorem cut (G : Graph) (F : Step a c) :
    IsCut (mixed G F) ↔ IsCut (base G a c) :=
  ⟨pullback (strict G F),pullback (reflect (strict G F))⟩

#print axioms reflect
#print axioms pullback
#print axioms cut
end MixedShift
