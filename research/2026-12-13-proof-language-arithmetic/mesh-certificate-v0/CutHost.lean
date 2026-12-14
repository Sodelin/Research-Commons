import HostLimit
import CanonicalCut
set_option autoImplicit false
namespace CutHost
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open CutAudit (Core lt)
open RelationalTail (Family Lower Upper Supply Cauchy Sep mid)
open HostLimit (Host Reads Tends)

structure Point where
  L : Value → Prop
  U : Value → Prop
  core : Core L U
  left : ∃ p, L p
  right : ∃ p, U p

def less (X Y : Point) := ∃ p, X.U p ∧ Y.L p

variable {X Y Z : Point} {p q : Value} {F : Family}

private theorem middle {x y : Value} (h : lt x y) : lt x (mid x y) ∧ lt (mid x y) y := by
  have d : 1≤y.v*x.d-x.v*y.d := (gap _ _).mp h
  have c : Sep (x.d*y.d) x y := by
    have j := scale (mulPos x.pos y.pos) d
    rw [timesComm _ 1,Int.one_mul] at j
    exact j
  have s := RelationalTail.halve c
  have k := mulPos (positive 1) (mulPos x.pos y.pos)
  exact ⟨RelationalTail.pos k s.1,RelationalTail.pos k s.2⟩


private theorem rational (x : Value) : Core (fun y => lt y x) (fun y => lt x y) := by
  constructor
  · exact fun _ l u => noLt (weak l) u
  · intro a b t
    by_cases e : a.v*x.d<x.v*a.d
    · exact .inl e
    apply Or.inr
    have f := scale b.pos (order e)
    have g := ltScale x.pos t
    apply ltUnscale a.pos
    simp only [slide,switch,timesComm] at f g ⊢
    exact weakStrict f g
  · intro a t
    exact ⟨_,(middle t).1,(middle t).2⟩
  intro a t
  exact ⟨_,(middle t).2,(middle t).1⟩

def rat (x : Value) : Point := by
  have d : ¬Sep 1 x x := fun e => noLt (refl _) (RelationalTail.pos (positive 0) e)
  have h := (GaugeBalls.interval (show (0:Int)<1 from positive 0)).mpr (And.intro d d)
  exact ⟨fun y => lt y x,fun y => lt x y,rational x,⟨_,h.1⟩,⟨_,h.2⟩⟩

theorem left : less (rat p) X ↔ X.L p := by
  constructor
  · rintro ⟨q,t,f⟩
    exact CutAudit.down X.core (weak t) f
  intro l
  obtain ⟨q,t,f⟩ := X.core.left p l
  exact ⟨q,t,f⟩

theorem right : less X (rat p) ↔ X.U p := by
  constructor
  · rintro ⟨q,f,t⟩
    exact CutAudit.up X.core (weak t) f
  intro u
  obtain ⟨q,t,f⟩ := X.core.right p u
  exact ⟨q,f,t⟩

theorem trans (a : less X Y) (b : less Y Z) : less X Z := by
  obtain ⟨p,x,y⟩ := a
  obtain ⟨q,v,z⟩ := b
  exact ⟨p,x,CutAudit.down Z.core (weak (CutAudit.separated Y.core y v)) z⟩

theorem asymm (a : less X Y) (b : less Y X) : False := by
  obtain ⟨p,u,l⟩ := trans a b
  exact X.core.apart p l u

theorem cotrans (a : less X Y) (Z : Point) : less X Z ∨ less Z Y := by
  obtain ⟨p,x,y⟩ := a
  obtain ⟨q,t,f⟩ := Y.core.left p y
  exact (Z.core.locate p q t).imp (fun z => ⟨p,x,z⟩) (fun z => ⟨q,z,f⟩)

theorem dense (a : less X Y) : ∃ p, less X (rat p) ∧ less (rat p) Y := by
  obtain ⟨p,x,y⟩ := a
  exact ⟨p,right.mpr x,left.mpr y⟩

theorem embed : less (rat p) (rat q) ↔ lt p q := left

-- Semantic equality is axiom-free; literal equality of predicate fields
-- is used only when an external interface explicitly demands it.
def Same (X Y : Point) := ∀ p, (X.L p ↔ Y.L p) ∧ (X.U p ↔ Y.U p)

private theorem copy (h : ¬less X Y) (p : Value) : (Y.L p → X.L p) ∧ (X.U p → Y.U p) := by
  constructor
  · intro l
    obtain ⟨q,t,f⟩ := Y.core.left p l
    exact (X.core.locate p q t).resolve_right (fun e => h ⟨q,e,f⟩)
  intro u
  obtain ⟨q,t,f⟩ := X.core.right p u
  exact (Y.core.locate q p t).resolve_left (fun e => h ⟨q,f,e⟩)

theorem tight (h : ¬less X Y) (g : ¬less Y X) : Same X Y :=
  fun p => ⟨⟨(copy g p).1,(copy h p).1⟩,⟨(copy h p).2,(copy g p).2⟩⟩

def Ext := ∀ X Y, Same X Y → X=Y

theorem extensional : Ext := by
  rintro ⟨l,u,c,i,j⟩ ⟨w,v,d,a,b⟩ h
  have f : l=w := funext (fun p => propext (h p).1)
  have g : u=v := funext (fun p => propext (h p).2)
  cases f;cases g;rfl

def host (e : Ext) : Host Point :=
  ⟨less,rat,trans,asymm,fun a b => e _ _ (tight a b),cotrans,dense,embed⟩

def value (c : CutShape.IsCut F) : Point :=
  ⟨Lower F,Upper F,
    ⟨fun _ l u => noLt (refl _) (c.separated _ _ l u),c.located,c.rounded_lower,c.rounded_upper⟩,
    c.inhabited_lower,c.inhabited_upper⟩

theorem reads (e : Ext) (c : CutShape.IsCut F) : Reads (host e) F (value c) :=
  fun p => ⟨(left (X:=value c) (p:=p)).symm,(right (X:=value c) (p:=p)).symm⟩

theorem tends (e : Ext) (c : CutShape.IsCut F) : Tends (host e) F (value c) :=
  HostLimit.tends (reads e c)

def name (X : Point) : Family := CanonicalCut.name X.L X.U

theorem name_exact (X : Point) : Supply (name X) ∧ Cauchy (name X) ∧
    ∀ p, (Lower (name X) p ↔ X.L p) ∧ (Upper (name X) p ↔ X.U p) := by
  obtain ⟨_,l⟩ := X.left
  obtain ⟨_,u⟩ := X.right
  exact CanonicalCut.realize X.core l u

theorem recovered (e : Ext) (X : Point) : Tends (host e) (name X) X :=
  HostLimit.tends (fun p => ⟨((name_exact X).2.2 p).1.trans left.symm,
    ((name_exact X).2.2 p).2.trans right.symm⟩)

def concrete : Host Point := host extensional

theorem limit (c : CutShape.IsCut F) : Tends concrete F (value c) :=
  tends extensional c

theorem roundtrip (X : Point) :
    Same (value (CleanCut.cut (name_exact X).1 (name_exact X).2.1)) X :=
  (name_exact X).2.2

#print axioms concrete
#print axioms limit
#print axioms roundtrip
#print axioms rat
#print axioms embed
#print axioms dense
#print axioms tight
#print axioms host
#print axioms extensional
#print axioms value
#print axioms tends
#print axioms name_exact
#print axioms recovered
end CutHost
