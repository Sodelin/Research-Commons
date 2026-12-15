import IndependentTagBounds
set_option autoImplicit false
namespace RelationalIntegralSqueeze
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Late Supply Cauchy Below Sep lower_cutoff)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open CutHost (Point)
open RealWindow (Span readings)
variable {G H L U : Graph} {a b : Value}

private theorem often_below {L R : Family} (c : Cauchy L) (d : Cauchy R)
    (w : ∀ n j, 0<j → ∃ x y, Late L n x ∧ Late R n y ∧ ¬Sep j y x) : Below L R := by
  intro j hj
  have t := mulPos (positive 1) hj
  have v := mulPos (positive 1) t
  obtain ⟨n,f⟩ := c _ v
  obtain ⟨m,g⟩ := d _ t
  obtain ⟨a,b,ha,hb,p⟩ := w (n+m) _ v
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  have u := (RelationalTail.split bad b).resolve_left (g b y (lower_cutoff (Nat.le_add_left _ _) hb)
    (lower_cutoff (Nat.le_add_left _ _) hy))
  exact f x a (lower_cutoff (Nat.le_add_right _ _) hx)
    (lower_cutoff (Nat.le_add_right _ _) ha) ((RelationalTail.split u a).resolve_left p)




open MixedMesh (stage)
open NamedCompletedSeams (completed Anchor)
variable {X Y : Point}
private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))

theorem represented (g : Integrates G a b) (h : Integrates H a b) (s : Span a b X Y)
    (p : ∀ x y, le a x → lt x y → le y b → Below (ordinary G x y) (ordinary H x y)) : Below (readings G a b X Y) (readings H a b X Y) := by
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have d := (OrdinaryTag.supply.mp g.1).2
  have q : Below (completed a b X Y (ordinary G)) (completed a b X Y (ordinary H)) := by
    apply often_below (NamedCompletedSeams.cauchy g eg sg s)
      (NamedCompletedSeams.cauchy h eh sh s)
    intro n j hj
    obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges d s n
    have xx := NamedWindowTransfer.from_late l ⟨ax,Spike.Stack.transV (weak xy) yb⟩
    have yy := NamedWindowTransfer.from_late r ⟨Spike.Stack.transV ax (weak xy),yb⟩
    obtain ⟨m,e⟩ := p x y ax xy yb j hj
    have G' := (IntrinsicNamedAddition.restrict g ax xy yb).1
    have H' := (IntrinsicNamedAddition.restrict h ax xy yb).1
    obtain ⟨i,f⟩ := MixedCriterion.law G'.2 (stage n) (positive n)
    obtain ⟨k,g⟩ := MixedCriterion.law H'.2 (stage n) (positive n)
    obtain ⟨u,lu⟩ := G'.1 ((i+k)+m)
    obtain ⟨v,lv⟩ := H'.1 ((i+k)+m)
    have iu := lower_cutoff (Nat.le_trans (Nat.le_add_right i k) (Nat.le_add_right _ m)) lu
    have kv := lower_cutoff (Nat.le_trans (Nat.le_add_left k i) (Nat.le_add_right _ m)) lv
    have mu := lower_cutoff (Nat.le_add_left m (i+k)) lu
    have mv := lower_cutoff (Nat.le_add_left m (i+k)) lv
    have au : Anchor (stage n) (ordinary G x y) u := ⟨i,fun z l=>⟨f z u l iu,f u z iu l⟩⟩
    have av : Anchor (stage n) (ordinary H x y) v := ⟨k,fun z l=>⟨g z v l kv,g v z kv l⟩⟩
    have u' : Late (completed a b X Y (ordinary G)) n u := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,au⟩
    have v' : Late (completed a b X Y (ordinary H)) n v := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,av⟩
    exact ⟨_,_,u',v',e _ _ mu mv⟩
  exact chain (NamedCompletedSeams.supply h eh sh s)
    (chain (NamedCompletedSeams.supply g eg sg s) (NamedCompletedSeams.agreement g eg sg s).1 q)
    (NamedCompletedSeams.agreement h eh sh s).2


def Order (G H : Graph) (a b : Value) :=
  ∀ x y, le a x → lt x y → le y b → Below (ordinary G x y) (ordinary H x y)

def GapOften (L U : Family) (j : Int) :=
  ∀ n, ∃ l u, Late L n l ∧ Late U n u ∧ ¬Sep j l u

theorem cauchy_of_squeeze {F : Family}
    (h : ∀ j : Int, 0<j → ∃ L U, Below L F ∧ Below F U ∧ GapOften L U j) : Cauchy F := by
  intro j hj
  have d := mulPos (positive 1) hj
  have dd := mulPos (positive 1) d
  obtain ⟨L,U,lf,fu,g⟩ := h _ dd
  obtain ⟨n,v⟩ := lf _ d
  obtain ⟨m,w⟩ := fu _ dd
  obtain ⟨l,u,ll,uu,q⟩ := g (n+m)
  refine ⟨n+m,?_⟩
  intro x y hx hy hxy
  have r := Nat.le_add_right n m
  have t := Nat.le_add_left m n
  have p := (RelationalTail.split hxy l).resolve_left (v l y (lower_cutoff r ll) (lower_cutoff r hy))
  have z := (RelationalTail.split p u).resolve_right (w x u (lower_cutoff t hx) (lower_cutoff t uu))
  exact q z

theorem exact_criterion {F : Family} (s : Supply F) :
    Cauchy F ↔ (∀ j : Int, 0<j → ∃ L U, Below L F ∧ Below F U ∧ GapOften L U j) := by
  refine ⟨?_,cauchy_of_squeeze⟩
  intro c j hj
  refine ⟨F,F,c,c,?_⟩
  intro n
  obtain ⟨y,t⟩ := s n
  exact ⟨y,y,t,t,fun bad=>noLt (refl _) (RelationalTail.pos hj bad)⟩

theorem squeeze_agreement {L F U : Family} (s : Supply L) (t : Supply U)
    (v : Below L F) (w : Below F U) (q : Below U L) :
    Agree F L ∧ Agree F U :=
  ⟨⟨chain t w q,v⟩,⟨w,chain s q v⟩⟩

def Squeeze (H : Graph) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ (L U : Graph), Integrates L a b ∧ Integrates U a b ∧
    IndependentTagBounds.Lower H L a b ∧ IndependentTagBounds.Upper H U a b ∧
    GapOften (ordinary L a b) (ordinary U a b) j

theorem integrates (h : Supply (ordinary H a b)) (p : Squeeze H a b) : Integrates H a b := by
  refine ⟨h,CleanCut.cut h (cauchy_of_squeeze ?_)⟩
  intro j hj
  obtain ⟨L,U,l,u,p₁,p₂,q⟩ := p j hj
  exact ⟨ordinary L a b,ordinary U a b,IndependentTagBounds.lower l p₁,IndependentTagBounds.upper u p₂,q⟩

theorem bracket (h : Supply (ordinary H a b)) (p : Squeeze H a b)
    (l : Integrates L a b) (u : Integrates U a b) (lh : Order L H a b) (hu : Order H U a b)
    (s : Span a b X Y) :
    Below (readings L a b X Y) (readings H a b X Y) ∧
      Below (readings H a b X Y) (readings U a b X Y) := by
  have g := integrates h p
  exact ⟨represented l g s lh,represented g u s hu⟩

#print axioms represented
#print axioms cauchy_of_squeeze
#print axioms exact_criterion
#print axioms squeeze_agreement
#print axioms integrates
#print axioms bracket
end RelationalIntegralSqueeze

