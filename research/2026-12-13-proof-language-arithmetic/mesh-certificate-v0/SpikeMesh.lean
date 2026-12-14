import SpikeCharge
set_option autoImplicit false
namespace Spike
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}


open FamilyFTC (changeAt)
open TubeSlope (oriented)
open NamedContinuity (clip join reverse close_of_agree)


open TubePatch (Field supplied)
open RealGrid (score Tagged Fine)
variable {Q D : Field}



open TubeDivision (WeakRun WeakDivisions Gauge)
open TubePatch (smaller larger)
variable {R : Gauge}


variable {i o : Int} {f g : Nat → Int}
variable {D : Plan} {c : Int}
abbrev Data := Point → Point → Prop
variable {F J : Data}


inductive Mesh (F : Data) (k : Int) : Point → Point → Family → Prop where
  | leaf {X Y T Z} : less X Y → Fine k X Y → Tagged X T Y → F T Z →
      Mesh F k X Y (score X Y Z)
  | join {X Y Z S U} : Mesh F k X Y S → Mesh F k Y Z U → Mesh F k X Z (pair S U)

theorem ordered (h : Mesh F k X Y S) : less X Y := by
  induction h with
  | leaf z => exact z
  | join _ _ l r => exact CutHost.trans l r

theorem ready (h : Mesh F k X Y S) : Ready S := by
  induction h with
  | leaf => exact RealGrid.weight _ _ _
  | join _ _ l r =>
    exact ⟨PiecewiseMesh.supply.mpr ⟨l.1,r.1⟩,PiecewiseMesh.close l.2 r.2⟩

-- The witness chooses a baseline value *at the same tag*, and either
-- charges no slot or supplies actual equality of both completed cuts.
def Receipt (F J : Data) (D : Plan) (hj : 0<j) :=
  ∀ T Z, F T Z → ∃ W i, J T W ∧ (i=0 ∨ ∃ r, r<D.size ∧
    CutHost.Same T (D.mark r) ∧ i=D.amp r) ∧
    ∀ n, ∃ v w, Late (guess Z) n v ∧ Late (guess W) n w ∧
      Pad v w (add (unit hj) (amp D i))

def Sync (S U : Family) (X Y : Point) (D : Plan) (i : Int) (hk : 0<k) (hj : 0<j) :=
  ∀ n, ∃ m, ∀ x y, Late (guess X) m x → Late (guess Y) m y →
    ∃ v w, Late S n v ∧ Late U n w ∧ Pad v w (budget D i hk hj x y)

theorem issue (t : Tagged X T Y) (e : i=0 ∨ ∃ r, r<D.size ∧
    CutHost.Same T (D.mark r) ∧ i=D.amp r) :
    0≤i ∧ ∃ f, Valid D X Y f ∧ bill D f = i := by
  rcases e with rfl|⟨r,h,c,rfl⟩
  · exact ⟨refl _,_,fun _ _ => .inl rfl,billZero D⟩
  refine ⟨D.nonneg _ h,single r,?_,billOne D _ h⟩
  intro l _
  unfold single
  by_cases a : r=l
  · subst l
    rw [if_pos rfl]
    exact .inr (.inl ⟨rfl,fun p u => (c p).1.mp (t.1 p u),
      fun p u => (c p).2.mp (t.2 p u)⟩)
  rw [if_neg a]
  exact .inl rfl

theorem match_mesh (hk : 0<k) (hj : 0<j) (d : Receipt F J D hj)
    (h : Mesh F k X Y S) :
    ∃ U f, Mesh J k X Y U ∧ Valid D X Y f ∧ Sync S U X Y D (bill D f) hk hj := by
  induction h with
  | @leaf X Y T Z xy e t z =>
    obtain ⟨W,i,u,r,g⟩ := d T Z z
    obtain ⟨hi,f,vf,bf⟩ := issue t r
    refine ⟨_,f,.leaf xy e t u,vf,?_⟩
    rw [bf]
    intro n
    obtain ⟨v,w,v',w',p⟩ := g n
    obtain ⟨l,r,a,b,short⟩ := e
    obtain ⟨o,hl⟩ := RealGrid.left a
    obtain ⟨s,hr⟩ := RealGrid.right b
    obtain ⟨j',hj',m,sep⟩ := WindowRate.wide xy
    refine ⟨(n+m)+(o+s),?_⟩
    intro x y hx hy
    have a' := Nat.le_trans (Nat.le_add_right n m) (Nat.le_add_right (n+m) (o+s))
    have b' := Nat.le_trans (Nat.le_add_left m n) (Nat.le_add_right (n+m) (o+s))
    have c' := Nat.le_trans (Nat.le_add_right o s) (Nat.le_add_left (o+s) (n+m))
    have d' := Nat.le_trans (Nat.le_add_left s o) (Nat.le_add_left (o+s) (n+m))
    have z' := weak (RelationalTail.pos hj' (sep x y (lower_cutoff b' hx) (lower_cutoff b' hy)))
    have e' : ¬Sep k x y := fun bad => short (CutMesh.left hk (weak (hl _ (lower_cutoff c' hx)))
      (CutMesh.right hk (weak (hr _ (lower_cutoff d' hy))) bad))
    exact ⟨_,_,⟨n,Nat.le_refl _,x,y,v,lower_cutoff a' hx,lower_cutoff a' hy,v',rfl⟩,
      ⟨n,Nat.le_refl _,x,y,w,lower_cutoff a' hx,lower_cutoff a' hy,w',rfl⟩,cell hk hj hi z' e' p⟩
  | @join X Y Z S V l r h g =>
    obtain ⟨U,f,u,v,p⟩ := h
    obtain ⟨W,g',w,t,q⟩ := g
    refine ⟨_,fun i => f i + g' i,.join u w,
      fun i e => splice (ordered l) (ordered r) (v i e) (t i e),?_⟩
    rw [billAdd]
    intro n
    obtain ⟨i,a⟩ := p n
    obtain ⟨j,b⟩ := q n
    obtain ⟨y,s⟩ := RealGrid.supply Y (i+j)
    refine ⟨i+j,?_⟩
    intro x z hx hz
    have m := Nat.le_add_right i j
    have o := Nat.le_add_left j i
    obtain ⟨v,w,l,r,e⟩ := a _ _ (lower_cutoff m hx) (lower_cutoff m s)
    obtain ⟨t,q,u,h,f⟩ := b _ _ (lower_cutoff o s) (lower_cutoff o hz)
    exact ⟨_,_,assemble l u,assemble r h,append hk hj e f⟩

theorem estimate (hk : 0<k) (hj : 0<j) (d : Receipt F J D hj)
    (h : Mesh F k X Y S) :
    ∃ U, Mesh J k X Y U ∧ Sync S U X Y D (2*mass D) hk hj := by
  obtain ⟨U,_,h,v,p⟩ := match_mesh hk hj d h
  refine ⟨U,h,?_⟩
  intro n
  obtain ⟨m,g⟩ := p n
  refine ⟨m,?_⟩
  intro x y hx hy
  obtain ⟨u,w,a,b,r⟩ := g x y hx hy
  exact ⟨_,_,a,b,inflate r (expand hk hj (pay v))⟩

#print axioms ordered
#print axioms ready
#print axioms issue
#print axioms match_mesh
#print axioms estimate
end Spike
