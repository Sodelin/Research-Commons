import SpikeInvoice
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

-- A tariff is the exact set of permitted bills for a fixed tree of
-- endpoint, tag and ordinate data. It mentions no score or limit family.
def rect (X Y A B : Point) (d : Value) :=
  ∃ x y a b, X.L x ∧ Y.U y ∧ A.L a ∧ B.U b ∧ d = area x y (width a b)

def combine_fees (P Q : Value → Prop) (d : Value) :=
  ∃ e f, P e ∧ Q f ∧ d = add e f

inductive Tariff (F : Data) (k : Int) :
    Point → Point → (Value → Prop) → Prop where
  | leaf {X Y T A V B} :
      less X Y → Fine k X Y → Tagged X T Y → F T A → Tagged X V Y → F V B →
      (¬less B A) → Tariff F k X Y (rect X Y A B)
  | join {X M Y P Q} :
      Tariff F k X M P → Tariff F k M Y Q → Tariff F k X Y (combine_fees P Q)

-- All choices of outer bounds must pay for the very same score pair.
theorem Wedge.tariff (w : Wedge F k X Y L R) :
    ∃ P, Tariff F k X Y P ∧ ∀ d, P d → Invoice F k X Y L R d := by
  induction w with
  | leaf o g t a z b e =>
    refine ⟨_,.leaf o g t a z b e,?_⟩
    rintro _ ⟨_,_,_,_,l,r,i,j,rfl⟩
    exact .leaf o g t a z b e l r i j
  | join _ _ l r =>
    obtain ⟨_,p,f⟩ := l
    obtain ⟨_,q,g⟩ := r
    refine ⟨_,.join p q,?_⟩
    rintro _ ⟨_,_,u,v,rfl⟩
    exact .join (f _ u) (g _ v)

theorem Tariff.realize {P : Value → Prop} (f : Tariff F k X Y P) :
    ∃ L R, Wedge F k X Y L R ∧ ∀ n, ∃ d u v,
      P d ∧ Late L n u ∧ Late R n v ∧ Same d (width u v) := by
  induction f with
  | @leaf X Y T A V B o g t i w j h =>
    refine ⟨_,_,.leaf o g t i w j h,?_⟩
    intro n
    obtain ⟨x,y,l,r,_,p,q⟩ := outside (CutHost.asymm o) n
    obtain ⟨a,b,u,v,_,z,s⟩ := outside h n
    exact ⟨_,area x y a,area x y b,⟨x,y,a,b,l,r,u,v,rfl⟩,
      ⟨n,Nat.le_refl _,x,y,a,p,q,z,rfl⟩,⟨n,Nat.le_refl _,x,y,b,p,q,s,rfl⟩,
      rectangle x y a b⟩
  | join _ _ l r =>
    obtain ⟨_,_,f,h⟩ := l
    obtain ⟨_,_,g,t⟩ := r
    refine ⟨_,_,.join f g,?_⟩
    intro n
    obtain ⟨d,a,b,i,p,q,w⟩ := h n
    obtain ⟨e,x,y,j,u,v,z⟩ := t n
    exact ⟨_,_,_,⟨d,e,i,j,rfl⟩,assemble p u,assemble q v,by rw [joined]; exact carryAdd w z⟩

def Cheap (F : Data) (X Y : Point) (hk : 0<k) (n : Nat) :=
  ∀ P, Tariff F (stage n) X Y P → ∃ d, P d ∧ lt d (unit hk)

theorem Spread.cheap (d : Spread F X Y k n) (hk : 0<k) : Cheap F X Y hk n := by
  intro P w
  obtain ⟨L,R,g,h⟩ := w.realize
  obtain ⟨_,t⟩ := g.link
  have e := g.positive
  obtain ⟨i,f⟩ := center e.lo.2 (positive n)
  obtain ⟨j,r⟩ := center e.hi.2 (positive n)
  obtain ⟨b,p,q,u,x,y,s⟩ := h (i+j)
  have v := (affordable hk).mpr (d _ _ _ p q t (f _ (lower_cutoff (Nat.le_add_right _ _) x))
    (r _ (lower_cutoff (Nat.le_add_left _ _) y)))
  exact ⟨b,u,TubePatch.larger (asle s) v⟩

theorem Cheap.receipts {hk : 0<k} (h : Cheap F X Y hk n) : Receipts F X Y hk n := by
  intro L R w
  obtain ⟨_,t,i⟩ := w.tariff
  obtain ⟨d,p,q⟩ := h _ t
  exact ⟨d,i _ p,q⟩

theorem tariff_criterion :
    Ready (ordinary F X Y) ↔
    Supply (ordinary F X Y) ∧ ∀ k : Int, ∀ hk : 0<k, ∃ n, Cheap F X Y hk n := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro k hk
    obtain ⟨n,d⟩ := (criterion.mp h).2 _ hk
    exact ⟨n,d.cheap hk⟩
  rintro ⟨s,f⟩
  refine invoice_criterion.mpr ⟨s,?_⟩
  intro k hk
  obtain ⟨n,d⟩ := f _ hk
  exact ⟨n,d.receipts⟩

theorem Rich.tag {G : RationalDensity.Graph}
    (w : RealGrid.Partition G a b k X Y S) (s : Rich F X Y) : ∃ L, Mesh F k X Y L := by
  induction w with
  | @leaf X Y T Z o f _ _ =>
    obtain ⟨z,xz,yz⟩ := o
    obtain ⟨p,pz,xp⟩ := X.core.right z xz
    obtain ⟨V,W,tp,tz,e⟩ := s p z xp pz yz
    exact ⟨_,.leaf (T:=V) ⟨z,xz,yz⟩ f
      ⟨fun _ l => CutAudit.down V.core (weak (CutAudit.separated X.core l xp)) tp,
       fun _ u => CutAudit.up V.core (weak (CutAudit.separated Y.core yz u)) tz⟩ e⟩
  | join a b l r =>
    obtain ⟨_,f⟩ := l (s.left (GridReadout.ordered b))
    obtain ⟨_,g⟩ := r (s.right (GridReadout.ordered a))
    exact ⟨_,.join f g⟩

theorem available : Supply (ordinary F X Y) ↔ less X Y ∧ Rich F X Y := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,f,_⟩ := h 0
    exact ⟨ordered f,fun _ _ p t q => Path.interior_tag h p t q⟩
  rintro ⟨o,s⟩ n
  obtain ⟨a,l⟩ := X.left
  obtain ⟨b,r⟩ := Y.right
  have u : Span a b X Y := ⟨fun _ e => CutAudit.down X.core (weak e) l,o,
    fun _ e => CutAudit.up Y.core (weak e) r⟩
  have t : RationalDensity.Dense (fun _ _ => True) a b :=
    fun x _ _ ax xb px xq => ⟨x,x,ax,xb,px,xq,True.intro⟩
  obtain ⟨_,g⟩ := RealWindow.every t u n
  obtain ⟨L,d⟩ := Rich.tag g s
  obtain ⟨v,p⟩ := TubeDivision.possible (ready d) (positive n)
  exact ⟨v,n,Nat.le_refl _,L,d,p⟩

-- The entire right side now speaks only of the input relation, its
-- domain and finite, rationally priced cell data, not integral readings.
theorem finite_test :
    Ready (ordinary F X Y) ↔ less X Y ∧ Rich F X Y ∧
      ∀ k : Int, ∀ hk : 0<k, ∃ n, Cheap F X Y hk n := by
  constructor
  · intro h
    obtain ⟨o,s⟩ := available.mp h.1
    exact ⟨o,s,(tariff_criterion.mp h).2⟩
  rintro ⟨o,s,d⟩
  exact tariff_criterion.mpr ⟨available.mpr ⟨o,s⟩,d⟩

#print axioms Rich.tag
#print axioms available
#print axioms finite_test
#print axioms Wedge.tariff
#print axioms Tariff.realize
#print axioms Spread.cheap
#print axioms Cheap.receipts
#print axioms tariff_criterion
end Twin
end Spike.Stack
