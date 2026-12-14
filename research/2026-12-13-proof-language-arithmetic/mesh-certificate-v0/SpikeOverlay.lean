import SpikeBudget
set_option autoImplicit false
namespace Spike.Stack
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



variable {I : Type} {F J : Data} {tag : I → Point} {cost : I → Value}
  {l₀ r₀ l₁ r₁ : Bool} {a₀ a₁ : Bool → Value} {U₀ U₁ : Bool → I → Prop}
  {H₀ H₁ : I → Prop} {d e : Value}

abbrev Link := Point → Point → Point → Prop
variable {G' : Link}

-- Keep the two sums paired through the actual ordered grid and tags.
inductive Overlay (F J : Data) (G : Link) (k : Int) :
    Point → Point → Family → Family → Prop where
  | leaf {X Y T Z W} : less X Y → Fine k X Y → Tagged X T Y → F T Z → J T W → G T Z W →
      Overlay F J G k X Y (score X Y Z) (score X Y W)
  | join {X Y Z S U V W} : Overlay F J G k X Y S U → Overlay F J G k Y Z V W →
      Overlay F J G k X Z (pair S V) (pair U W)

def Matches (F J : Data) (G : Link) :=
  ∀ T Z, F T Z → ∃ W, J T W ∧ G T Z W

theorem align (d : Matches F J G') (h : Mesh F k X Y S) :
    ∃ U, Overlay F J G' k X Y S U := by
  induction h with
  | leaf a b c e =>
    obtain ⟨_,j,u⟩ := d _ _ e
    exact ⟨_,.leaf a b c e j u⟩
  | join _ _ l r =>
    obtain ⟨_,f⟩ := l
    obtain ⟨_,g⟩ := r
    exact ⟨_,.join f g⟩

theorem meshes (d : Overlay F J G' k X Y S V) :
    Mesh F k X Y S ∧ Mesh J k X Y V := by
  induction d with
  | leaf a b c e f => exact ⟨.leaf a b c e,.leaf a b c f⟩
  | join _ _ l r => exact ⟨.join l.1 r.1,.join l.2 r.2⟩

-- At each tag, an arbitrary finite set of distinct co-located sources
-- can contribute. The set is permitted to depend on the entire triple.
def Claim (G : Link) (tag : I → Point) (cost : I → Value) (hj : 0<j) :=
  ∀ T Z W, G T Z W → ∃ P u, Packet cost P u ∧
    (∀ i, P i → CutHost.Same T (tag i)) ∧
    ∀ n, ∃ v w, Late (guess Z) n v ∧ Late (guess W) n w ∧ Pad v w (add (unit hj) u)

theorem two_color (hk : 0<k) (hj : 0<j) (nonneg : ∀ i, 0≤(cost i).v)
    (d : Claim G' tag cost hj) (h : Overlay F J G' k X Y S V) (l : Bool) :
    ∃ r P a, Paint tag cost X Y l r P a ∧ Dual S V X Y (add (a false) (a true)) hk hj := by
  induction h generalizing l with
  | @leaf X Y T Z W xy e t _ _ z =>
    obtain ⟨P,u,c,f,g⟩ := d T Z W z
    have hi := positive_bill nonneg c
    refine ⟨_,_,_,start l c t f,?_⟩
    rw [pay_sum]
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
      ⟨n,Nat.le_refl _,x,y,w,lower_cutoff a' hx,lower_cutoff a' hy,w',rfl⟩,cell (D:=coin u) hk hj hi z' e' p⟩
  | @join X Y Z S U V W a b h g =>
    obtain ⟨l',P,f,c,v⟩ := h l
    obtain ⟨r,Q,z,u,w⟩ := g (!l')
    have p := paint (ordered (meshes a).1) (ordered (meshes b).1) c u
    refine ⟨_,_,_,p,?_⟩
    dsimp only
    rw [exchange]
    exact sum_dual hk hj v w

theorem estimate (hk : 0<k) (hj : 0<j) (nonneg : ∀ i, 0≤(cost i).v)
    (b : Bounded cost e) (d : Claim G' tag cost hj) (h : Overlay F J G' k X Y S V) :
    Dual S V X Y (add e e) hk hj := by
  obtain ⟨_,_,_,p,u⟩ := two_color hk hj nonneg d h false
  exact cap_dual hk hj u (both (b _ _ (p false).1) (b _ _ (p true).1))

#print axioms align
#print axioms meshes
#print axioms two_color
#print axioms estimate
end Spike.Stack
