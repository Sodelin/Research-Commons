import DensePrefixEndpointObstruction
set_option autoImplicit false
namespace DensePrefixTailRepair
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Supply Cauchy Late Sep)
open FreeSeam (Block Local)
open SignedOrderCore PairArithmetic
open MovingWindow (Near)
open CutAudit (lt)
open WindowSlope (le area)
open EndpointMotion (add)
open MixedMesh (stage base)
variable {a b : Value} {G H : Graph} {D : Value → Prop}

def Cofinal (H : Graph) (a b : Value) :=
  ∀ x, lt a x → lt x b → ∃ y, lt x y ∧ le y b ∧ Integrates H a y

/-- It is the terminal block's oscillation, not its absolute magnitude,
    that is required to shrink. -/
def TailControl (H : Graph) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ x, lt a x ∧ lt x b ∧ ∃ n : Nat, ∀ i r,
    n≤i → n≤r → ∀ v w, Block H a b (stage i) x b v →
      Block H a b (stage r) x b w → ¬Sep j w v

private theorem stageLe {i r : Nat} (h : i≤r) : stage i≤stage r := by
  have q : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin q (refl _)

private theorem wide {x y : Value} (xy : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp xy)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

private theorem truncate {x y v : Value} {k : Int} (hk : 0<k) (g : Sep k x y)
    (h : Block H a b k a x v) : Block H a y k a x v :=
  FreeSeam.keep h (by
    intro t w at' tb tag o ao ox near
    refine ⟨at',order (fun yt=>near.1 (CutMesh.left hk ox (CutMesh.right hk (weak yt) g))),tag⟩)

private theorem add_close (j : Int) {v w x y : Value}
    (e : ¬Sep (2*j) v w) (f : ¬Sep (2*j) x y) : ¬Sep j (add v x) (add w y) := by
  intro h
  cases RelationalTail.split h (add w x) with
  | inl q => exact e ((FamilyFTC.shiftSep _ _ _ _).mp q)
  | inr q =>
    rw [Spike.Stack.symV w x,Spike.Stack.symV w y] at q
    exact f ((FamilyFTC.shiftSep _ _ _ _).mp q)

theorem cauchy (co : Cofinal H a b) (tails : TailControl H a b) : Cauchy (ordinary H a b) := by
  intro j hj
  have hj2 := mulPos (positive 1) hj
  obtain ⟨x,ax,xb,n,tc⟩ := tails _ hj2
  obtain ⟨y,xy,yb,good⟩ := co x ax xb
  obtain ⟨m,pc⟩ := OrdinarySqueeze.near_cauchy good.1 (MixedCriterion.law good.2) _ hj2
  obtain ⟨k,rank⟩ := oneRep (mulPos x.pos y.pos)
  change x.d*y.d=stage k at rank
  let N := (m+n)+k
  have mN : m≤N := Nat.le_trans (Nat.le_add_right m n) (Nat.le_add_right _ k)
  have nN : n≤N := Nat.le_trans (Nat.le_add_left n m) (Nat.le_add_right _ k)
  have kN : k≤N := Nat.le_add_left k _
  obtain ⟨pad⟩ := StepMesh.supply (weak xy) (stage m)
  obtain ⟨z,pr⟩ := MixedMesh.readable (OrdinaryTag.supply.mp good.1).2 (positive m)
    (weak ax) (refl _) pad
  have left (i : Nat) (ni : N≤i) {v : Value} (e : Block H a b (stage i) a x v) :
      Late (base H a y) m (add v z) := by
    have w := wide xy
    have q := tri w (rightScale (show 0<y.v*x.d-x.v*y.d from (gap _ _).mp xy)
      (rank ▸ stageLe (Nat.le_trans kN ni)))
    exact ⟨m,Nat.le_refl _,FreeSeam.join
      (FreeReflection.weaken (positive m) (stageLe (Nat.le_trans mN ni))
        (truncate (positive i) q e)) ⟨pad,pr⟩⟩
  refine ⟨N,?_⟩
  rintro v w ⟨i,ni,o⟩ ⟨r,nr,p⟩ bad
  obtain ⟨vl,vr,fl,fr,f1,f2⟩ := FreeSeam.divide (positive i)
    (OrdinaryTag.embed (positive i) o (refl _) (refl _)) (weak ax) (weak xb)
  obtain ⟨wl,wr,gl,gr,g1,g2⟩ := FreeSeam.divide (positive r)
    (OrdinaryTag.embed (positive r) p (refl _) (refl _)) (weak ax) (weak xb)
  have fl' := left i ni fl
  have gl' := left r nr gl
  have bad' := GaugeReplay.carrySep (anti g2 g1) (anti f2 f1) bad
  exact add_close j
    (fun q=>pc _ _ fl' gl' ((FamilyFTC.shiftSep _ _ _ _).mpr q))
    (tc i r (Nat.le_trans nN ni) (Nat.le_trans nN nr) vr wr fr gr) bad'

theorem dense (g : Integrates G a b) (s : Supply (ordinary H a b))
    (d : DensePrefixes.DenseSites D a b) (p : DensePrefixes.Tested D G H a b) :
    Cofinal H a b := by
  intro x ax xb
  obtain ⟨t,l,r⟩ := CutHost.dense (CutHost.embed.mpr xb)
  have xt := CutHost.embed.mp l
  have tb := CutHost.embed.mp r
  obtain ⟨y,ay,yb,xy,_,dy⟩ := d t x b (weak (TubePatch.smaller ax (weak xt))) (weak tb) xt tb
  have ay' := TubePatch.smaller ax (weak xy)
  have i := (IntrinsicNamedAddition.restrict g (refl _) ay' yb).1
  have e := p y ay' yb dy
  have c := (NamedGraph.trans i.1 ⟨e.2,e.1⟩ e).1
  have sup := OrdinaryTag.supply.mpr ⟨ay',FreeReflection.interior (OrdinaryTag.supply.mp s).2
    (refl _) ay' yb (fun _ _ _ _ h=>h)⟩
  exact ⟨y,xy,yb,sup,CleanCut.cut sup c⟩

theorem restore (g : Integrates G a b) (s : Supply (ordinary H a b))
    (d : DensePrefixes.DenseSites D a b) (p : DensePrefixes.Tested D G H a b)
    (t : TailControl H a b) :
    Integrates H a b ∧ ∀ X Y, RealWindow.Span a b X Y →
      NamedGraph.Agree (RealWindow.readings G a b X Y) (RealWindow.readings H a b X Y) := by
  have h : Integrates H a b := ⟨s,CleanCut.cut s (cauchy (dense g s d p) t)⟩
  exact ⟨h,fun _ _ q=>DensePrefixes.all_represented g h d p q⟩

/-- Geometry-only endpoint repair receipt: bound nearby ordinates and
    exhibit a rational strip whose two extreme rectangle readings are close. -/
def TerminalBox (H : Graph) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ x l u : Value, ∃ m : Int,
    lt a x ∧ lt x b ∧ 0<m ∧ Local H a b b l u m ∧
      ¬Sep (2*m) x b ∧ ¬Sep j (area x b l) (area x b u)

theorem from_box (h : TerminalBox H a b) : TailControl H a b := by
  intro j hj
  obtain ⟨x,l,u,m,ax,xb,hm,loc,tight,small⟩ := h j hj
  obtain ⟨n,eq⟩ := oneRep (mulPos (positive 1) hm)
  change 2*m=stage n at eq
  refine ⟨x,ax,xb,n,?_⟩
  intro i r ni nr v w f g e
  have F := FreeSeam.strip_bound f loc hm (eq ▸ stageLe ni) tight (weak xb) (refl _)
  have G := FreeSeam.strip_bound g loc hm (eq ▸ stageLe nr) tight (weak xb) (refl _)
  exact small (CutMesh.left hj G.1 (CutMesh.right hj F.2 e))

theorem box_restore (g : Integrates G a b) (s : Supply (ordinary H a b))
    (d : DensePrefixes.DenseSites D a b) (p : DensePrefixes.Tested D G H a b)
    (t : TerminalBox H a b) :
    Integrates H a b ∧ ∀ X Y, RealWindow.Span a b X Y →
      NamedGraph.Agree (RealWindow.readings G a b X Y) (RealWindow.readings H a b X Y) :=
  restore g s d p (from_box t)

#print axioms box_restore
#print axioms from_box
#print axioms cauchy
#print axioms dense
#print axioms restore
end DensePrefixTailRepair
