import SpikeWedge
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

open OrientedCut (neg)

def width (x y : Value) := add y (neg x)

theorem numerator (x y : Value) : (width x y).v = delta y x := by
  dsimp only [width,add,AdjacentSplice.plus,OrientedCut.neg,delta]
  rw [timesComm (-x.v),timesNeg,timesComm y.d,Int.sub_eq_add_neg]

theorem rectangle (x y a b : Value) :
    Same (area x y (width a b)) (width (area x y a) (area x y b)) := by
  unfold width
  have e : area x y (neg a) = neg (area x y a) := by
    dsimp only [area,OrientedCut.neg]
    rw [timesNeg]
  have v := GaugeLedger.linear x y b (neg a)
  rw [e] at v
  exact v

theorem joined (a b x y : Value) :
    width (add a x) (add b y) = add (width a b) (width x y) := by
  unfold width
  rw [negative,exchange]

theorem rank (l : le p x) (r : le y q) : le (width x y) (width p q) := by
  apply both r
  dsimp only [le,OrientedCut.neg]
  rw [timesComm (-x.v),timesComm (-p.v),timesNeg,timesNeg,timesComm p.d,timesComm x.d]
  exact negOrder l

theorem box (o : lt x y) (z : lt a b) (l : le p x) (r : le y q)
    (t : le u a) (s : le b v) :
    le (area x y (width a b)) (area p q (width u v)) := by
  have w := rank l r
  have h := rank t s
  have B : 0<delta q p := (gap _ _).mp (TubePatch.larger l (TubePatch.smaller o r))
  have D : 0<(width a b).v := by rw [numerator]; exact (gap _ _).mp z
  have i := scale (mulPos D (width u v).pos) w
  have j := scale (mulPos B (mulPos y.pos x.pos)) h
  rw [numerator x y,numerator p q] at i
  change _ * (delta y x * (q.d*p.d)) ≤ _ * (delta q p * (y.d*x.d)) at i
  unfold le area
  dsimp only
  simp only [slide,timesComm,SignedOrderCore.switch] at i j ⊢
  exact tri i j

theorem affordable (hk : 0<k) : lt (width x y) (unit hk) ↔ ¬Sep k x y := by
  unfold lt
  rw [numerator]
  change delta y x*k < 1*(y.d*x.d) ↔ ¬ x.d*y.d ≤ k*delta y x
  rw [Int.one_mul,timesComm y.d,timesComm (delta y x)]
  exact ⟨fun h e => noLt e h,fun e => Decidable.byContradiction (fun h => e (order h))⟩

theorem outside (h : ¬less B A) (n : Nat) :
    ∃ p q, A.L p ∧ B.U q ∧ lt p q ∧ Late (guess A) n p ∧ Late (guess B) n q := by
  obtain ⟨_,p,u,a,b,w,_⟩ := ClosureTag.exists_estimate A (positive n)
  obtain ⟨_,l,q,c,d,g,_⟩ := ClosureTag.exists_estimate B (positive n)
  obtain ⟨s,e,t⟩ := A.core.left p a
  have sq : le s q := order (fun v => h ⟨q,d,CutAudit.down A.core (weak v) t⟩)
  exact ⟨p,q,a,d,TubePatch.smaller e sq,
    ⟨n,Nat.le_refl _,p,u,a,b,w,refl _,weak (CutAudit.separated A.core a b)⟩,
    ⟨n,Nat.le_refl _,l,q,c,d,g,weak (CutAudit.separated B.core c d),refl _⟩⟩

-- Each leaf selects rational outer bounds on the width and on its
-- particular low/high ordinate pair. No supremum over tags is needed.
inductive Invoice (F : Data) (k : Int) :
    Point → Point → Family → Family → Value → Prop where
  | leaf {X Y T A V B x y a b} :
      less X Y → Fine k X Y → Tagged X T Y → F T A → Tagged X V Y → F V B →
      (¬less B A) → X.L x → Y.U y → A.L a → B.U b →
      Invoice F k X Y (score X Y A) (score X Y B) (area x y (width a b))
  | join {X M Y L R U V d e} :
      Invoice F k X M L R d → Invoice F k M Y U V e →
      Invoice F k X Y (pair L U) (pair R V) (add d e)

theorem Wedge.invoice (f : Wedge F k X Y L R) (n : Nat) :
    ∃ d, Invoice F k X Y L R d ∧
      ∃ u v, Late L n u ∧ Late R n v ∧ Same d (width u v) := by
  induction f with
  | @leaf X Y T A V B o g t i w j h =>
    obtain ⟨x,y,l,r,_,p,q⟩ := outside (CutHost.asymm o) n
    obtain ⟨a,b,u,v,_,z,s⟩ := outside h n
    exact ⟨_,.leaf o g t i w j h l r u v,area x y a,area x y b,
      ⟨n,Nat.le_refl _,x,y,a,p,q,z,rfl⟩,⟨n,Nat.le_refl _,x,y,b,p,q,s,rfl⟩,
      rectangle x y a b⟩
  | join _ _ l r =>
    obtain ⟨d,f,a,b,p,q,h⟩ := l
    obtain ⟨e,g,x,y,u,v,t⟩ := r
    exact ⟨_,.join f g,_,_,assemble p u,assemble q v,by rw [joined]; exact carryAdd h t⟩

theorem interior_pair (h : ¬less B A) (l : A.L a) (r : B.U b) (n : Nat) :
    ∃ x y, Late (guess A) n x ∧ Late (guess B) n y ∧ le a x ∧ lt x y ∧ le y b := by
  obtain ⟨i,f⟩ := RealGrid.left l
  obtain ⟨j,g⟩ := RealGrid.right r
  obtain ⟨x,y,_,_,p,u,v⟩ := outside h (n+(i+j))
  exact ⟨x,y,lower_cutoff (Nat.le_add_right _ _) u,lower_cutoff (Nat.le_add_right _ _) v,
    weak (f _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) u)),
    p,weak (g _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) v))⟩

theorem Invoice.cover (f : Invoice F k X Y L R d) (n : Nat) :
    ∃ u v, Late L n u ∧ Late R n v ∧ le (width u v) d := by
  induction f with
  | @leaf X Y T A V B x y a b o _ _ _ _ _ h p q l r =>
    obtain ⟨s,t,w,z,u,g,v⟩ := interior_pair (CutHost.asymm o) p q n
    obtain ⟨i,j,c,e,d,f,k⟩ := interior_pair h l r n
    exact ⟨area s t i,area s t j,
      ⟨n,Nat.le_refl _,s,t,i,w,z,c,rfl⟩,⟨n,Nat.le_refl _,s,t,j,w,z,e,rfl⟩,
      transV (asle (rectangle _ _ _ _).symm) (box g f u v d k)⟩
  | join _ _ l r =>
    obtain ⟨a,b,p,q,h⟩ := l
    obtain ⟨x,y,u,v,t⟩ := r
    exact ⟨_,_,assemble p u,assemble q v,by rw [joined]; exact both h t⟩

def Receipts (F : Data) (X Y : Point) (hk : 0<k) (n : Nat) :=
  ∀ L R, Wedge F (stage n) X Y L R → ∃ d, Invoice F (stage n) X Y L R d ∧ lt d (unit hk)

theorem Spread.receipts (d : Spread F X Y k n) (hk : 0<k) : Receipts F X Y hk n := by
  intro L R w
  obtain ⟨_,h⟩ := w.link
  have e := w.positive
  obtain ⟨i,f⟩ := center e.lo.2 (positive n)
  obtain ⟨j,g⟩ := center e.hi.2 (positive n)
  obtain ⟨b,u,p,q,x,y,t⟩ := w.invoice (i+j)
  have v := (affordable hk).mpr (d _ _ _ p q h (f _ (lower_cutoff (Nat.le_add_right _ _) x))
    (g _ (lower_cutoff (Nat.le_add_left _ _) y)))
  exact ⟨b,u,TubePatch.larger (asle t) v⟩

theorem Receipts.osc {hk : 0<k} (h : Receipts F X Y hk n) : Osc F X Y k n := by
  intro L R w m
  obtain ⟨d,i,s⟩ := h L R w
  obtain ⟨u,v,a,b,f⟩ := i.cover m
  exact ⟨u,v,a,b,(affordable hk).mp (TubePatch.larger f s)⟩

theorem invoice_criterion :
    Ready (ordinary F X Y) ↔
    Supply (ordinary F X Y) ∧ ∀ k : Int, ∀ hk : 0<k, ∃ n, Receipts F X Y hk n := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro k hk
    obtain ⟨n,d⟩ := (criterion.mp h).2 _ hk
    exact ⟨n,d.receipts hk⟩
  rintro ⟨s,f⟩
  refine oscillation_ready.mpr ⟨s,?_⟩
  intro k hk
  obtain ⟨n,d⟩ := f _ hk
  exact ⟨n,d.osc⟩

#print axioms numerator
#print axioms rectangle
#print axioms joined
#print axioms rank
#print axioms box
#print axioms affordable
#print axioms outside
#print axioms Wedge.invoice
#print axioms interior_pair
#print axioms Invoice.cover
#print axioms Spread.receipts
#print axioms Receipts.osc
#print axioms invoice_criterion
end Twin
end Spike.Stack
