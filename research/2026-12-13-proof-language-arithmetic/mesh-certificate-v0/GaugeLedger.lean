import CompletedGauge
import CutTranslation
set_option autoImplicit false
namespace GaugeLedger
open ModulusZone (Value)
open RelationalTail (Family Late Supply Below Sep lower_cutoff mid)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open AdjacentSplice (Same delta)
open EndpointMotion (add)
open OrientedCut (neg)
open AnchoredMean (tilt tilted)
open CompletedGauge (Fine Chart Division)
open ReverseLocal (atPoint)
open NamedGraph (constant)
variable {a b x y z l u i o : Value} {j k : Int} {F G H : Family}
variable {P : Value → Family} {D : (Value → Prop) → (Value → Prop) → Family → Prop}

-- Elementary addition lemmas adapted from EndpointMotion.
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
  
private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h


private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]

-- Ordinary binary seam cancellation, with unrelated denominators.
theorem telescope (x y z t : Value) :
    Same (add (area x y t) (area y z t)) (area x z t) := by
  have eq : delta y x*z.d + delta z y*x.d = delta z x*y.d := by
    unfold delta
    rw [subTimes,subTimes,subTimes]
    simp only [slide,timesComm,switch]
    exact close _ _ _
  dsimp only [Same,area,add,AdjacentSplice.plus]
  have e' := congrArg (fun s => s*(x.d*z.d*y.d*(t.v*t.d*t.d))) eq
  dsimp only at e'
  simp only [distribute,distributeLeft,slide,timesComm,switch] at e' ⊢
  exact e'

theorem linear (x y l u : Value) :
    Same (area x y (add l u)) (add (area x y l) (area x y u)) := by
  dsimp only [Same,area,add,AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,timesComm,switch] <;> exact refl _

private theorem scaleLe (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q

def unit (p : 0<j) : Value := ⟨1,j,p⟩

private theorem error (p : 0<j) (g : ¬Sep j l u) : le u (add l (unit p)) := by
  have h := order (fun e => g (weak e))
  unfold le
  dsimp only [add,AdjacentSplice.plus,unit]
  rw [timesSub] at h
  have e := orderJoin h (refl (j*(l.v*u.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,switch] at e ⊢
  rw [comm]
  exact e

#print axioms linear
#print axioms telescope
#print axioms error

-- All sufficiently late independent endpoint readings; no chosen values
-- or common clocks. Internally, one shared seam value is sufficient.
def Between (F G : Family) (l u : Value) := ∀ t : Int, 0<t → ∃ n,
  ∀ f g, Late F n f → Late G n g → ¬Sep t g (add l f) ∧ ¬Sep t (add u f) g

theorem glue (s : Supply G) (f : Between F G l u) (g : Between G H i o) :
    Between F H (add l i) (add u o) := by
  intro k hk
  have p := mulPos (positive 1) hk
  obtain ⟨m,a'⟩ := f _ p
  obtain ⟨n,b'⟩ := g _ p
  obtain ⟨w,hw⟩ := s (m+n)
  refine ⟨m+n,?_⟩
  intro x z hx hz
  obtain ⟨al,au⟩ := a' _ _ (lower_cutoff (Nat.le_add_right _ _) hx)
    (lower_cutoff (Nat.le_add_right _ _) hw)
  obtain ⟨bl,bu⟩ := b' _ _ (lower_cutoff (Nat.le_add_left _ _) hw)
    (lower_cutoff (Nat.le_add_left _ _) hz)
  constructor
  · intro bad
    have e := (RelationalTail.split bad (add i w)).resolve_left bl
    rw [sym i w,sym l i,assoc i,sym i (add l x)] at e
    exact al ((shiftSep _ _ _ _).mp e)
  intro bad
  have e := (RelationalTail.split bad (add o w)).resolve_right bu
  rw [sym o w,sym u o,assoc o,sym o (add u x)] at e
  exact au ((shiftSep _ _ _ _).mp e)

theorem endpoint (h : Between F G l u) :
    Below (constant l) (PrimitiveIncrement.difference G F) ∧
    Below (PrimitiveIncrement.difference G F) (constant u) := by
  constructor
  · intro k hk
    obtain ⟨n,w⟩ := h k hk
    refine ⟨n,?_⟩
    rintro v z ⟨_,_,e⟩ hz bad
    change v=l at e
    subst v
    obtain ⟨g,f,a',b',rfl⟩ := PrimitiveIncrement.late.mp hz
    exact (w _ _ b' a').1 (CutHost.moveU.mp bad)
  intro k hk
  obtain ⟨n,w⟩ := h k hk
  refine ⟨n,?_⟩
  rintro z v hz ⟨_,_,e⟩ bad
  change v=u at e
  subst v
  obtain ⟨g,f,a',b',rfl⟩ := PrimitiveIncrement.late.mp hz
  exact (w _ _ b' a').2 (CutHost.moveL.mp bad)

theorem leafBound (lo : Below (tilted P l x) (tilted P l y))
    (hi : Below (OrientedCut.reverse (tilted P u x)) (OrientedCut.reverse (tilted P u y))) :
    Between (atPoint P x) (atPoint P y) (area x y l) (area x y u) := by
  intro k hk
  obtain ⟨m,f⟩ := lo k hk
  obtain ⟨n,g⟩ := hi k hk
  have read (z v w : Value) {i : Nat} (e : Late (atPoint P z) i w) :
      Late (tilted P v z) i (tilt z v w) := by
    obtain ⟨r,t',h⟩ := e
    exact ⟨r,t',w,h,rfl⟩
  refine ⟨m+n,?_⟩
  intro r t a' b'
  constructor
  · intro bad
    exact f _ _ (read x l r (lower_cutoff (Nat.le_add_right _ _) a'))
      (read y l t (lower_cutoff (Nat.le_add_right _ _) b'))
      (CenterTilt.right_iff.mpr (CutHost.moveU.mpr bad))
  intro bad
  exact g _ _ (OrientedCut.late.mpr ⟨_,read x u r (lower_cutoff (Nat.le_add_left _ _) a'),rfl⟩)
    (OrientedCut.late.mpr ⟨_,read y u t (lower_cutoff (Nat.le_add_left _ _) b'),rfl⟩)
    (OrientedCut.reflected.mpr (CenterTilt.left_iff.mpr (CutHost.moveL.mpr bad)))

-- The reading relation retains the actual chart and completed tag at
-- each leaf. Any intermediate seam may be used, not just a midpoint.
inductive Ledger (P : Value → Family)
    (D : (Value → Prop) → (Value → Prop) → Family → Prop) (a b : Value) (j k : Int) :
    Value → Value → Value → Value → Prop where
  | leaf {x y L U p q l u} : le a x → le x y → le y b → ¬Sep k x y →
      CutAudit.Core L U → (∀ t, CutAudit.lt t a → L t) → (∀ t, CutAudit.lt b t → U t) →
      Chart P D a b j L U p q l u → CutAudit.lt p x → CutAudit.lt y q → ¬U x → ¬L y →
      Ledger P D a b j k x y (area x y l) (area x y u)
  | join {x y z l u i o} : Ledger P D a b j k x y l u → Ledger P D a b j k y z i o →
      Ledger P D a b j k x z (add l i) (add u o)

theorem compile (d : Division (Fine P D a b j k) x y) :
    ∃ l u, Ledger P D a b j k x y l u := by
  induction d with
  | leaf h =>
    obtain ⟨ax,xy,yb,n,L,U,p,q,l,u,c,f,g,t,v,w,r,s⟩ := h
    exact ⟨_,_,.leaf ax xy yb n c f g t v w r s⟩
  | split _ _ left right =>
    obtain ⟨_,_,e⟩ := left
    obtain ⟨_,_,f⟩ := right
    exact ⟨_,_,.join e f⟩

theorem bound (d : Ledger P D a b j k x y l u) (s : EndpointTest.Supplied P a b)
    (hj : 0<j) : le a x ∧ le y b ∧ Between (atPoint P x) (atPoint P y) l u ∧
      le l u ∧ le u (add l (area x y (unit hj))) := by
  induction d with
  | @leaf x y L U p q l u ax xy yb _ _ _ _ t px yq nx ny =>
    obtain ⟨_,_,g,⟨Y,_,sy,_,lo,hi⟩,sec⟩ := t
    obtain ⟨m,n⟩ := sec x y ax yb px yq nx ny
    exact ⟨ax,yb,leafBound m n,scaleLe xy (weak (CleanCut.separated sy lo hi)),
      trans (scaleLe xy (error hj g)) (asle (linear _ _ _ _))⟩
  | @join x y z l u i o _ _ left right =>
    obtain ⟨ax,yb,f,c,e⟩ := left
    obtain ⟨ay,zb,g,d,t⟩ := right
    refine ⟨ax,zb,glue (s y ay yb) f g,both c d,trans (both e t) ?_⟩
    rw [exchange]
    exact monotone _ (asle (telescope _ _ _ _))

#print axioms glue
#print axioms endpoint
#print axioms leafBound
#print axioms compile
#print axioms bound

-- Explicit precision conversion. The estimate is unaffected by the
-- number or depth of leaves and permits a zero-length interval.
theorem small {t : Int} (ht : 0<t) (hj : 0<j) (e : t*delta y x<j*(y.d*x.d))
    (h : le u (add l (area x y (unit hj)))) : ¬Sep t l u := by
  intro bad
  have v := CutMesh.right ht h bad
  let z : Value := ⟨0,1,positive 0⟩
  have eq : add z l=l := by
    have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
      cases r;cases s;dsimp only at i j;cases i;cases j;rfl
    apply ex <;> dsimp only [z,add,AdjacentSplice.plus]
    · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
    exact Int.one_mul _
  rw [sym l] at v
  have r : Sep t (add z l) (add (area x y (unit hj)) l) := by rw [eq];exact v
  have f := (shiftSep _ _ _ _).mp r
  dsimp only [RelationalTail.Sep,z,area,unit] at f
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,Int.one_mul,timesComm (delta _ _) 1,Int.one_mul,
    timesComm (delta _ _) 1,Int.one_mul,timesComm _ j] at f
  exact noLt f e

theorem realize (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : CompletedGauge.Derivative P D a b) (s : EndpointTest.Supplied P a b)
    (hj : 0<j) (hk : 0<k) : ∃ l u, Ledger P D a b j k a b l u :=
  compile (CompletedGauge.partition ab bar h s hj hk)

theorem bracket (d : Ledger P D a b j k a b l u) (s : EndpointTest.Supplied P a b)
    (hj : 0<j) :
    Below (constant l) (GaugeWindow.increment P a b) ∧
    Below (GaugeWindow.increment P a b) (constant u) ∧
    le l u ∧ le u (add l (area a b (unit hj))) := by
  obtain ⟨_,_,w,t⟩ := bound d s hj
  exact ⟨(endpoint w).1,(endpoint w).2,t⟩

#print axioms small
#print axioms realize
#print axioms bracket
end GaugeLedger
