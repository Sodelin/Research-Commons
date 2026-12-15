import ZeroTagAllowance
import RationalDeterminesRepresented1100
set_option autoImplicit false
namespace IndependentTagBounds
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same delta)
open EndpointMotion (add)
open RelationalTail (Family Late Supply Cauchy Below Sep lower_cutoff)
open OrdinaryTag (ordinary Sum)
open OrdinaryFreeSeam (Integrates)
open PiecewiseMesh (pair assemble)
open NamedGraph (constant)
open CutHost (Point)
open RealWindow (Span readings)
variable {a b x y z l u v M : Value} {k : Int} {G H : Graph}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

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



private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]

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


variable {K : Graph}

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
  

open MovingWindow (Near atom)
open NamedGraph (Agree)

private theorem zero_add_same (x : Value) : Same (add (atom 0) x) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,comm 0,Int.add_zero,Int.one_mul]


def Floor (H G K : Graph) (a b : Value) :=
  ∀ t w, le a t → le t b → H t w → ∃ v m, G t v ∧ K t m ∧ le v (add w m)

theorem retag_floor (g : Floor H G K a b) (r : Sum H k x y v) (ax : le a x) (yb : le y b) :
    ∃ w m, Sum G k x y w ∧ Sum K k x y m ∧ le w (add v m) := by
  induction r with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,m,hw,hm,h1⟩ := g t v (trans ax xt) (trans ty yb) tag
    exact ⟨_,_,.leaf xy fine xt ty hw,.leaf xy fine xt ty hm,
      GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe (weak xy) h1)⟩
  | join p q L R =>
    obtain ⟨l,m,hl,hm,s⟩ := L ax (trans (weak (OrdinaryTag.positive_span q)) yb)
    obtain ⟨r,n,hr,hn,t⟩ := R (trans ax (weak (OrdinaryTag.positive_span p))) yb
    have h := both s t
    rw [exchange] at h
    exact ⟨_,_,.join hl hr,.join hm hn,h⟩

def QuietAt (K : Graph) (a b : Value) (j : Int) :=
  ∃ n, ∀ w, Late (ordinary K a b) n w → ¬Sep j (atom 0) w

def Upper (H G : Graph) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ K, VariableTagAllowance.Covered H G K a b ∧ QuietAt K a b j

def Lower (H G : Graph) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ K, Floor H G K a b ∧ QuietAt K a b j

private theorem oneNear {u w m : Value} {j : Int} (hj : 0<j)
    (a : le u (add w m)) (z : ¬Sep j (atom 0) m) : ¬Sep j w u := by
  intro h
  have v := CutMesh.right hj a h
  rw [sym w m] at v
  have d := GaugeReplay.carrySep ((zero_add_same w).symm)
    (show Same (add m w) (add m w) from rfl) v
  exact z ((shiftSep _ _ _ _).mp d)

theorem upper (g : Integrates G a b) (p : Upper H G a b) :
    Below (ordinary H a b) (ordinary G a b) := by
  have c := MixedCriterion.law g.2
  intro j hj
  have hd := mulPos (positive 1) hj
  obtain ⟨K,p,n,q⟩ := p _ hd
  obtain ⟨m,e⟩ := c _ hd
  refine ⟨n+m,?_⟩
  rintro v z ⟨i,ni,r⟩ hz bad
  obtain ⟨w,u,hw,hu,h⟩ := VariableTagAllowance.retag p r (refl _) (refl _)
  have n' := Nat.le_trans (Nat.le_add_right n m) ni
  have m' := Nat.le_trans (Nat.le_add_left m n) ni
  have zs := lower_cutoff (Nat.le_add_left m n) hz
  have hs := oneNear hd h (q u ⟨i,n',hu⟩)
  exact (RelationalTail.split bad w).elim (e w z ⟨i,m',hw⟩ zs) hs

theorem lower (g : Integrates G a b) (p : Lower H G a b) :
    Below (ordinary G a b) (ordinary H a b) := by
  have c := MixedCriterion.law g.2
  intro j hj
  have hd := mulPos (positive 1) hj
  obtain ⟨K,p,n,q⟩ := p _ hd
  obtain ⟨m,e⟩ := c _ hd
  refine ⟨n+m,?_⟩
  rintro z v hz ⟨i,ni,r⟩ bad
  obtain ⟨w,u,hw,hu,h⟩ := retag_floor p r (refl _) (refl _)
  have n' := Nat.le_trans (Nat.le_add_right n m) ni
  have m' := Nat.le_trans (Nat.le_add_left m n) ni
  have zs := lower_cutoff (Nat.le_add_left m n) hz
  have hs := oneNear hd h (q u ⟨i,n',hu⟩)
  exact (RelationalTail.split bad w).elim hs (e z w zs ⟨i,m',hw⟩)

def Local (H G : Graph) (a b : Value) :=
  ∀ x y, le a x → lt x y → le y b → Upper H G x y ∧ Lower H G x y

theorem recover (g : Integrates G a b) (h : Supply (ordinary H a b)) (p : Local H G a b) :
    Integrates H a b ∧ ∀ X Y, Span a b X Y → Agree (readings H a b X Y) (readings G a b X Y) := by
  have e : RationalDeterminesRepresented1100.IntervalAgreement G H a b := by
    intro x y ax xy yb
    have gg := (IntrinsicNamedAddition.restrict g ax xy yb).1
    have r := p x y ax xy yb
    exact ⟨lower gg r.2,upper gg r.1⟩
  obtain ⟨s,r⟩ := RationalDeterminesRepresented1100.supplied_graph g h e
  exact ⟨s,fun X Y edge=>⟨(r X Y edge).2,(r X Y edge).1⟩⟩

theorem from_joint (g : Integrates G a b) (h : Supply (ordinary H a b))
    (p : ∀ x y, le a x → lt x y → le y b → ZeroTagAllowance.Arbitrary H G x y) :
    Integrates H a b ∧ ∀ X Y, Span a b X Y → Agree (readings H a b X Y) (readings G a b X Y) := by
  apply recover g h
  intro x y ax xy yb
  have split (j : Int) (hj : 0<j) := p x y ax xy yb j hj
  constructor
  · intro j hj
    obtain ⟨K,t,q⟩ := split j hj
    refine ⟨K,?_,q⟩
    intro u w xu uy hu
    obtain ⟨v,m,g,k,l,_⟩ := t u w xu uy hu
    exact ⟨v,m,g,k,l⟩
  · intro j hj
    obtain ⟨K,t,q⟩ := split j hj
    refine ⟨K,?_,q⟩
    intro u w xu uy hu
    obtain ⟨v,m,g,k,_,l⟩ := t u w xu uy hu
    exact ⟨v,m,g,k,l⟩

#print axioms retag_floor
#print axioms upper
#print axioms lower
#print axioms recover
#print axioms from_joint
end IndependentTagBounds

