import EndpointPuncture
import FinitePuncturedPlan
import CutSub
set_option autoImplicit false
namespace VanishingTagEdits
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open RationalDensity (Graph)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Cauchy Late lower_cutoff Sep)
open AdjacentSplice (Same delta same_trans)
open EndpointMotion (add)
open OrdinaryTag (ordinary Sum)
open GaugeLedger (unit)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
variable {a b x y z l u v : Value} {k j : Int}
variable {G H : Graph}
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


private theorem ordered (r : Sum H k x y v) : le x y := weak (OrdinaryTag.positive_span r)

def Retag (j : Int) (G H : Graph) (a b : Value) :=
  ∀ x w, le a x → le x b → H x w → ∃ v, G x v ∧ Near j w v

theorem alter (hj : 0<j) (retag : Retag j G H a b) {v : Value}
    (r : Sum H k x y v) (ax : le a x) (yb : le y b) :
    ∃ w, Sum G k x y w ∧ le v (add w (area x y (unit hj))) ∧ le w (add v (area x y (unit hj))) := by
  induction r with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,hw,n⟩ := retag t v (trans ax xt) (trans ty yb) tag
    have h1 := scaleLe (weak xy) (error hj n.2)
    have h2 := scaleLe (weak xy) (error hj n.1)
    exact ⟨_,.leaf xy fine xt ty hw,GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) h1,
      GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) h2⟩
  | join p q L R =>
    obtain ⟨l,hl,s,t⟩ := L ax (trans (ordered q) yb)
    obtain ⟨r,hr,m,n⟩ := R (trans ax (ordered p)) yb
    have h1 := both s m
    have h2 := both t n
    rw [exchange] at h1 h2
    exact ⟨_,.join hl hr,GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) h1,
      GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) h2⟩

theorem transport (t : Int) (ht : 0<t) (a b : Value) :
    ∃ j : Int, 0<j ∧ ∀ G H, Retag j G H a b →
      ∀ n v, Late (ordinary H a b) n v →
        ∃ w, Late (ordinary G a b) n w ∧ Near t v w := by
  obtain ⟨M,hm,bnd⟩ := CubicTiltFTC.major a b
  let j := t*(M+M)+1
  have hj : 0<j := tri (mulPos ht (tri hm (FiniteModulusSum.int_sum M M hm hm).1))
    (weak (show t*(M+M)<j from refl _))
  refine ⟨j,hj,?_⟩
  rintro G H r n v ⟨i,ni,d⟩
  have ab := ordered d
  obtain ⟨w,h,p,q⟩ := alter hj r d (refl _) (refl _)
  have big := PacketMeshExact.width_budget ht (bnd a ⟨refl _,ab⟩) (bnd b ⟨ab,refl _⟩)
  exact ⟨w,⟨i,ni,h⟩,⟨GaugeLedger.small ht hj big q,GaugeLedger.small ht hj big p⟩⟩

#print axioms alter
#print axioms transport

theorem same_cut_agree (g : Integrates G a b) (h : Integrates H a b) (e : SameTests G H a b) :
    Agree (ordinary G a b) (ordinary H a b) := by
  let X := CutHost.value g.2
  have p : CutHost.Represents (ordinary G a b) X := fun _=>⟨Iff.rfl,Iff.rfl⟩
  have q : CutHost.Represents (ordinary H a b) X := fun v=>⟨(e v).1.symm,(e v).2.symm⟩
  have u := CutHost.agree g.1 p
  have v := CutHost.agree h.1 q
  exact NamedGraph.trans (CutHost.name_exact X).1 u ⟨v.2,v.1⟩

private theorem map_sum (m : ∀ x v, G x v → H x v) {v : Value}
    (s : Sum G k a b v) : Sum H k a b v := by
  induction s with
  | leaf xy f l r g => exact .leaf xy f l r (m _ _ g)
  | join _ _ l r => exact .join l r

/-- Changes may occur at infinitely many, even dense, tag sites. For each
    amplitude tolerance a cut-preserving head can cover the large changes;
    every remaining reading is retagged in place, not moved spatially. -/
theorem limit (g : Integrates G a b) (inc : ∀ x v, G x v → H x v)
    (head : ∀ j : Int, 0<j → ∃ K : Graph, Integrates K a b ∧ SameTests G K a b ∧ Retag j K H a b) :
    Integrates H a b ∧ SameTests G H a b := by
  have close (t : Int) (ht : 0<t) : MetricChart.Close t (ordinary H a b) (ordinary G a b) := by
    have h2 := mulPos (show (0:Int)<2 from positive 1) ht
    obtain ⟨j,hj,f⟩ := transport (2*t) h2 a b
    obtain ⟨K,k,e,r⟩ := head j hj
    obtain ⟨n,p⟩ := NamedContinuity.close_of_agree (same_cut_agree k g (fun v=>⟨(e v).1.symm,(e v).2.symm⟩)) h2
    refine ⟨n,fun v w hv hw=>?_⟩
    obtain ⟨z,hz,l⟩ := f K H r n v hv
    exact TubeAtlas.near_join l (p z w hz hw)
  have s : Supply (ordinary H a b) := by
    intro i
    obtain ⟨v,n,p,q⟩ := g.1 i
    exact ⟨v,n,p,map_sum inc q⟩
  have c : Cauchy (ordinary H a b) := by
    intro j hj
    have j2 := mulPos (show (0:Int)<2 from positive 1) hj
    obtain ⟨n,f⟩ := close _ j2
    obtain ⟨z,p⟩ := g.1 n
    refine ⟨n,fun x y hx hy => ?_⟩
    have yn := f y z hy p
    have xn := f x z hx p
    exact (TubeAtlas.near_join yn (show Near (2*j) z x from ⟨xn.2,xn.1⟩)).1
  have e : Agree (ordinary G a b) (ordinary H a b) := by
    constructor <;> intro j hj <;> obtain ⟨n,f⟩ := close j hj <;> refine ⟨n,?_⟩
    · exact fun y x hy hx => (f x y hx hy).1
    exact fun x y hx hy => (f x y hx hy).2
  exact ⟨⟨s,CleanCut.cut s c⟩,FixedSorted.both g.1 s e⟩

#print axioms same_cut_agree
#print axioms limit

def Saturated (G : Graph) := ∀ x y v, Same x y → G x v → G y v

def augment (G : Graph) (x : Nat → Value) (u : Nat → Value) (n : Nat) : Graph :=
  fun t v => G t v ∨ ∃ i, i<n ∧ Same t (x i) ∧ Same v (u i)

def all (G : Graph) (x : Nat → Value) (u : Nat → Value) : Graph :=
  fun t v => G t v ∨ ∃ i, Same t (x i) ∧ Same v (u i)

private theorem bound_fiber (g : Integrates G a b) (h : InWindow x a b) :
    SeamSpike.Bounded (fun v => G x v) := by
  obtain ⟨ab,_⟩ := OrdinaryTag.supply.mp g.1
  obtain ⟨s,c⟩ := (OrdinarySqueeze.criterion ab).mp g
  obtain ⟨l,u,f⟩ := FixedBox.global ab s (MixedCriterion.law c)
  exact ⟨l,u,fun v e=>f x v h.1 h.2 e⟩

private theorem pos_edit (g : Integrates G a b) (h : InWindow x a b) {B : Value → Prop}
    (bnd : SeamSpike.Bounded B) :
    Integrates (OrdinaryPointEdit.edit x G B) a b ∧ SameTests G (OrdinaryPointEdit.edit x G B) a b := by
  obtain ⟨ab,_⟩ := OrdinaryTag.supply.mp g.1
  by_cases l : a.v*x.d<x.v*a.d
  · by_cases r : x.v*b.d<b.v*x.d
    · have t := OrdinaryPointEdit.interior (G:=G) (B:=B) l r g
      exact ⟨t.1.mpr bnd,t.2 bnd⟩
    have e : Same x b := anti h.2 (order r)
    have E := EndpointPuncture.right_replacement (B:=B) ab g bnd
    have s (v t : Value) : OrdinaryPointEdit.edit b G B v t ↔ OrdinaryPointEdit.edit x G B v t := by
      have r : Same v b ↔ Same v x := ⟨fun f=>same_trans f e.symm,fun f=>same_trans f e⟩
      exact or_congr (and_congr (not_congr r) Iff.rfl) (and_congr r Iff.rfl)
    exact ⟨(OrdinaryPointEdit.congr s).mp E.1,fun t=>⟨(E.2 t).1.trans (OrdinaryPointEdit.pointwise s t).1,
      (E.2 t).2.trans (OrdinaryPointEdit.pointwise s t).2⟩⟩
  have e : Same a x := anti h.1 (order l)
  have E := EndpointPuncture.left_replacement (B:=B) ab g bnd
  have s (v t : Value) : OrdinaryPointEdit.edit a G B v t ↔ OrdinaryPointEdit.edit x G B v t := by
    have r : Same v a ↔ Same v x := ⟨fun f=>same_trans f e,fun f=>same_trans f e.symm⟩
    exact or_congr (and_congr (not_congr r) Iff.rfl) (and_congr r Iff.rfl)
  exact ⟨(OrdinaryPointEdit.congr s).mp E.1,fun t=>⟨(E.2 t).1.trans (OrdinaryPointEdit.pointwise s t).1,
    (E.2 t).2.trans (OrdinaryPointEdit.pointwise s t).2⟩⟩

theorem augment_one (g : Integrates G a b) (h : InWindow x a b) (s : Saturated G) (u : Value) :
    Integrates (fun t w=>G t w ∨ Same t x ∧ Same w u) a b ∧
      SameTests G (fun t w=>G t w ∨ Same t x ∧ Same w u) a b := by
  let B := fun v => G x v ∨ Same v u
  have bnd : SeamSpike.Bounded B := SeamSpike.union (bound_fiber g h)
    ⟨u,u,fun v eq=>⟨GaugeReplay.carryLe rfl eq.symm (refl _),GaugeReplay.carryLe eq.symm rfl (refl _)⟩⟩
  obtain ⟨ig,ie⟩ := pos_edit g h bnd
  have e (t w : Value) : OrdinaryPointEdit.edit x G B t w ↔ G t w ∨ Same t x ∧ Same w u := by
    constructor
    · rintro (⟨_,p⟩|⟨q,p|p⟩)
      · exact .inl p
      · exact .inl (s x t w q.symm p)
      exact .inr ⟨q,p⟩
    rintro (p|⟨q,p⟩)
    · by_cases e : t.v*x.d=x.v*t.d
      · exact .inr ⟨e,.inl (s t x w e p)⟩
      exact .inl ⟨e,p⟩
    exact .inr ⟨q,.inr p⟩
  refine ⟨(OrdinaryPointEdit.congr e).mp ig,fun z=>?_⟩
  have p := OrdinaryPointEdit.pointwise (a:=a) (b:=b) e z
  exact ⟨(ie z).1.trans p.1,(ie z).2.trans p.2⟩

theorem finite_head (g : Integrates G a b) (s : Saturated G) (x u : Nat → Value)
    (hx : ∀ i, InWindow (x i) a b) (n : Nat) :
    Integrates (augment G x u n) a b ∧ SameTests G (augment G x u n) a b := by
  induction n with
  | zero =>
    have e (t v : Value) : G t v ↔ augment G x u 0 t v :=
      ⟨Or.inl,fun e => e.elim id (fun ⟨i,r,_,_⟩=>False.elim (Nat.not_lt_zero i r))⟩
    exact ⟨(OrdinaryPointEdit.congr e).mp g,OrdinaryPointEdit.pointwise e⟩
  | succ n ih =>
    have sat : Saturated (augment G x u n) := by
      intro t z v h
      rintro (g|⟨i,k,f,p⟩)
      · exact .inl (s t z v h g)
      exact .inr ⟨i,k,same_trans h.symm f,p⟩
    obtain ⟨j,f⟩ := augment_one ih.1 (hx n) sat (u n)
    have e (t v : Value) : (augment G x u n t v ∨ Same t (x n) ∧ Same v (u n)) ↔
        augment G x u (n+1) t v := by
      constructor
      · rintro ((g|⟨i,k,p,q⟩)|⟨p,q⟩)
        · exact .inl g
        · exact .inr ⟨i,Nat.lt_trans k (Nat.lt_succ_self _),p,q⟩
        exact .inr ⟨n,Nat.lt_succ_self _,p,q⟩
      rintro (g|⟨i,k,p,q⟩)
      · exact .inl (.inl g)
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with
      | inl z => subst i; exact .inr ⟨p,q⟩
      | inr z => exact .inl (.inr ⟨i,z,p,q⟩)
    refine ⟨(OrdinaryPointEdit.congr e).mp j,fun v=>?_⟩
    have w := OrdinaryPointEdit.pointwise (a:=a) (b:=b) e v
    exact ⟨(ih.2 v).1.trans ((f v).1.trans w.1),(ih.2 v).2.trans ((f v).2.trans w.2)⟩

/-- The sequence may revisit sites or be dense. The newly admitted values,
    not the distances between their sites, are required to decay toward G. -/
theorem countable (g : Integrates G a b) (s : Saturated G) (x u : Nat → Value)
    (hx : ∀ i, InWindow (x i) a b)
    (decay : ∀ j : Int, 0<j → ∃ n, ∀ i, n≤i → ∃ v, G (x i) v ∧ Near j (u i) v) :
    Integrates (all G x u) a b ∧ SameTests G (all G x u) a b := by
  apply limit g (fun _ _ h=>.inl h)
  intro j hj
  obtain ⟨n,f⟩ := decay j hj
  obtain ⟨p,q⟩ := finite_head g s x u hx n
  refine ⟨_,p,q,?_⟩
  rintro t w _ _ (e|⟨i,eq,wv⟩)
  · exact ⟨w,.inl e,CanonicalSecant.same_near hj rfl⟩
  by_cases z : i<n
  · exact ⟨w,.inr ⟨i,z,eq,wv⟩,CanonicalSecant.same_near hj rfl⟩
  obtain ⟨v,e,h⟩ := f i (Nat.le_of_not_gt z)
  exact ⟨v,.inl (s (x i) t v eq.symm e),
    ⟨fun o=>h.1 (GaugeReplay.carrySep wv rfl o),fun o=>h.2 (GaugeReplay.carrySep rfl wv o)⟩⟩

#print axioms augment_one
#print axioms finite_head
#print axioms countable
end VanishingTagEdits
