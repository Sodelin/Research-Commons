import OrdinaryFootprint
import SpikeStrips
import VanishingTagEdits
set_option autoImplicit false
namespace OrdinaryStripCover
open Spike.Stack.Twin.Secant.Strip (Band clip debit total)
open Spike.Stack (symV exchange)
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open AdjacentSplice (Same same_trans)
open WindowSlope (le area)
open EndpointMotion (add)
open CutAudit (lt)
open MovingWindow (atom)
open OrdinaryFootprint (Foot Vanishes)
variable {a b x y z l u r s : Value} {k j : Int} {E F : Value → Prop}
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
  rw [symV x r,symV y r]
  exact monotone r h




private theorem weak0 (x y : Value) : Same (area x y (atom 0)) (atom 0) := by
  dsimp only [Same,area,atom]
  rw [timesComm _ 0,zeroTimes,zeroTimes,zeroTimes]

def UnitBand (b : Band) := Same b.h (atom 1)

def Guards (E : Value → Prop) (k : Int) (bands : List Band) :=
  ∀ t, E t → ∃ band ∈ bands, UnitBand band ∧ Sep k band.l t ∧ Sep k t band.r

theorem localized (hk : 0<k) {bs : List Band} (g : Guards E k bs) (f : Foot E k x y z) :
    le z (debit bs x y) := by
  induction f with
  | skip xy _ _ _ =>
    exact GaugeReplay.carryLe (weak0 _ _).symm rfl
      (Spike.Stack.Twin.Secant.Strip.surplus bs (weak xy))
  | @mark x y t xy fine xt ty h =>
    obtain ⟨band,mem,e,l,r⟩ := g t h
    have lx : le band.l x := order (fun w=>fine (CutMesh.right hk ty (CutMesh.left hk (weak w) l)))
    have yr : le y band.r := order (fun w=>fine (CutMesh.left hk xt (CutMesh.right hk (weak w) r)))
    exact GaugeReplay.carryLe (GaugeReplay.carryArea rfl rfl e) rfl
      (Spike.Stack.Twin.Secant.Strip.paid mem lx yr (weak xy))
  | join _ _ l r =>
    exact GaugeReplay.carryLe rfl (Spike.Stack.Twin.Secant.Strip.telescopes _ _ _ _) (both l r)

theorem bound (hk : 0<k) {bs : List Band} (g : Guards E k bs) (f : Foot E k x y z) :
    le z (total bs) :=
  trans (localized hk g f) (Spike.Stack.Twin.Secant.Strip.budget _ _ _)

private theorem castLe {i n : Nat} (p : i≤n) : Int.ofNat i≤Int.ofNat n := by
  induction p with
  | refl => exact refl _
  | @step n _ ih =>
    have t := orderJoin ih (weak (show (0:Int)<1 from positive 0))
    rw [Int.add_zero] at t
    exact t

theorem cover (h : ∀ j : Int, 0<j → ∃ k : Int, 0<k ∧ ∃ bs : List Band,
    Guards E k bs ∧ ¬Sep j (atom 0) (total bs)) :
    Vanishes E a b := by
  intro j hj
  obtain ⟨k,hk,bs,g,r⟩ := h j hj
  obtain ⟨m,e⟩ := oneRep hk
  change k=MixedMesh.stage m at e
  refine ⟨m,?_⟩
  intro i hi w f bad
  have p : k≤MixedMesh.stage i := e.symm ▸ orderJoin (castLe hi) (refl _)
  have g' : Guards E (MixedMesh.stage i) bs := by
    intro t h
    obtain ⟨b,e,h,l,r⟩ := g t h
    exact ⟨b,e,h,tri l (rightScale ((gap _ _).mp (RelationalTail.pos hk l)) p),
      tri r (rightScale ((gap _ _).mp (RelationalTail.pos hk r)) p)⟩
  exact r (CutMesh.right hj (bound (positive i) g' f) bad)

theorem band_guards {bnd : Band} {p q : Value} (hk : 0<k)
    (l : Sep k bnd.l p) (r : Sep k q bnd.r) (e : UnitBand bnd)
    (inside : ∀ t, E t → le p t ∧ le t q) : Guards E k [bnd] :=
  fun t h => let w := inside t h; ⟨bnd,.head _,e,CutMesh.right hk w.1 l,CutMesh.left hk w.2 r⟩

#print axioms localized
#print axioms bound
#print axioms cover
#print axioms band_guards

private theorem zero_mass (x y : Value) : Same (area x y (atom 0)) (atom 0) := weak0 x y

theorem sum_support {Q : Value → Prop} (h : ∀ t, E t → F t ∨ Q t)
    (p : Foot E k x y z) :
    ∃ v w, Foot F k x y v ∧ Foot Q k x y w ∧ Same z (add v w) := by
  have same_add_zero (v : Value) : Same v (add v (atom 0)) := by
    dsimp only [Same,add,AdjacentSplice.plus,atom]
    rw [zeroTimes,Int.add_zero,slide,timesComm v.d 1]
  induction p with
  | @skip x y t a b c d =>
    refine ⟨_,_,.skip a b c d,.skip a b c d,?_⟩
    exact same_trans (same_add_zero _) (GaugeReplay.carryAdd rfl (zero_mass x y).symm)
  | @mark x y t a b c d e =>
    cases h t e with
    | inl f =>
      exact ⟨_,_,.mark a b c d f,.skip a b c d,
        same_trans (same_add_zero _) (GaugeReplay.carryAdd rfl (zero_mass x y).symm)⟩
    | inr f =>
      refine ⟨_,_,.skip a b c d,.mark a b c d f,?_⟩
      rw [symV (area x y (atom 0))]
      exact same_trans (same_add_zero _) (GaugeReplay.carryAdd rfl (zero_mass x y).symm)
  | join _ _ L R =>
    obtain ⟨v,w,p,q,e⟩ := L
    obtain ⟨v',w',p',q',f⟩ := R
    refine ⟨_,_,.join p p',.join q q',?_⟩
    rw [exchange]
    exact GaugeReplay.carryAdd e f

private theorem disjoint0 : Same (add (atom 0) (atom 0)) (atom 0) := rfl

theorem union {Q : Value → Prop} (f : Vanishes F a b) (g : Vanishes Q a b)
    (h : ∀ t, E t → F t ∨ Q t) : Vanishes E a b := by
  intro j hj
  have h2 := mulPos (show (0:Int)<2 from positive 1) hj
  obtain ⟨m,p⟩ := f _ h2
  obtain ⟨n,q⟩ := g _ h2
  refine ⟨m+n,?_⟩
  intro i hi z r bad
  obtain ⟨v,w,l,r',eq⟩ := sum_support h r
  have j1 := p i (Nat.le_trans (Nat.le_add_right _ _) hi) v l
  have j2 := q i (Nat.le_trans (Nat.le_add_left _ _) hi) w r'
  exact CircleCompletion.joinNear j1 j2 (GaugeReplay.carrySep disjoint0.symm eq bad)

theorem singleton_band (t : Value) (hj : 0<j) :
    ∃ (k : Int), 0<k ∧ ∃ bnd : Band, UnitBand bnd ∧
      Sep k bnd.l t ∧ Sep k t bnd.r ∧ ¬Sep j (atom 0) (total [bnd]) := by
  let one : Int := 1
  have hp : 0<one := positive 0
  let l := GaugeBalls.low t one hp
  let u := GaugeBalls.high t one hp
  have no : ¬Sep one t t := fun e=>noLt (refl _) (RelationalTail.pos hp e)
  obtain ⟨lt',tu⟩ := (GaugeBalls.interval (t:=t) hp).mpr ⟨no,no⟩
  let A := l.d*t.d
  let B := t.d*u.d
  let k := (A+B)+(2*j+1)
  have ha : 0<A := mulPos l.pos t.pos
  have hb : 0<B := mulPos t.pos u.pos
  have h₂ : 0<2*j := mulPos (show (0:Int)<2 from positive 1) hj
  have h₁ : 0<2*j+1 := tri h₂ (FiniteModulusSum.int_sum _ _ h₂ hp).1
  have p := FiniteModulusSum.int_sum A B ha hb
  have q := FiniteModulusSum.int_sum (A+B) (2*j+1) (tri ha p.1) h₁
  have hk : 0<k := tri ha (tri p.1 q.1)
  have hjk : 2*j<k := tri (show 2*j<2*j+1 from refl _) q.2
  obtain ⟨⟨_,at',tb,_⟩,s,f,width⟩ := StepMesh.strip lt' tu hk (tri p.1 q.1) (tri p.2 q.1) hjk
  let bnd : Band := ⟨GaugeBalls.low t k hk,GaugeBalls.high t k hk,atom 1,
    trans (weak at') (weak tb),positive 0⟩
  refine ⟨k,hk,bnd,rfl,s,f,?_⟩
  intro bad
  have eq : Same (total [bnd]) (area bnd.l bnd.r (atom 1)) := by
    dsimp only [total,bnd]
    rw [symV _ (atom 0)]
    dsimp only [Same,add,AdjacentSplice.plus,atom]
    rw [zeroTimes,Int.one_mul,comm 0,Int.add_zero,timesComm _ 1,Int.one_mul]
  have w := GaugeReplay.carrySep rfl eq bad
  unfold RelationalTail.Sep at w width
  dsimp only [atom,area] at w
  have unit_r (x : Int) : x*1=x := by rw [timesComm,Int.one_mul]
  rw [unit_r,unit_r,unit_r,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    timesComm bnd.r.d bnd.l.d,Int.one_mul] at w
  exact width w

#print axioms sum_support
#print axioms union
#print axioms singleton_band

theorem singleton (t : Value) : Vanishes (fun v => Same v t) a b := by
  apply cover
  intro j hj
  obtain ⟨k,hk,b,e,l,r,s⟩ := singleton_band t hj
  exact ⟨k,hk,[b],fun v p=>⟨b,.head _,e,GaugeReplay.carrySep rfl p.symm l,
    GaugeReplay.carrySep p.symm rfl r⟩,s⟩

def Head (x : Nat → Value) (n : Nat) (v : Value) := ∃ i, i<n ∧ Same v (x i)
def Roster (x : Nat → Value) (v : Value) := ∃ i, Same v (x i)
def Tail (x : Nat → Value) (n : Nat) (v : Value) := ∃ i, n≤i ∧ Same v (x i)

theorem head (x : Nat → Value) (n : Nat) : Vanishes (Head x n) a b := by
  induction n with
  | zero =>
    apply cover
    intro j hj
    exact ⟨1,positive 0,[],fun t ⟨i,p,_⟩=>False.elim (Nat.not_lt_zero i p),
      fun e=>noLt (refl _) (RelationalTail.pos hj e)⟩
  | succ n ih =>
    apply union ih (singleton (x n))
    rintro t ⟨i,h,e⟩
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl q => exact .inr (q ▸ e)
    | inr q => exact .inl ⟨i,q,e⟩

/-- Arbitrary enumeration and aliases, one rational accumulation site.
    Countability is not enough: the tail must enter every neighborhood. -/
theorem convergent (x : Nat → Value) (t : Value)
    (h : ∀ k : Int, 0<k → ∃ n, ∀ i, n≤i → MovingWindow.Near k (x i) t) : Vanishes (Roster x) a b := by
  intro j hj
  have h2 := mulPos (show (0:Int)<2 from positive 1) hj
  obtain ⟨k,hk,bnd,e,l,r,s⟩ := singleton_band t h2
  have hk2 := mulPos (show (0:Int)<2 from positive 1) hk
  obtain ⟨n,p⟩ := h _ hk2
  have s' : ¬Sep (2*j) (atom 0) (total [bnd]) := s
  obtain ⟨m,em⟩ := oneRep hk2
  change 2*k=MixedMesh.stage m at em
  have tail_close : ∀ i, m≤i → ∀ w, Foot (Tail x n) (MixedMesh.stage i) a b w →
      ¬Sep (2*j) (atom 0) w := by
    intro i hi w f bad
    have k' : (2*k)≤MixedMesh.stage i := em.symm ▸ orderJoin (castLe hi) (refl _)
    have gs : Guards (Tail x n) (MixedMesh.stage i) [bnd] := by
      rintro v ⟨idx,ni,eq⟩
      have t' := p idx ni
      have ll := (RelationalTail.split l (x idx)).resolve_right t'.1
      have rr := (RelationalTail.split r (x idx)).resolve_left t'.2
      have widen {x y : Value} (h : Sep (2*k) x y) : Sep (MixedMesh.stage i) x y :=
        tri h (rightScale ((gap _ _).mp (RelationalTail.pos hk2 h)) k')
      exact ⟨bnd,.head _,e,widen (GaugeReplay.carrySep rfl eq.symm ll),widen (GaugeReplay.carrySep eq.symm rfl rr)⟩
    exact s' (CutMesh.right h2 (bound (positive i) gs f) bad)
  obtain ⟨m',f⟩ := head (a:=a) (b:=b) x n (2*j) h2
  refine ⟨m+m',?_⟩
  intro i hh w foot sep
  have split (v : Value) : Roster x v → Head x n v ∨ Tail x n v := by
    rintro ⟨k,e⟩
    by_cases p : k<n
    · exact .inl ⟨k,p,e⟩
    exact .inr ⟨k,Nat.le_of_not_gt p,e⟩
  obtain ⟨v,z,p,q,e⟩ := sum_support split foot
  exact CircleCompletion.joinNear (f i (Nat.le_trans (Nat.le_add_left _ _) hh) v p)
    (tail_close i (Nat.le_trans (Nat.le_add_right _ _) hh) z q)
    (GaugeReplay.carrySep disjoint0.symm e sep)

#print axioms singleton
#print axioms head
#print axioms convergent

def reciprocal (n : Nat) : Value := ⟨1,Int.ofNat (n+1),positive n⟩

theorem reciprocal_converges (k : Int) (hk : 0<k) :
    ∃ n, ∀ i, n≤i → MovingWindow.Near k (reciprocal i) (atom 0) := by
  obtain ⟨n,e⟩ := oneRep hk
  change k=Int.ofNat n+1 at e
  refine ⟨n+1,fun i hi=>?_⟩
  have g : k<Int.ofNat i+1 := by
    rw [e]
    have t : Int.ofNat (n+1) ≤ Int.ofNat i := castLe hi
    exact weakStrict t (show Int.ofNat i<Int.ofNat i+1 from refl _)
  constructor
  · intro h
    have r := RelationalTail.pos hk h
    change (1:Int)*1 < 0*(Int.ofNat i+1) at r
    rw [Int.one_mul,zeroTimes] at r
    exact noLt (weak (positive 0)) r
  · intro h
    change 1*(Int.ofNat i+1)≤k*(1*1-0*(Int.ofNat i+1)) at h
    rw [Int.one_mul,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm k,Int.one_mul] at h
    exact noLt h g

theorem reciprocal_cut (ab : lt a b) :
    CutShape.IsCut (OrdinaryTag.ordinary (OrdinaryFootprint.ink (Roster reciprocal)) a b) :=
  (OrdinaryFootprint.exact_criterion _ ab).mpr (convergent reciprocal (atom 0) reciprocal_converges)

#print axioms reciprocal_converges
#print axioms reciprocal_cut
end OrdinaryStripCover
