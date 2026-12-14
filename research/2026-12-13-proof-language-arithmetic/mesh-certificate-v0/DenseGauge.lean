import StrictGauge
set_option autoImplicit false
-- Adapted from CutMesh.shrink and StrictGauge.adapted to preserve supported centers.
namespace DenseGauge
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic GaugeSupremum GaugeConnectivity
open WindowSlope (le)
open AdjacentSplice (Same Sat)
open CutAudit (Core)
open CutMesh (left right narrow)
open StrictGauge (Strict)
variable {P : Value → Family} {G : Value → Value → Prop} {a b x y t : Value}
variable {n m : Nat} {D u v j k : Int} {p q : Value} {L U : Value → Prop}

-- One graph-supported point per nondegenerate rational subinterval.
def Dense (G : Value → Value → Prop) (a b : Value) :=
  ∀ x y, le a x → le y b → CutAudit.lt x y →
    ∃ t, le x t ∧ le t y ∧ ∃ z, Sat G t z

def radius (P : Value → Family) (G : Value → Value → Prop)
    (a b : Value) {j : Int} (hj : 0<j) (t : Value) (m : Nat) :=
  StrictGauge.radius P G a b hj t m ∧ ∃ z, Sat G t z

private theorem tr (h : le a x) (g : le x b) : le a b := by
  have l := scale b.pos h
  have r := scale a.pos g
  apply unscale x.pos
  simp only [slide,timesComm,switch] at l r ⊢
  exact tri l r


private theorem choose (ab : CutAudit.lt a b) (c : Core L U)
    (lo : ∀ x, CutAudit.lt x a → L x) (hi : ∀ y, CutAudit.lt b y → U y)
    (lp : L p) (uq : U q) (dense : Dense G a b) :
    ∃ t, le a t ∧ le t b ∧ le p t ∧ le t q ∧ ∃ z, Sat G t z := by
  have pb : CutAudit.lt p b := by
    by_cases d : p.v*b.d<b.v*p.d
    · exact d
    obtain ⟨w,e,r⟩ := c.left p lp
    have bw : CutAudit.lt b w := by
      have h := scale w.pos (order d)
      have f := ltScale b.pos e
      apply ltUnscale p.pos
      simp only [slide,switch,timesComm] at h f ⊢
      exact weakStrict h f
    exact False.elim (c.apart w r (hi _ bw))
  have aq : CutAudit.lt a q := by
    by_cases d : a.v*q.d<q.v*a.d
    · exact d
    obtain ⟨w,e,r⟩ := c.right q uq
    have wa : CutAudit.lt w a := by
      have h := scale w.pos (order d)
      have f := ltScale a.pos e
      apply ltUnscale q.pos
      simp only [slide,switch,timesComm] at h f ⊢
      exact tri f h
    exact False.elim (c.apart w (lo _ wa) r)
  obtain ⟨x,ax,px,xb,xq⟩ : ∃ x, le a x ∧ le p x ∧ CutAudit.lt x b ∧ CutAudit.lt x q := by
    by_cases w : p.v*a.d<a.v*p.d
    · exact ⟨a,refl _,weak w,ab,aq⟩
    exact ⟨p,order w,refl _,pb,CutAudit.separated c lp uq⟩
  obtain ⟨y,yb,yq,xy⟩ : ∃ y, le y b ∧ le y q ∧ CutAudit.lt x y := by
    by_cases w : q.v*b.d<b.v*q.d
    · exact ⟨q,weak w,refl _,xq⟩
    exact ⟨b,refl _,order w,xb⟩
  obtain ⟨t,xt,ty,s⟩ := dense x y ax yb xy
  exact ⟨t,tr ax xt,tr ty yb,tr px xt,tr ty yq,s⟩

private theorem start (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w


private theorem mono {j : Int} (p : 0<j) (e : j≤k) (s : Sep j x y) : Sep k x y :=
  tri s (rightScale ((gap _ _).mp (RelationalTail.pos p s)) e)

private theorem grow {i j : Int} (p : 0<j) : i≤i+j := by
  have g := orderJoin (refl i) (weak p)
  rw [Int.add_zero] at g
  exact g

private theorem joint {i j : Int} (p : 0<i) (q : 0<j) (n : Nat) :
    ∃ m : Nat, 0<Int.ofNat m+1 ∧ Int.ofNat n+1≤Int.ofNat m+1 ∧
      ∃ k : Int, 0<k ∧ i≤k ∧ j≤k ∧ 2*(2*k)=Int.ofNat m+1 := by
  let k := i+j+(Int.ofNat n+1)
  have u : i≤k := tri (grow q) (grow (positive n))
  have v : j≤k := by unfold k;rw [comm i j];exact tri (grow p) (grow (positive n))
  have w : Int.ofNat n+1≤k := by
    unfold k
    rw [comm (i+j)]
    exact grow (tri p (grow q))
  have hk : 0<k := tri p u
  have twice (z : Int) (h : 0<z) : z≤2*z := by
    change z≤(1+1)*z
    rw [distributeLeft,Int.one_mul];exact grow h
  have r := tri w (tri (twice k hk) (twice _ (mulPos (positive 1) hk)))
  obtain ⟨m,e⟩ := oneRep (tri (positive n) r)
  refine ⟨m,positive m,?_,k,hk,u,v,e⟩
  rw [e] at r
  exact r

-- A clipped chart may use a rational center near, not equal to, the cut.
-- Its whole rational gauge ball stays inside the original neighborhood.
theorem shrink (ab : CutAudit.lt a b) (dense : Dense G a b) (c : Core L U)
    (lo : ∀ x, CutAudit.lt x a → L x) (hi : ∀ y, CutAudit.lt b y → U y)
    (lp : L p) (uq : U q) (n : Nat) :
    ∃ l h t m, L l ∧ U h ∧ le a t ∧ le t b ∧ (∃ z, Sat G t z) ∧
      (∀ x, CutAudit.lt l x → CutAudit.lt x h → Ball n m t x) ∧
      (∀ y, (¬Sep (Int.ofNat m+1) y t) → (¬Sep (Int.ofNat m+1) t y) →
        CutAudit.lt p y ∧ CutAudit.lt y q) := by
  obtain ⟨p',pp,lp'⟩ := c.left p lp
  obtain ⟨q',qq,uq'⟩ := c.right q uq
  obtain ⟨m,hm,r,k,hk,i,j,e⟩ := joint (mulPos p.pos p'.pos) (mulPos q'.pos q.pos) n
  obtain ⟨l,h,ll,uh,w⟩ := narrow c lp uq hm

  obtain ⟨t,at',tb,lt',th,s⟩ := choose ab c lo hi ll uh dense
  refine ⟨l,h,t,m,ll,uh,at',tb,s,?_,?_⟩
  · intro x lx xh
    have s : ¬Sep (Int.ofNat m+1) x t :=
      fun g => w (left hm (weak lx) (right hm th g))
    have d : ¬Sep (Int.ofNat m+1) t x :=
      fun g => w (left hm lt' (right hm (weak xh) g))
    exact ⟨⟨fun f => s (mono (positive n) r f),s⟩,
      ⟨fun f => d (mono (positive n) r f),d⟩⟩
  intro y yt ty
  have a' := mono (mulPos p.pos p'.pos) i (start pp)
  have b' := mono (mulPos q'.pos q.pos) j (start qq)
  have i' := right hk (weak (CutAudit.separated c lp' uh)) a'
  have j' := left hk (weak (CutAudit.separated c ll uq')) b'
  have h2 := mulPos (positive 1) hk
  constructor
  · apply RelationalTail.pos h2
    apply (RelationalTail.split i' y).resolve_right
    intro g
    have s := RelationalTail.split g t
    rw [e] at s
    exact w (left hm lt' (s.resolve_left yt))
  · apply RelationalTail.pos h2
    apply (RelationalTail.split j' y).resolve_left
    intro g
    have s := RelationalTail.split g t
    rw [e] at s
    exact w (right hm th (s.resolve_right ty))


theorem charts (ab : CutAudit.lt a b) (dense : Dense G a b) (h : Strict P G a b) (hj : 0<j) (n : Nat) :
    Charts a b (radius P G a b hj) n := by
  intro L U c lo hi
  obtain ⟨p,q,l,r,u⟩ := h j hj L U c lo hi
  obtain ⟨x,y,t,m,lx,uy,at',tb,s,patch,ok⟩ := shrink ab dense c lo hi l r n
  exact ⟨x,y,t,m,lx,uy,at',tb,⟨⟨at',tb,p,q,u,ok⟩,s⟩,fun z _ _ => patch z⟩


theorem stable {hj : 0<j} (r : radius P G a b hj x m) (e : Same x y) :
    radius P G a b hj y m := by
  obtain ⟨v,h⟩ := r.2
  exact ⟨StrictGauge.stable r.1 e,v,AdjacentSplice.stable ⟨x,v,h,e,rfl⟩⟩

private theorem small (d : 0<D) (g : (Int.ofNat m+1)*(v-u)<D) :
    ¬Sep (Int.ofNat m+1) ⟨u,D,d⟩ ⟨v,D,d⟩ := by
  intro h
  change D*D≤(Int.ofNat m+1)*(v*D-u*D) at h
  rw [←subTimes,←slide,timesComm ((Int.ofNat m+1)*(v-u))] at h
  exact noLt (unscale d h) g

private theorem rev (d : 0<D) (e : u≤v) :
    ¬Sep (Int.ofNat m+1) ⟨v,D,d⟩ ⟨u,D,d⟩ :=
  fun h => noLt (rightScale d e) (RelationalTail.pos (positive m) h)


theorem adapted (ab : le a b) (h : Strict P G a b)
    (dense : Dense G a b)
    (loc : ∀ j : Int, ∀ hj : 0<j, ∀ n, Locate a b (radius P G a b hj) n) :
    GaugeWindow.Adapted P G a b := by
  intro j hj
  by_cases pos : a.v*b.d<b.v*a.d
  · refine ⟨radius P G a b hj,GaugeCompact.cover ab (charts pos dense h hj) (loc j hj)
      (fun _ _ _ s e => stable s e) (fun _ _ r => r.2),?_⟩
    intro D S d s l r t v al rb lr endpoint m rad fine g
    obtain ⟨at',tb,p,q,test,ball⟩ := rad.1
    have enter := ball ⟨t,D,d⟩ (rev d (refl _)) (rev d (refl _))
    apply test D S d s l r t v al rb lr at' tb _ _ enter.1 enter.2 g
    · rcases endpoint with e | e
      · rw [←e]; exact enter.1
      rw [e] at ball
      exact (ball _ (small d fine) (rev d (weak lr))).1
    · rcases endpoint with e | e
      · rw [e] at ball
        exact (ball _ (rev d (weak lr)) (small d fine)).2
      rw [←e]; exact enter.2


  · refine ⟨fun _ _ => False,?_,?_⟩
    · intro n
      let p : CoordinateStocks.Native := ⟨a.d,a.pos,0,fun _ => a.v,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      let A : ArbitraryTag.Table (Sat G) p :=
        ⟨1,positive 0,0,fun _ => a.v,fun _ => 0,fun i hi => False.elim (Nat.not_lt_zero i hi),
         fun i hi => False.elim (Nat.not_lt_zero i hi),fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      refine ⟨p,rfl,anti ab (order pos),A,?_,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
      change (Int.ofNat n+1)*0<a.d
      rw [Int.mul_zero]; exact a.pos
    intro D S d s l r t v al rb lr endpoint m bad
    exact False.elim bad

#print axioms shrink
#print axioms charts
#print axioms stable
#print axioms adapted
end DenseGauge
