import GaugeBalls
import CutAudit
set_option autoImplicit false
namespace CutMesh
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
variable {L U : Value → Prop} {p q : Value} {k D : Int}

private theorem scan (c : Core L U) (d : 0<D) (big : 2*k<D) (A : Int)
    (N : Nat) (l : L ⟨A,D,d⟩) (r : U ⟨A+Int.ofNat N,D,d⟩) :
    ∃ x y, L x ∧ U y ∧ ¬Sep k x y := by
  let f (i : Nat) : Value := ⟨A+Int.ofNat i,D,d⟩
  have next (i : Nat) : CutAudit.lt (f i) (f (i+1)) := by
    change (A+Int.ofNat i)*D < (A+(Int.ofNat i+1))*D
    rw [←asc,timesComm _ D,timesComm _ D]
    exact ltScale d (show A+Int.ofNat i<A+Int.ofNat i+1 from refl _)
  have near (i : Nat) : ¬Sep k (f i) (f (i+2)) := by
    intro h
    have e : A+Int.ofNat (i+2) - (A+Int.ofNat i)=2 := by
      change A+(Int.ofNat i+1+1)-(A+Int.ofNat i)=2
      rw [asc (Int.ofNat i),←asc,comm (A+Int.ofNat i),Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
      rfl
    change D*D≤k*((A+Int.ofNat (i+2))*D-(A+Int.ofNat i)*D) at h
    rw [←subTimes,e,←slide,timesComm k,timesComm (2*k) D] at h
    exact noLt (unscale d h) big
  have aux (i : Nat) : L (f i) ∨ ∃ x y, L x ∧ U y ∧ ¬Sep k x y := by
    induction i with
    | zero =>
      change L ⟨A+0,D,d⟩ ∨ _
      rw [Int.add_zero]
      exact .inl l
    | succ i ih =>
      rcases ih with h|g
      · rcases c.locate _ _ (next (i+1)) with u|v
        · exact .inl u
        exact .inr ⟨_,_,h,v,near i⟩
      exact .inr g
  exact (aux N).resolve_left (fun h => c.apart _ h r)

theorem narrow (c : Core L U) (l : L p) (r : U q) (hk : 0<k) :
    ∃ x y, L x ∧ U y ∧ ¬Sep k x y := by
  let T := 2*k+1
  let A := p.v*q.d*T
  let B := q.v*p.d*T
  let D := p.d*q.d*T
  have ht : 0<T := tri (mulPos (positive 1) hk) (weak (show 2*k<2*k+1 from refl _))
  have d : 0<D := mulPos (mulPos p.pos q.pos) ht
  have big : 2*k<D := by
    have u := rightScale ht (show 1≤p.d*q.d from mulPos p.pos q.pos)
    rw [Int.one_mul] at u
    exact u
  obtain ⟨N,e⟩ := Int.le.dest_sub (show A≤B from rightScale ht (weak (CutAudit.separated c l r)))
  refine scan c d big A N ?_ ?_
  · apply (CutAudit.respect (x:=p) c _).1.mp l
    change p.v*(p.d*q.d*T)=(p.v*q.d*T)*p.d
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  · have eq : A+Int.ofNat N=B := by
      change B-A=Int.ofNat N at e
      rw [←e,comm,Int.sub_eq_add_neg,asc,comm (-A),inverse,Int.add_zero]
    rw [eq]
    apply (CutAudit.respect (x:=q) c _).2.mp r
    change q.v*(p.d*q.d*T)=(q.v*p.d*T)*q.d
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

#print axioms scan
#print axioms narrow

variable {a b t x y z : Value} {n m : Nat}
open GaugeConnectivity

private theorem start (h : CutAudit.lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

theorem left (hk : 0<k) (xy : le x y) (s : Sep k y z) : Sep k x z := by
  have p := scale x.pos s
  have q := scale (mulPos hk z.pos) xy
  unfold RelationalTail.Sep
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin (refl _) (negOrder q))

theorem right (hk : 0<k) (yz : le y z) (s : Sep k x y) : Sep k x z := by
  have p := scale z.pos s
  have q := scale (mulPos hk x.pos) yz
  unfold RelationalTail.Sep
  apply unscale y.pos
  simp only [timesSub,slide,timesComm,switch] at p q ⊢
  exact tri p (orderJoin q (refl _))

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
theorem shrink (ab : le a b) (c : Core L U)
    (lo : ∀ x, CutAudit.lt x a → L x) (hi : ∀ y, CutAudit.lt b y → U y)
    (lp : L p) (uq : U q) (n : Nat) :
    ∃ l h t m, L l ∧ U h ∧ le a t ∧ le t b ∧
      (∀ x, CutAudit.lt l x → CutAudit.lt x h → Ball n m t x) ∧
      (∀ y, (¬Sep (Int.ofNat m+1) y t) → (¬Sep (Int.ofNat m+1) t y) →
        CutAudit.lt p y ∧ CutAudit.lt y q) := by
  obtain ⟨p',pp,lp'⟩ := c.left p lp
  obtain ⟨q',qq,uq'⟩ := c.right q uq
  obtain ⟨m,hm,r,k,hk,i,j,e⟩ := joint (mulPos p.pos p'.pos) (mulPos q'.pos q.pos) n
  obtain ⟨l,h,ll,uh,w⟩ := narrow c lp uq hm
  have lh := weak (CutAudit.separated c ll uh)
  have lb : le l b := order (fun d => c.apart _ ll (hi _ d))
  have ah : le a h := order (fun d => c.apart _ (lo _ d) uh)
  obtain ⟨t,at',tb,lt',th⟩ : ∃ t, le a t ∧ le t b ∧ le l t ∧ le t h := by
    by_cases z : l.v*a.d<a.v*l.d
    · exact ⟨a,refl _,ab,weak z,ah⟩
    exact ⟨l,order z,lb,refl _,lh⟩
  refine ⟨l,h,t,m,ll,uh,at',tb,?_,?_⟩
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

#print axioms shrink
end CutMesh
