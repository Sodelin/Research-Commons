import ReadingLevels
set_option autoImplicit false
-- The finite scaling and endpoint algebra are adapted from SecantBand,
-- GaugeWindow; only the input precision and tag quantifiers change.
namespace LevelSteps
open ModulusZone (Value)
open SignedOrderCore PairArithmetic RelationalTail
open CutAudit (Core)
open WindowSlope (le)
open WindowOscillation (InWindow)
open ReadingLevels (graph rows Valid)
open ReverseLocal (atPoint)
open ReverseWindow (Cell precision)
open CoordinateStocks (Native)
open EndpointTest (Step)
open GaugeWindow (Safe gauge)
open AdjacentSplice (Sat)
open SecantBand (scaled)
variable {a b x y z : Value} {P F : Value → Family} {D S j v w : Int}

-- A single arbitrarily narrow band controls all nearby ordinate names
-- and all positive rational secants in the chart.
def Common (P F : Value → Family) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ L U, Core L U →
    (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q l u, L p ∧ U q ∧ ¬Sep j l u ∧
      (∀ x, InWindow x a b → lt p x → lt x q →
        Lower (atPoint F x) l ∧ Upper (atPoint F x) u) ∧
      ∀ D : Int, ∀ d : 0<D, ∀ h k : Int,
        a.v*D≤h*a.d → k*b.d≤b.v*D → h<k →
        lt p ⟨h,D,d⟩ → lt ⟨k,D,d⟩ q →
        let W := PrimitiveIncrement.difference (atPoint P ⟨k,D,d⟩) (atPoint P ⟨h,D,d⟩)
        Lower W (scaled d (k-h) l) ∧ Upper W (scaled d (k-h) u)

private theorem mono (d : 0<D) (h : 0<w) (e : le x y) :
    le (scaled d w x) (scaled d w y) := by
  have g := scale d (scale h e)
  dsimp only [le,scaled]
  simp only [slide,switch,timesComm] at g ⊢
  exact g

private theorem ext {x y : Value} (a : x.v=y.v) (b : x.d=y.d) : x=y := by
  cases x; cases y; dsimp only at a b; cases a; cases b;rfl

private theorem low (d : 0<D) (s : 0<S) (h : 0<j) :
    scaled d w (GaugeBalls.low ⟨v,S,s⟩ j h) = EndpointTest.low d s h w v := by
  apply ext <;> dsimp only [scaled,GaugeBalls.low,EndpointTest.low]
  rw [timesSub,switch w j]
  exact switch D j S
private theorem high (d : 0<D) (s : 0<S) (h : 0<j) :
    scaled d w (GaugeBalls.high ⟨v,S,s⟩ j h) = EndpointTest.high d s h w v := by
  apply ext <;> dsimp only [scaled,GaugeBalls.high,EndpointTest.high]
  rw [distribute,switch w j]
  exact switch D j S

private theorem idle {D S v : Int} (L : Family) : Step L L D S j 0 v := by
  intro m
  refine ⟨m,fun x hx => ⟨x,hx,?_⟩⟩
  intro Q q u w e f
  change x.v*Q=u*x.d at e
  change x.v*Q=w*x.d at f
  have g : x.d*w=x.d*u := by rw [timesComm x.d w,timesComm x.d u,←e,←f]
  have eq := anti (unscale x.pos (show x.d*w≤x.d*u from g ▸ refl _))
    (unscale x.pos (show x.d*u≤x.d*w from g ▸ refl _))
  unfold Cell
  rw [eq,diag,zeroTimes,zeroTimes,zeroTimes,zeroTimes,diag,Int.mul_zero]
  exact ⟨refl _,refl _⟩


private theorem nodes (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)





def Test (P F : Value → Family) (j : Int) (x y : Value) :=
  ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ h k t v : Int,
    x=⟨h,D,d⟩ → y=⟨k,D,d⟩ → h≤t → t≤k →
    ∀ n : Nat, 2*j≤Int.ofNat n+1 → Sat (graph F n) ⟨t,D,d⟩ ⟨v,S,s⟩ →
    Step (atPoint P x) (atPoint P y) D S j (k-h) v

theorem localTest (dF : Valid F a b) (sP : EndpointTest.Supplied P a b)
    (c : Common P F a b) (hj : 0<j) : LebesgueMargin.Local a b (Test P F j) := by
  intro L U core lo hi
  have two : 0<2*j := mulPos (positive 1) hj
  obtain ⟨p,q,l,u,lp,uq,g,band,sec⟩ := c _ two L U core lo hi
  refine ⟨p,q,lp,uq,?_⟩
  rintro _ _ ix iy px _ _ yq D S d s h k t v rfl rfl ht tk n e hG
  by_cases hlt : h<k
  · have at' := tri ix.1 (rightScale a.pos ht)
    have tb := tri (rightScale b.pos tk) iy.2
    have pt := tri px (rightScale p.pos ht)
    have tq := weakStrict (rightScale q.pos tk) yq
    obtain ⟨⟨i,pi,m,f⟩,⟨r,pr,o,w⟩⟩ := band ⟨t,D,d⟩ ⟨at',tb⟩ pt tq
    obtain ⟨z,wz⟩ := ReadingLevels.stable hG
    obtain ⟨y,hy⟩ := (dF ⟨t,D,d⟩ ⟨at',tb⟩).1 (m+o+z)
    have mid := lower_cutoff (Nat.le_add_right _ _) hy
    have ly := weak (RelationalTail.pos pi (f y (lower_cutoff (Nat.le_add_right _ _) mid)))
    have yu := weak (RelationalTail.pos pr (w y (lower_cutoff (Nat.le_add_left _ _) mid)))
    have near := wz y (lower_cutoff (Nat.le_add_left _ _) hy)
    have grow {x y : Value} (b : Sep (2*j) x y) : Sep (Int.ofNat n+1) x y :=
      tri b (rightScale ((gap _ _).mp (RelationalTail.pos two b)) e)
    have yl : ¬Sep (2*j) y l := fun bad => noLt ly (RelationalTail.pos two bad)
    have uy : ¬Sep (2*j) u y := fun bad => noLt yu (RelationalTail.pos two bad)
    have ly' : ¬Sep (2*j) l y := fun bad => g (CutMesh.right two yu bad)
    have yu' : ¬Sep (2*j) y u := fun bad => g (CutMesh.left two ly bad)
    have close {r : Value} (yr : ¬Sep (2*j) y r) (ry : ¬Sep (2*j) r y) :
        GaugeFiniteAtlas.Inside (GaugeBalls.low ⟨v,S,s⟩ j hj)
          (GaugeBalls.high ⟨v,S,s⟩ j hj) r :=
      (GaugeBalls.interval hj).mpr
        ⟨fun b => near.2 (grow ((RelationalTail.split b y).resolve_left ry)),
          fun b => near.1 (grow ((RelationalTail.split b y).resolve_right yr))⟩
    have a' := mono d ((gap _ _).mp hlt) (x:=GaugeBalls.low ⟨v,S,s⟩ j hj) (y:=l)
      (weak (close yl ly').1)
    have b' := mono d ((gap _ _).mp hlt) (x:=u) (y:=GaugeBalls.high ⟨v,S,s⟩ j hj)
      (weak (close yu' uy).2)
    rw [low] at a'
    rw [high] at b'
    obtain ⟨wl,wu⟩ := sec D d h k ix.1 iy.2 hlt px yq
    exact EndpointTest.step (sP _ iy.1 iy.2) (CleanCut.lower_closed a' wl) (CleanCut.upper_closed b' wu)
  have eq := anti (tri ht tk) (order hlt)
  subst k
  rw [diag]
  exact idle _

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem lowerMesh {m n : Nat} {D h : Int} (p : 0<D) (mn : m≤n)
    (fine : (Int.ofNat n+1)*h<D) : (Int.ofNat m+1)*h<D := by
  by_cases z : 0<h
  · exact weakStrict (rightScale z (castLe (Nat.succ_le_succ mn))) fine
  have t := scale (positive m) (order z)
  rw [Int.mul_zero] at t
  exact weakStrict t p

-- Each late table is certified at the requested error precision.
-- Forgetting its level graph retains its actual ordinates, tags and sum.
def anyGraph (_ _ : Value) : Prop := True

theorem lateGauge (ab : le a b) (bar : GaugeBar.Bar a b)
    (dF : Valid F a b) (sP : EndpointTest.Supplied P a b) (c : Common P F a b)
    (n : Nat) :
    ∃ N, ∀ x, Late (rows F a b) N x → Late (gauge P anyGraph a b) n x := by
  let j := precision (Int.ofNat n+1) a b
  have hj : 0<j := ReverseWindow.prec_pos (positive n) ab
  obtain ⟨k,hk,loc⟩ := LebesgueMargin.number ab bar (localTest dF sP c hj)
  obtain ⟨m,e⟩ := oneRep hk
  rw [e] at loc
  obtain ⟨r,g⟩ := oneRep (show 0<2*j from mulPos (positive 1) hj)
  refine ⟨n+(m+r),?_⟩
  rintro x ⟨i,ni,p,pa,pb,A,fine,rfl⟩
  have t := Nat.le_trans (Nat.le_add_left _ _) ni
  have en : n≤i := Nat.le_trans (Nat.le_add_right _ _) ni
  have em : m≤i := Nat.le_trans (Nat.le_add_right _ _) t
  have er : r≤i := Nat.le_trans (Nat.le_add_left _ _) t
  let B : ArbitraryTag.Table (Sat anyGraph) p :=
    ⟨A.S,A.pos,A.h,A.tag,A.val,A.inside,A.mesh,fun _ _ => AdjacentSplice.includes trivial⟩
  refine ⟨n,Nat.le_refl _,p,pa,pb,B,?_,lowerMesh p.stockPos en fine,rfl⟩
  intro w wh
  have al : a.v*p.stock≤p.node w*a.d := by
    change p.node 0*a.d=a.v*p.stock at pa
    rw [←pa]
    exact rightScale a.pos (nodes p (Nat.zero_le _) (Nat.le_of_lt wh))
  have rb : p.node (w+1)*b.d≤b.v*p.stock := by
    change p.node p.last*b.d=b.v*p.stock at pb
    rw [←pb]
    exact rightScale b.pos (nodes p wh (Nat.le_refl _))
  let l : Value := ⟨p.node w,p.stock,p.stockPos⟩
  let u : Value := ⟨p.node (w+1),p.stock,p.stockPos⟩
  have left : InWindow l a b := ⟨al,tri (rightScale b.pos (p.ordered _ wh)) rb⟩
  have right : InWindow u a b := ⟨tri al (rightScale a.pos (p.ordered _ wh)),rb⟩
  have small : ¬Sep (Int.ofNat (m+1)) l u := by
    intro b'
    have h := weakStrict (scale (positive m) (A.mesh w wh)) (lowerMesh p.stockPos em fine)
    change p.stock*p.stock≤(Int.ofNat (m+1))*(p.node (w+1)*p.stock-p.node w*p.stock) at b'
    rw [←subTimes,←slide,timesComm ((Int.ofNat (m+1))*_)] at b'
    exact noLt (unscale p.stockPos b') h
  have rev : ¬Sep (Int.ofNat (m+1)) u l :=
    fun bad => noLt (rightScale p.stockPos (p.ordered w wh)) (RelationalTail.pos (positive m) bad)
  have grade : 2*j≤Int.ofNat i+1 := by rw [g];exact castLe (Nat.succ_le_succ er)
  exact loc l u left right small rev _ _ p.stockPos A.pos _ _ _ _ rfl rfl
    (A.inside w wh).1 (A.inside w wh).2 i grade (A.valid w wh)

theorem reverse (ab : le a b) (bar : GaugeBar.Bar a b)
    (dF : Valid F a b) (sP : EndpointTest.Supplied P a b) (c : Common P F a b)
    (ci : Cauchy (GaugeWindow.increment P a b)) :
    Supply (rows F a b) ∧ Cauchy (rows F a b) ∧ CutShape.IsCut (rows F a b) ∧
    ∀ p, (Lower (rows F a b) p ↔ Lower (GaugeWindow.increment P a b) p) ∧
      (Upper (rows F a b) p ↔ Upper (GaugeWindow.increment P a b) p) := by
  have sl := sP _ (refl _) ab
  have si := PrimitiveIncrement.supply (sP _ ab (refl _)) sl
  have sr := ReadingLevels.supply dF ab
  have eq := GaugeWindow.agree (G:=anyGraph) ab sl ci
  have t : NamedGraph.Agree (rows F a b) (GaugeWindow.increment P a b) := by
    constructor
    · intro k hk
      obtain ⟨n,z⟩ := eq.1 k hk
      obtain ⟨N,e⟩ := lateGauge ab bar dF sP c n
      exact ⟨N+n,fun x y u v => z x y (e _ (lower_cutoff (Nat.le_add_right _ _) u))
        (lower_cutoff (Nat.le_add_left _ _) v)⟩
    intro k hk
    obtain ⟨n,z⟩ := eq.2 k hk
    obtain ⟨N,e⟩ := lateGauge ab bar dF sP c n
    exact ⟨N+n,fun x y u v => z x y (lower_cutoff (Nat.le_add_left _ _) u)
      (e _ (lower_cutoff (Nat.le_add_right _ _) v))⟩
  have cr := WeakAnchored.through si t.1 t.2
  exact ⟨sr,cr,CleanCut.cut sr cr,FixedSorted.both sr si t⟩

#print axioms reverse
#print axioms localTest
#print axioms lateGauge
end LevelSteps
