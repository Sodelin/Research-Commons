import ContourSquare
set_option autoImplicit false
namespace StrictContours
open QuarterArcBridge ContourSquare
open ArcTaggedGrid (insert at_even at_odd)
open ContourArcBand (cellDen den_pos)
open ContourImaginary (actual)

structure Grid where
  x : Nat → Int
  n : Nat
  d : Int
  H : Int
  hd : 0<d
  ends : x 0=0 ∧ x n=d
  cells : ∀ i, i<n → 0≤x i ∧ x i≤x (i+1) ∧ x (i+1)-x i≤H

structure Band where
  x : Nat → Int
  u : Nat → Int
  n : Nat
  d : Int
  Q : Int
  hd : 0<d
  hQ : 0<Q
  ends : x 0=0 ∧ x n=d
  ord : ∀ i, i<n → x i≤x (i+1)
  speed : ∀ i, i≤n → SpeedReceipt d Q (x i) (u i)

def Band.D (b : Band) := b.d*b.Q
def Band.L (b : Band) := lowArc b.x b.u b.n
def Band.U (b : Band) := highArc b.x b.u b.n
theorem Band.pos (b : Band) : 0<b.D := Int.mul_pos b.hd b.hQ
theorem cross (a b : Band) : b.D*a.L≤a.D*b.U :=
  (bands_cross a.x b.x a.u b.u a.n b.n a.d b.d a.Q b.Q a.hd b.hd a.hQ b.hQ
    a.ends.1 b.ends.1 a.ends.2 b.ends.2 a.ord b.ord a.speed b.speed).1

def Arc (g : Grid) (R V : Int) : Prop :=
  0<R ∧ ∃ t v : Nat → Int, total v g.n=V ∧
    ∀ i, i<g.n → g.x i≤t i ∧ t i≤g.x (i+1) ∧
      cellDen g.d (g.x i) (t i) (g.x (i+1))*v i=actual g.d (g.x i) (t i) (g.x (i+1))*R

def Square (g : Grid) (R V : Int) : Prop :=
  ∃ W : Int, 0<W ∧ R=2*g.d*W ∧ ∃ v : Nat → Int, total v g.n=V ∧
    ∀ i, i<g.n → Pair g.d W (g.x i) (g.x (i+1)) (v i)

def Covers (F : Grid → Int → Int → Prop) : Prop :=
  ∀ g R V, F g R V → 0<R ∧ ∃ b : Band,
    R*b.L≤b.D*V ∧ b.D*V≤R*b.U ∧
      ∀ N : Int, 0<N → N*g.H≤g.d → N*(b.U-b.L)≤b.D

theorem arc_covers : Covers Arc := by
  rintro g R V ⟨hr,t,v,rfl,h⟩
  obtain ⟨Q,hQ,sx,st,rx,rt⟩ := stock g.x t g.n g.d g.hd
  have o := ArcTaggedGrid.every_step g.x t g.n (fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩)
  have ends : insert g.x t 0=0 ∧ insert g.x t (2*g.n)=g.d :=
    ⟨(at_even g.x t 0).trans g.ends.1,(at_even g.x t g.n).trans g.ends.2⟩
  let b : Band := ⟨_,_,_,_,_,g.hd,hQ,ends,o,ArcTaggedGrid.every_receipt _ _ _ _ _ _ _ rx rt⟩
  obtain ⟨S,hs,w,rw,lo,hi,width,_,_⟩ := ArcTaggedGrid.calibrate g.x t sx st g.x sx g.n g.n
    g.d Q g.d Q g.H g.hd hQ g.hd hQ g.ends g.ends
    (fun i hi => ⟨(g.cells i hi).1,(h i hi).1,(h i hi).2.1,(g.cells i hi).2.2⟩)
    (fun i hi => (g.cells i hi).2.1) rx rt rx
  have same : S*total v g.n=R*total w g.n := by
    rw [←total_scale,←total_scale]
    apply ArcTaggedGrid.total_congr
    intro i hi
    have dp : 0<cellDen g.d (g.x i) (t i) (g.x (i+1)) :=
      Int.mul_pos (Int.mul_pos (den_pos _ _ g.hd) (den_pos _ _ g.hd)) (den_pos _ _ g.hd)
    apply cancel_left _ _ _ dp
    rw [Int.mul_left_comm, (h i hi).2.2, Int.mul_left_comm _ R, rw i hi]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  refine ⟨hr,b,?_,?_,?_⟩
  · apply Int.le_of_mul_le_mul_left _ hs
    rw [Int.mul_left_comm S b.D,same,Int.mul_left_comm b.D R,Int.mul_left_comm S R]
    exact Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt hr)
  · apply Int.le_of_mul_le_mul_left _ hs
    rw [Int.mul_left_comm S b.D,same,Int.mul_left_comm b.D R,Int.mul_left_comm S R]
    exact Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hr)
  · intro N hn fine
    have z := Int.mul_le_mul_of_nonneg_left width (Int.le_of_lt hn)
    rw [←Int.mul_assoc] at z
    exact Int.le_trans z (Int.mul_le_mul_of_nonneg_right fine (Int.le_of_lt hQ))

theorem square_covers : Covers Square := by
  rintro g R V ⟨W,hW,rfl,z,rfl,h⟩
  have hp : 0<2*g.d := Int.mul_pos (by decide) g.hd
  obtain ⟨Q,hQ,u,v,ru,rv⟩ := stock (twice g.x) (center g.x) g.n (2*g.d) hp
  have o := ArcTaggedGrid.every_step (twice g.x) (center g.x) g.n (by
    intro i hi
    have h' := (g.cells i hi).2.1
    unfold twice center
    constructor <;> omega)
  have ends : insert (twice g.x) (center g.x) 0=0 ∧
      insert (twice g.x) (center g.x) (2*g.n)=2*g.d := by
    exact ⟨(at_even _ _ 0).trans (by unfold twice; rw [g.ends.1,Int.mul_zero]),
      (at_even _ _ g.n).trans (by unfold twice; rw [g.ends.2])⟩
  let b : Band := ⟨_,_,_,_,_,hp,hQ,ends,o,ArcTaggedGrid.every_receipt _ _ _ _ _ _ _ ru rv⟩
  have mid := mid_band g.x u v g.n g.d Q g.H g.hd g.ends g.cells ru rv
  have same : b.D*total z g.n=(2*g.d*W)*total (read g.x v) g.n := by
    rw [←total_scale,←total_scale]
    apply ArcTaggedGrid.total_congr
    intro i hi
    have p := pair g.d Q (g.x i) (g.x (i+1)) (v i) g.hd (rv i hi)
    apply cancel_left _ _ _ (h i hi).1
    unfold ContourSquare.read
    rw [Int.mul_left_comm, (h i hi).2.2.2, Int.mul_left_comm (SquarePeriod.atEdge (g.d,g.x i) (g.d,g.x (i+1))).2 (2*g.d*W), p.2.2.2]
    exact Int.mul_left_comm _ _ _
  have hr := Int.mul_pos hp hW
  refine ⟨hr,b,?_,?_,?_⟩
  · rw [same]
    exact Int.mul_le_mul_of_nonneg_left mid.1 (Int.le_of_lt hr)
  · rw [same]
    exact Int.mul_le_mul_of_nonneg_left mid.2.1 (Int.le_of_lt hr)
  · intro N hn fine
    have z' := Int.mul_le_mul_of_nonneg_left mid.2.2 (Int.le_of_lt hn)
    rw [←Int.mul_assoc] at z'
    have d := g.hd
    exact Int.le_trans z' (Int.mul_le_mul_of_nonneg_right (show N*g.H≤2*g.d by omega) (Int.le_of_lt hQ))

def Supply (F : Grid → Int → Int → Prop) :=
  ∀ g, ∃ R V, F g R V

theorem supplies (g : Grid) : (∃ R V, Arc g R V) ∧ (∃ R V, Square g R V) := by
  obtain ⟨R,W,hR,hW,v,s,ar,sr,_⟩ := actual_cross g.x g.x g.x g.n g.n g.d g.d g.H g.H
    g.hd g.hd g.ends g.ends (fun i hi => ⟨(g.cells i hi).1,Int.le_refl _,(g.cells i hi).2⟩) g.cells
  exact ⟨⟨R,_,hR,g.x,v,rfl,fun i hi => ⟨Int.le_refl _,(g.cells i hi).2.1,ar i hi⟩⟩,
    ⟨_,_,W,hW,rfl,s,rfl,sr⟩⟩

theorem fine_grid (M : Int) (hm : 0<M) : ∃ g : Grid, M*g.H≤g.d := by
  let n := M.toNat
  have hn : (n:Int)=M := Int.toNat_of_nonneg (Int.le_of_lt hm)
  refine ⟨⟨fun i => (i:Int),n,M,1,hm,⟨rfl,hn⟩,?_⟩,by change M*1≤M; rw [Int.mul_one]; exact Int.le_refl _⟩
  intro i _
  dsimp only
  exact ⟨Int.ofNat_nonneg i,by omega,by omega⟩

-- Signed linear tests. For q positive, (p,q) is a strict lower test at p/q;
-- (-p,-q) is the corresponding upper test. Margin in test units is 1/M.
def Probe (F : Grid → Int → Int → Prop) (p q : Int) :=
  ∃ M N : Int, 0<M ∧ 0<N ∧ ∀ g R V, F g R V → N*g.H≤g.d → R≤M*(q*V-p*R)

def Scalar (p q : Int) :=
  ∃ b : Band, p*b.D<q*b.L ∧ p*b.D<q*b.U

theorem drift (q D R V L U N c : Int) (hr : 0<R) (hc : 0<c)
    (ql : -c≤q) (qu : q≤c) (hn : 0<N)
    (lo : R*L≤D*V) (hi : D*V≤R*U) (w : N*(U-L)≤D) :
    N*(q*(D*V-R*L))≤c*(D*R) ∧ N*(q*(D*V-R*U))≤c*(D*R) := by
  have a := Int.mul_le_mul_of_nonneg_left qu (show 0≤D*V-R*L by omega)
  have b := Int.mul_le_mul_of_nonneg_left ql (show 0≤R*U-D*V by omega)
  have h := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt (Int.mul_pos hc hr))
  have l := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hn)
  have u := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt hn)
  have f := Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub hi (Int.le_refl (R*L))) (Int.le_of_lt (Int.mul_pos hn hc))
  have t := Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub (Int.le_refl (R*U)) lo) (Int.le_of_lt (Int.mul_pos hn hc))
  simp only [Int.mul_sub,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l u h f t ⊢
  constructor <;> omega

theorem from_probe {F : Grid → Int → Int → Prop} (cov : Covers F) (sup : Supply F)
    (p q : Int) (P : Probe F p q) : Scalar p q := by
  obtain ⟨M,N,hm,hn,test⟩ := P
  let c := (q.natAbs:Int)+1
  have pos := Int.ofNat_nonneg q.natAbs
  have abs : -c≤q ∧ q≤c := by unfold c; constructor <;> omega
  have hc : 0<c := by unfold c; omega
  let T := M*c+1
  have ht : 0<T := by have := Int.mul_pos hm hc; unfold T; omega
  obtain ⟨g,fg⟩ := fine_grid (max N T) (Int.lt_of_lt_of_le hn (Int.le_max_left _ _))
  have fine (z : Int) (hz : 0<z) (h : z≤max N T) : z*g.H≤g.d := by
    if hh : 0≤g.H then exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h hh) fg
    else exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hz) (by omega)) (Int.le_of_lt g.hd)
  obtain ⟨R,V,r⟩ := sup g
  obtain ⟨hr,b,lo,hi,w⟩ := cov g R V r
  have s := test g R V r (fine N hn (Int.le_max_left _ _))
  have pair' := drift q b.D R V b.L b.U T c hr hc abs.1 abs.2 ht lo hi (w T ht (fine T ht (Int.le_max_right _ _)))
  have one (Y : Int) (h : T*(q*(b.D*V-R*Y))≤c*(b.D*R)) : p*b.D<q*Y := by
    have a := Int.mul_le_mul_of_nonneg_left s (Int.le_of_lt (Int.mul_pos ht b.pos))
    have l := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hm)
    have gap := Int.mul_lt_mul_of_pos_right (show M*c<T by unfold T; omega) (Int.mul_pos b.pos hr)
    apply Int.lt_of_not_ge
    intro neg
    have z := Int.mul_le_mul_of_nonneg_left neg
      (Int.le_of_lt (Int.mul_pos (Int.mul_pos ht hm) hr))
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at a l z gap
    omega
  exact ⟨b,one b.L pair'.1,one b.U pair'.2⟩

theorem to_probe {F : Grid → Int → Int → Prop} (cov : Covers F)
    (p q : Int) (P : Scalar p q) : Probe F p q := by
  obtain ⟨a,al,au⟩ := P
  let c := (q.natAbs:Int)+1
  have pos := Int.ofNat_nonneg q.natAbs
  have abs : -c≤ -q ∧ -q≤c := by unfold c; constructor <;> omega
  have hc : 0<c := by unfold c; omega
  have hp := a.pos
  let M := a.D+a.D
  have hm : 0<M := Int.add_pos hp hp
  have ht := Int.mul_pos hm hc
  refine ⟨M,M*c,hm,ht,?_⟩
  intro g R V hv fine
  obtain ⟨hr,b,lo,hi,w⟩ := cov g R V hv
  have dp := b.pos
  have pair' := drift (-q) b.D R V b.L b.U (M*c) c hr hc abs.1 abs.2 ht lo hi (w _ ht fine)
  have one (Y : Int) (h : (M*c)*(-q*(b.D*V-R*Y))≤c*(b.D*R))
      (s : b.D*(p*a.D+1)≤a.D*(q*Y)) : R≤M*(q*V-p*R) := by
    have t := Int.mul_le_mul_of_nonneg_left s (Int.le_of_lt (Int.mul_pos (Int.add_pos hr hr) hc))
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hc dp)
    unfold M at h ⊢
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,
      Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at t h ⊢
    omega
  if sign : 0≤q then
    apply one _ pair'.2
    have l := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt al) (Int.le_of_lt dp)
    have h := Int.mul_le_mul_of_nonneg_left (cross a b) sign
    exact Int.le_trans l (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h)
  else
    apply one _ pair'.1
    have l := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt au) (Int.le_of_lt dp)
    have h := Int.mul_le_mul_of_nonpos_left (show q≤0 by omega) (cross b a)
    exact Int.le_trans l (by simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h)

theorem equivalence (p q : Int) : (Probe Arc p q ↔ Scalar p q) ∧ (Probe Square p q ↔ Scalar p q) :=
  ⟨⟨from_probe arc_covers (fun g => (supplies g).1) p q,to_probe arc_covers p q⟩,
   ⟨from_probe square_covers (fun g => (supplies g).2) p q,to_probe square_covers p q⟩⟩

theorem both_names (p q : Int) :
    (Probe Arc p q ↔ Probe Square p q) ∧ (Probe Arc (-p) (-q) ↔ Probe Square (-p) (-q)) :=
  ⟨(equivalence p q).1.trans (equivalence p q).2.symm,
    (equivalence (-p) (-q)).1.trans (equivalence (-p) (-q)).2.symm⟩

#print axioms arc_covers
#print axioms square_covers
#print axioms supplies
#print axioms fine_grid
#print axioms drift
#print axioms from_probe
#print axioms to_probe
#print axioms equivalence
#print axioms both_names
end StrictContours
