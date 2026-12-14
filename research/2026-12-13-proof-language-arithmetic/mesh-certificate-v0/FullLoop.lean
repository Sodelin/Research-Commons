import ComplexNames
import GaussianSimilarity
set_option autoImplicit false
namespace FullLoop
open Strict ComplexNames GaussianCleared GaussianSimilarity SquarePeriod QuarterArcBridge
open GeometricShares (circleNum circleDen)
open ContourArcBand (cellDen)

def unit : Nat → G
  | 0 => (1,0)
  | n+1 => turn (unit n)
def spin (n : Nat) (a : G) := mul (unit n) a

theorem norm_unit (n : Nat) : normSq (unit n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unit,turn,normSq,Int.neg_mul,Int.mul_neg,Int.neg_neg]
    rw [Int.add_comm]; exact ih

theorem spin_zero (a : G) : spin 0 a=a := by
  simp [spin,unit,mul,Int.one_mul,Int.zero_mul]
theorem spin_step (n : Nat) (a : G) : spin (n+1) a=turn (spin n a) := by
  simp only [spin,unit,mul,turn,Int.neg_mul]
  apply Prod.ext <;> dsimp only <;> omega
theorem spin_four (a : G) : spin 4 a=spin 0 a := by
  change mul (unit 0) a=mul (unit 0) a; rfl

theorem scale_spin (n : Nat) (k : Int) (a : G) : scale k (spin n a)=spin n (scale k a) := by
  simp only [scale,spin,mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
theorem sub_spin (n : Nat) (a b : G) : sub (spin n a) (spin n b)=spin n (sub a b) := by
  simp only [sub,spin,mul,Int.mul_sub]
  apply Prod.ext <;> dsimp only <;> omega

-- Glue geometric endpoints across unrelated positive coordinate scales.
theorem arc_glue (n : Nat) (d e : Int) :
    scale (circleDen e 0) (spin n (circleNum d d)) =
    scale (circleDen d d) (spin (n+1) (circleNum e 0)) := by
  rw [scale_spin,scale_spin,spin_step]
  have h (a : G) : turn (spin n a)=spin n (turn a) := by
    simp only [spin,turn,mul,Int.mul_neg]
    apply Prod.ext <;> dsimp only <;> omega
  rw [h]
  apply congrArg (spin n)
  simp only [circleDen,circleNum,turn,scale,Int.mul_zero,Int.sub_self,Int.add_zero,Int.sub_zero,
    Int.neg_zero,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem sq_glue (n : Nat) (d e : Int) :
    scale e (spin n (d,d)) = scale d (spin (n+1) (e,-e)) := by
  rw [scale_spin,scale_spin,spin_step]
  simp only [scale,spin,turn,mul,Int.mul_neg,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  apply Prod.ext <;> dsimp only <;> omega

def chordAt (n : Nat) (d a t b r u v : Int) :=
  let delta := sub (scale (circleDen d a) (spin n (circleNum d b)))
                   (scale (circleDen d b) (spin n (circleNum d a)))
  let z := spin n (circleNum d t)
  cellDen d a t b*u=dot delta z*r ∧ cellDen d a t b*v=det z delta*r

theorem chord_iff (n : Nat) (d a t b r u v : Int) :
    chordAt n d a t b r u v ↔ chord d a t b r u v := by
  unfold chordAt
  simp only [scale_spin,sub_spin]
  have f (x z : G) : dot x z=(mul x (conj z)).1 ∧ det z x=(mul x (conj z)).2 := by
    simp only [dot,det,mul,conj,Int.mul_neg,Int.sub_neg,Int.mul_comm]
    exact ⟨trivial,by omega⟩
  simp only [spin,dot_mul,det_mul,norm_unit,Int.one_mul]
  rw [(f _ _).1,(f _ _).2]
  rfl

theorem edge (n : Nat) (a b : G) : atEdge (spin n a) (spin n b)=atEdge a b := by
  induction n with
  | zero => rw [spin_zero,spin_zero]
  | succ n ih => rw [spin_step,spin_step,rotate_edge,ih]

def foldedAt (n : Nat) (d a b r u v : Int) :=
  let p := atEdge (spin n (d,a)) (spin n (d,b))
  let q := atEdge (spin n (d,-b)) (spin n (d,-a))
  0<p.2 ∧ p.2=q.2 ∧ p.2*u=r*(p.1.1+q.1.1) ∧ p.2*v=r*(p.1.2+q.1.2)

theorem folded_iff (n : Nat) (d a b r u v : Int) :
    foldedAt n d a b r u v ↔ folded d a b r u v := by
  unfold foldedAt
  rw [edge,edge];rfl

def arcAt (n : Nat) : Joint := fun k x y r => 0<r ∧ ∃ (g : Grid k) (t u v : Nat → Int),
  tags g t ∧
  (∀ i, i<g.n → chordAt n g.d (g.x i) (t i) (g.x (i+1)) r (u i) (v i)) ∧
  x=total u g.n ∧ y=total v g.n

def sqAt (n : Nat) : Joint := fun k x y r => 0<r ∧ ∃ (g : Grid k) (u v : Nat → Int),
  (∀ i, i<g.n → foldedAt n g.d (g.x i) (g.x (i+1)) r (u i) (v i)) ∧
  x=total u g.n ∧ y=total v g.n

theorem arc_eq (n : Nat) : arcAt n=arc := by
  funext k x y r
  simp only [arcAt,arc,chord_iff]
theorem sq_eq (n : Nat) : sqAt n=sq := by
  funext k x y r
  simp only [sqAt,sq,folded_iff]

-- Raw add, not average. Each witness has its own grid, tags and stock.
-- The output denominator is the product; no reduction or shared scale.
def plus (P Q : Joint) : Joint := fun k x y t =>
  ∃ a b r c d s : Int, P k a b r ∧ Q k c d s ∧
    x=a*s+c*r ∧ y=b*s+d*r ∧ t=r*s

def loop (F : Nat → Joint) := plus (plus (F 0) (F 1)) (plus (F 2) (F 3))

def Pos (P : Joint) : Prop := ∀ k x y r, P k x y r → 0<r
def Half (P : Joint) : Prop := ∀ k x y r, P (2*k) x y r → P k x y r

def relax {k : Int} (g : Grid (2*k)) : Grid k :=
  ⟨g.x,g.n,g.d,g.H,g.hd,g.ends,g.steps,by
    have j := g.fine
    rw [Int.mul_assoc] at j
    have d := g.hd
    omega⟩

theorem arc_half : Half arc := by
  rintro k x y r ⟨hr,g,t,u,v,h,c,l,w⟩
  exact ⟨hr,relax g,t,u,v,h,c,l,w⟩
theorem sq_half : Half sq := by
  rintro k x y r ⟨hr,g,u,v,c,l,w⟩
  exact ⟨hr,relax g,u,v,c,l,w⟩

theorem plus_pos {P : Joint} (p : Pos P) : Pos (plus P P) := by
  rintro k x y r ⟨a,b,s,c,d,t,h,g,_,_,rfl⟩
  exact Int.mul_pos (p _ _ _ _ h) (p _ _ _ _ g)
theorem plus_half {P : Joint} (p : Half P) : Half (plus P P) := by
  rintro k x y r ⟨a,b,s,c,d,t,h,g,l,w,j⟩
  exact ⟨a,b,s,c,d,t,p _ _ _ _ h,p _ _ _ _ g,l,w,j⟩

-- A single inequality for either projection and either sign.
def score (i lo : Bool) (a b x y r : Int) :=
  let z := if i then y else x
  if lo then b*z-a*r else a*r-b*z

def test (P : Joint) (i lo : Bool) (a b : Int) := ∃ m : Int, 0<m ∧
  ∀ x y r, P (m*b) x y r → r≤m*score i lo a b x y r

theorem test_sum {P : Joint} (hp : Pos P) (h : Half P)
    (i lo : Bool) (a b : Int) :
    test (plus P P) i lo a b ↔ test P i lo a (2*b) := by
  constructor
  · rintro ⟨m,hm,c⟩
    refine ⟨m,hm,?_⟩
    intro x y r p
    have hr := hp _ _ _ _ p
    rw [Int.mul_left_comm m 2] at p
    have q := h _ _ _ _ p
    have u := c _ _ _ ⟨x,y,r,x,y,r,q,q,rfl,rfl,rfl⟩
    apply Int.le_of_mul_le_mul_left _ hr
    cases i <;> cases lo <;>
      simp only [score,show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,if_true,if_false,Bool.false_eq_true,Int.mul_add,Int.add_mul,
        Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at u ⊢ <;> omega
  · rintro ⟨m,hm,c⟩
    refine ⟨_,Int.mul_pos (by decide : (0:Int)<2) hm,?_⟩
    rintro _ _ _ ⟨x,y,r,u,v,s,p,q,rfl,rfl,rfl⟩
    have hr := hp _ _ _ _ p
    have hs := hp _ _ _ _ q
    rw [Int.mul_comm 2 m,Int.mul_assoc] at p q
    have l := Int.mul_le_mul_of_nonneg_right (c _ _ _ p) (Int.le_of_lt hs)
    have w := Int.mul_le_mul_of_nonneg_right (c _ _ _ q) (Int.le_of_lt hr)
    have t := Int.mul_pos hr hs
    cases i <;> cases lo <;>
      simp only [score,show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,if_true,if_false,Bool.false_eq_true,Int.mul_add,Int.add_mul,
        Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at l w ⊢ <;> omega

def proj (P : Joint) (i : Bool) : Family := if i then im P else re P
def probe (P : Joint) (i lo : Bool) (a b : Int) :=
  if lo then Lower (proj P i) a b else Upper (proj P i) a b

theorem probe_eq (P : Joint) (i lo : Bool) (a b : Int) :
    probe P i lo a b ↔ test P i lo a b := by
  cases i <;> cases lo <;>
    simp only [probe,proj,re,im,Lower,Upper,test,score,Bool.false_eq_true,if_false,if_true]
  all_goals
    constructor
    · rintro ⟨m,hm,c⟩
      refine ⟨m,hm,?_⟩
      intro x y r p
      exact c _ _ ⟨_,p⟩
    · rintro ⟨m,hm,c⟩
      refine ⟨m,hm,?_⟩
      rintro z r ⟨w,p⟩
      exact c _ _ _ p

theorem four {F : Nat → Joint} {P : Joint} (eq : ∀ n, F n=P) (hp : Pos P)
    (h : Half P) (i lo : Bool) (a b : Int) :
    probe (loop F) i lo a b ↔ probe P i lo a (4*b) := by
  rw [probe_eq,probe_eq,loop,eq 0,eq 1,eq 2,eq 3,
    test_sum (plus_pos hp) (plus_half h),test_sum hp h,
    ←Int.mul_assoc,show (2:Int)*2=4 by rfl]

-- Raw full contour, so the scalar endpoint is tested at a/(4b).
def quarter (p : RatProbe) : RatProbe := ⟨p.a,4*p.b,Int.mul_pos (by decide) p.pos⟩
def LoopNames (P : Joint) (p : RatProbe) :=
  ((Lower (re P) p.a p.b ↔ p.a<0) ∧ (Upper (re P) p.a p.b ↔ 0<p.a)) ∧
  ((Lower (im P) p.a p.b ↔ BandNames.Lower scalar (quarter p)) ∧
   (Upper (im P) p.a p.b ↔ BandNames.Upper scalar (quarter p)))

theorem promote {F : Nat → Joint} {P : Joint} (eq : ∀ n, F n=P) (hp : Pos P)
    (h : Half P) (p : RatProbe) (n : Names P (quarter p)) : LoopNames (loop F) p := by
  have g (i lo : Bool) := four eq hp h i lo p.a p.b
  exact ⟨⟨(g false true).trans n.1.1,(g false false).trans n.1.2⟩,
    ⟨(g true true).trans n.2.1,(g true false).trans n.2.2⟩⟩

theorem full_names (p : RatProbe) :
    LoopNames (loop arcAt) p ∧ LoopNames (loop sqAt) p :=
  ⟨promote arc_eq (fun _ _ _ _ j => j.1) arc_half p (complex_names _).1,
   promote sq_eq (fun _ _ _ _ j => j.1) sq_half p (complex_names _).2⟩

#print axioms arc_glue
#print axioms sq_glue
#print axioms spin_four
#print axioms chord_iff
#print axioms folded_iff
#print axioms four
#print axioms full_names
end FullLoop
