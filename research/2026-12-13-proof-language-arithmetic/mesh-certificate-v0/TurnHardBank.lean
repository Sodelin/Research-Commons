import TurnAdversary
import TurnAvoidFan
set_option autoImplicit false
namespace TurnFlux.HardBank
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex)
open TurnPair (det)
variable {m s n i j : Nat} {P Q : Vertex}

private theorem cast (h : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  obtain ⟨d,rfl⟩ := Nat.le.dest h
  change Int.NonNeg (Int.ofNat i+Int.ofNat d-Int.ofNat i)
  rw [comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem acute (u : i≤m) (v : j≤m) : 0<dot (ray m i) (ray m j) := by
  have quadrant (t : Nat) (b : t≤m) :
      0<(ray m t).num.1 ∧ 0≤(ray m t).num.2 := by
    have p : 0<width m := positive m
    have g : 0≤Int.ofNat t := cast (Nat.zero_le _)
    have h : Int.ofNat t<width m := cast (Nat.succ_le_succ b)
    have z := ltScale p h
    rw [timesComm _ (Int.ofNat t)] at z
    exact ⟨(gap _ _).mp (weakStrict (CircleChart.scale0 g (weak h)) z), 
      CircleChart.nonneg (weak (positive 1)) (CircleChart.nonneg (weak p) g)⟩
  have side := quadrant i u
  have b := quadrant j v
  have w := orderJoin (refl _) (CircleChart.nonneg side.2 b.2) (a:=(ray m i).num.1*(ray m j).num.1)
  rw [Int.add_zero] at w
  exact tri (mulPos side.1 b.1) w

theorem unique (u : i≤m) (v : j≤m) (h : det (ray m i).num (ray m j).num=0) : i=j := by
  have z {side b : Nat} (l : side<b) (c : b≤m) (g : det (ray m side).num (ray m b).num=0) : False := by
    have w := spread l c
    unfold apart at w
    rw [g,Int.mul_zero] at w
    have t := weak (mulPos (ray m side).pos (ray m b).pos)
    have p := orderJoin t t
    rw [Int.add_zero] at p
    exact noLt p w
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (z l v h)
  · exact l
  exact False.elim (z l u (by rw [reverse,h,Int.neg_zero]))

inductive Side where | a | b | c | d
def rot (P : Vertex) : Side → Vertex
 | .a => P
 | .b => normal P
 | .c => normal (normal P)
 | .d => normal (normal (normal P))

theorem unit (p : UnitVertex P) (x : Side) : UnitVertex (rot P x) := by
  cases x
  · exact p
  · exact normal_unit p
  · exact normal_unit (normal_unit p)
  exact normal_unit (normal_unit (normal_unit p))

theorem rotDot (P Q : Vertex) : dot (normal P) Q= -det P.num Q.num := by
  change P.num.2*Q.num.1+ -P.num.1*Q.num.2=_
  rw [timesComm (-_),timesNeg,timesComm Q.num.2,det,Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm]

theorem labels (u : i≤m) (v : j≤m) (x : Side)
    (h : dot (rot (ray m i) x) (ray m j)=0) : i=j := by
  have no : dot (ray m i) (ray m j)≠0 :=
    fun z => noLt (refl 0) (show (0:Int)<0 from z ▸ acute u v)
  cases x <;> dsimp only [rot] at h
  · exact False.elim (no h)
  · rw [rotDot] at h
    exact unique u v (by rw [←Int.neg_neg (det _ _),h,Int.neg_zero])
  · rw [rotDot,normal_dot] at h
    exact False.elim (no (by rw [←Int.neg_neg (dot _ _),h,Int.neg_zero]))
  rw [rotDot,normal_dot,rotDot,Int.neg_neg] at h
  exact unique u v h
#print axioms acute
#print axioms unique
#print axioms labels

def cut (m x : Nat) := if x≤m then x else 0
theorem bounded (m x : Nat) : cut m x≤m := by
  unfold cut
  split
  · assumption
  exact Nat.zero_le _

theorem key (u : 0<j) (v : j≤m) (x : Nat) : cut m x=j ↔ x=j := by
  unfold cut
  split
  · exact Iff.rfl
  next t =>
    exact ⟨fun e => False.elim (Nat.ne_of_lt u e),fun e => False.elim (t (e.symm ▸ v))⟩

inductive Slot (m s : Nat) where
  | known (j : Nat) (u : 0<j) (v : j≤m) (side : Side)
  | unknown (i : Nat) (t : i<s)

def frame (x : World) : Slot m s → Vertex
 | .known j _ _ side => rot (ray m j) side
 | .unknown i _ => ray m (cut m (x i))

theorem certified_frame (x : World) (p : Slot m s) : UnitVertex (frame x p) := by
  cases p
  · exact unit (certified _ _) _
  exact certified _ _

def query (p q : Slot m s) (x : World) := checkHit 1 (frame x p) (frame x q)

theorem true_hit {A B : Vertex} : checkHit 1 A B=true ↔ hit 1 A B := by
  unfold checkHit hit
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem cold (u : i≤m) (v : j≤m) :
    checkHit 1 (ray m i) (ray m j)=false := by
  cases e : checkHit 1 (ray m i) (ray m j) with
  | false => rfl
  | true =>
    have z := NoLoss.rightAngle (certified _ _) (certified _ _) (true_hit.mp e)
    have t := acute u v
    rw [z] at t
    exact False.elim (noLt (refl _) t)

theorem simple (p q : Slot m s) : Simple (query p q) := by
  have one {j : Nat} (u : 0<j) (v : j≤m) (i : Nat)
      (f : Nat → Bool) (z : ∀ t, t≤m → f t=true → j=t) :
      Simple (fun x => f (cut m (x i))) := by
    refine .inr ⟨i,j,u,?_⟩
    intro x y e
    have l : cut m (x i)=j ↔ cut m (y i)=j := (key u v _).trans (e.trans (key u v _).symm)
    dsimp only
    cases side : f (cut m (x i)) with
    | true =>
      have w := (z _ (bounded _ _) side).symm
      rw [l.mp w,←w,side]
    | false =>
      cases b : f (cut m (y i)) with
      | false => rfl
      | true =>
        have w := (z _ (bounded _ _) b).symm
        rw [l.mpr w,←w,b] at side
        contradiction
  cases p with
  | known j u v side =>
    cases q with
    | known => exact .inl (fun _ _ => rfl)
    | unknown i t =>
      apply one u v i (fun t => checkHit 1 (rot (ray m j) side) (ray m t))
      intro t b e
      exact labels v b side (NoLoss.rightAngle (unit (certified _ _) side) (certified _ _) (true_hit.mp e))
  | unknown i t =>
    cases q with
    | known j u v side =>
      apply one u v i (fun t => checkHit 1 (ray m t) (rot (ray m j) side))
      intro t b e
      have d := NoLoss.rightAngle (certified _ _) (unit (certified _ _) side) (true_hit.mp e)
      apply labels v b side
      rw [dot,timesComm,timesComm (rot _ _).num.2]
      exact d
    | unknown l b =>
      refine .inl ?_
      intro x y
      unfold query
      exact (cold (bounded _ _) (bounded _ _)).trans (cold (bounded _ _) (bounded _ _)).symm

#print axioms certified_frame
#print axioms simple

theorem right (p : UnitVertex P) : hit 1 (normal P) P := by
  unfold hit
  rw [Int.one_mul,normal_dot,show dot P P=P.den*P.den from p]
  exact refl _

def Covers (m s : Nat) (x : World) :=
  ∀ q : Slot m s, ∃ p : Slot m s, query p q x=true

theorem classify (x : World) (h : ∀ i, x i≤m) : Covers m s x ↔ Good s x := by
  constructor
  · intro g i b
    obtain ⟨p,t⟩ := g (.unknown i b)
    cases p with
    | known j u v side =>
      have d := NoLoss.rightAngle (unit (certified _ _) side) (certified _ _) (true_hit.mp t)
      have w := (key u v _).mp (labels v (bounded m (x i)) side d).symm
      rw [w];exact u
    | unknown l e =>
      have z := cold (bounded m (x l)) (bounded m (x i))
      exact False.elim (Bool.noConfusion (z.symm.trans t))
  intro g q
  cases q with
  | known j u v side =>
    have p := certified m j
    have t := normal_unit p
    have r := normal_unit t
    have d := normal_unit r
    cases side
    · exact ⟨.known j u v .b,true_hit.mpr (right p)⟩
    · exact ⟨.known j u v .c,true_hit.mpr (right t)⟩
    · exact ⟨.known j u v .d,true_hit.mpr (right r)⟩
    exact ⟨.known j u v .a,true_hit.mpr
      (NoLoss.quarter d r t p (right r) (right t) (right p))⟩
  | unknown i b =>
    refine ⟨.known (x i) (g i b) (h i) .b,?_⟩
    unfold query
    dsimp only [frame,cut]
    rw [if_pos (h i)]
    exact true_hit.mpr (right (certified _ _))

inductive Tree (m s : Nat) : Nat → (World → Bool) → Prop where
 | done {b : Bool} {n : Nat} : Tree m s n (fun _ => b)
 | ask {n : Nat} (p q : Slot m s) {g : Bool → World → Bool} :
    (∀ b, Tree m s n (g b)) → Tree m s (n+1) (fun x => g (query p q x) x)

theorem hardness {f : World → Bool} (t : Tree m s n f) (hm : 0<m)
    (ok : ∀ x, (∀ i, x i≤m) → (f x=true ↔ Covers m s x)) : m*s≤n := by
  refine hard ?_ hm (s:=s) (f:=f) (fun x h => (ok x h).trans (classify x h))
  clear ok
  induction t with
  | done => exact .done
  | ask p q _ ih => exact .ask (simple p q) ih

#print axioms classify
#print axioms hardness

theorem branch {f : World → Bool} (t : Tree m s n f) (p q : Slot m s) :
    Tree m s (n+1) (fun x => if query p q x then true else f x) := by
  apply Tree.ask p q (g:=fun b x => if b then true else f x)
  intro b
  cases b
  · exact t
  exact .done

theorem row (i : Nat) (b : i<s) (j : Nat) (v : j≤m) :
    ∃ f, Tree m s j f ∧ ∀ x : World, (∀ l, x l≤m) →
      (f x=true ↔ 0<x i ∧ x i≤j) := by
  induction j with
  | zero =>
    refine ⟨_,.done (b:=false),fun x _ => ⟨fun e => Bool.noConfusion e,?_⟩⟩
    exact fun z => False.elim (Nat.not_lt_of_ge z.2 z.1)
  | succ j ih =>
    obtain ⟨f,t,e⟩ := ih (Nat.le_of_succ_le v)
    let p : Slot m s := .known (j+1) (Nat.succ_pos j) v .b
    let q : Slot m s := .unknown i b
    refine ⟨_,branch t p q,?_⟩
    intro x h
    have a : query p q x=true ↔ x i=j+1 := by
      unfold query p q
      dsimp only [frame,cut]
      rw [if_pos (h i)]
      constructor
      · intro w
        exact (labels v (h i) .b (NoLoss.rightAngle (unit (certified _ _) .b)
          (certified _ _) (true_hit.mp w))).symm
      intro w
      rw [w]
      exact true_hit.mpr (right (certified _ _))
    split
    next w =>
      rw [a.mp w]
      exact ⟨fun _ => ⟨Nat.succ_pos _,Nat.le_refl _⟩,fun _ => rfl⟩
    next w =>
      exact ⟨fun z => ⟨((e x h).mp z).1,Nat.le_succ_of_le ((e x h).mp z).2⟩,
        fun z => (e x h).mpr ⟨z.1,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne z.2 (fun l => w (a.mpr l)))⟩⟩

theorem both {f g : World → Bool} {r : Nat} (t : Tree m s n f) (u : Tree m s r g) :
    Tree m s (r+n) (fun x => f x && g x) := by
  induction t with
  | @done b n =>
    cases b
    · exact .done
    have inc {k : Nat} {h : World → Bool} (v : Tree m s k h) : Tree m s (k+n) h := by
      induction v with
      | done => exact .done
      | ask p q _ ih => rw [Nat.succ_add];exact .ask p q ih
    exact inc u
  | @ask n p q a _ ih =>
    exact Tree.ask p q (g:=fun b x => a b x && g x) ih

theorem upper (m s : Nat) (j : Nat) (u : j≤s) :
    ∃ f, Tree m s (m*j) f ∧ ∀ x : World, (∀ l, x l≤m) → (f x=true ↔ Good j x) := by
  induction j with
  | zero => exact ⟨_,.done (b:=true),fun x _ =>
      ⟨fun _ i b => False.elim (Nat.not_lt_zero i b),fun _ => rfl⟩⟩
  | succ j ih =>
    obtain ⟨f,t,e⟩ := ih (Nat.le_of_succ_le u)
    obtain ⟨g,r,h⟩ := row j u m (Nat.le_refl m)
    refine ⟨_,both r t,?_⟩
    intro x b
    have pair (c d : Bool) : (c && d)=true ↔ c=true ∧ d=true := by
      cases c
      · exact ⟨fun l => Bool.noConfusion l,fun l => Bool.noConfusion l.1⟩
      exact ⟨fun l => ⟨rfl,l⟩,fun l => l.2⟩
    apply (pair _ _).trans
    constructor
    · rintro ⟨a,w⟩ i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with y|y
      · subst i;exact ((h x b).mp a).1
      exact (e x b).mp w i y
    intro c
    exact ⟨(h x b).mpr ⟨c j (Nat.lt_succ_self j),b j⟩,
      (e x b).mpr (fun i y => c i (Nat.lt_succ_of_lt y))⟩

theorem tight (m s : Nat) :
    ∃ f, Tree m s (m*s) f ∧ ∀ x : World, (∀ l, x l≤m) → (f x=true ↔ Covers m s x) := by
  obtain ⟨f,t,e⟩ := upper m s s (Nat.le_refl _)
  exact ⟨f,t,fun x h => (e x h).trans (classify x h).symm⟩
#print axioms row
#print axioms both
#print axioms upper
#print axioms tight
end TurnFlux.HardBank

