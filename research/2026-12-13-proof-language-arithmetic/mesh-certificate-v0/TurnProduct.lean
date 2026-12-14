import TurnDense
set_option autoImplicit false
namespace RealTurn
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Supply Cauchy Late Family Lower Upper)
open CutHost (Point rat)
open CircleSigned (Snap Domain Valid Norm)
open ChartChord (Site Seen SameSite)
open CircleChart (Vertex UnitVertex sq)
open MovingWindow (atom)
open TurnPair (product)
open EndpointMotion (add)
open OrientedCut (neg)
open MixedMesh (stage)
variable {P Q R S : Site} {A B C D : Vertex} {k n : Int} {x y z w : Value}

def need (k : Int) := 2*(2*(2*k))
def budget (k : Int) := need (2*(2*k))
theorem need_pos (hk : 0<k) : 0<need k :=
  mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) hk))
theorem budget_pos (hk : 0<k) : 0<budget k :=
  need_pos (mulPos (positive 1) (mulPos (positive 1) hk))

theorem trim (h : 0<k) (g : k≤n) (s : Seen n P A) : Seen k P A :=
  ⟨CircleSigned.trim h g s.1,CircleSigned.trim h g s.2⟩

private theorem transport {x' y' : Value} (h : 0<k) (a : AdjacentSplice.Same x x')
    (b : AdjacentSplice.Same y y') (e : ¬Sep k x y) : ¬Sep k x' y' := by
  have l : WindowSlope.le x x' := by unfold WindowSlope.le; rw [a]; exact refl _
  have r : WindowSlope.le y' y := by unfold WindowSlope.le; rw [b]; exact refl _
  exact fun z => e (CutMesh.left h l (CutMesh.right h r z))

private theorem imag (A B : Vertex) :
    AdjacentSplice.Same (add (ChartOrder.prod (coord false A) (coord true B))
      (ChartOrder.prod (coord true A) (coord false B))) (coord true (product A B)) := by
  dsimp only [AdjacentSplice.Same,coord,add,AdjacentSplice.plus,ChartOrder.prod,
    product,TurnPair.compose]
  rw [←distributeLeft,slide];rfl

private theorem real (A B : Vertex) :
    AdjacentSplice.Same (add (ChartOrder.prod (coord false A) (coord false B))
      (neg (ChartOrder.prod (coord true A) (coord true B)))) (coord false (product A B)) := by
  dsimp only [AdjacentSplice.Same,coord,add,AdjacentSplice.plus,ChartOrder.prod,
    product,TurnPair.compose,OrientedCut.neg]
  rw [←distributeLeft,slide];rfl

theorem perturb (b : Bool) (hk : 0<k) (a : Seen (need k) P A) (s : Seen (need k) P C)
    (t : Seen (need k) Q B) (r : Seen (need k) Q D) :
    ¬Sep k (coord b (product A B)) (coord b (product C D)) := by
  have j : 0<2*k := mulPos (positive 1) hk
  cases b
  · exact transport hk (real A B) (real C D) (CircleCompletion.joinNear
      (ChartOrder.perturb j a.1 s.1 t.1 r.1)
      (mt OrientedCut.reflected.mp (ChartOrder.perturb j s.2 a.2 r.2 t.2)))
  exact transport hk (imag A B) (imag C D) (CircleCompletion.joinNear
    (ChartOrder.perturb j a.1 s.1 t.2 r.2) (ChartOrder.perturb j a.2 s.2 t.1 r.1))

-- No unit test on the input samples. Membership requires only signed coordinate snapshots.
def rows (b : Bool) (P Q : Site) : Family :=
  fun i x => ∃ A B, Seen (stage i) P A ∧ Seen (stage i) Q B ∧ x = coord b (product A B)

theorem supplied (b : Bool) (p : Circle P) (q : Circle Q) : Supply (rows b P Q) := by
  intro n
  obtain ⟨A,_,a⟩ := dense p _ (positive n)
  obtain ⟨B,_,s⟩ := dense q _ (positive n)
  exact ⟨_,n,Nat.le_refl _,A,B,a,s,rfl⟩

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem later {b : Bool} (hk : 0<k) :
    ∃ n, ∀ x, Late (rows b P Q) n x → ∃ A B, Seen k P A ∧ Seen k Q B ∧
      x = coord b (product A B) := by
  obtain ⟨n,rfl⟩ := oneRep hk
  refine ⟨n,?_⟩
  rintro x ⟨i,g,A,B,a,s,f⟩
  exact ⟨A,B,trim hk (stageLe g) a,trim hk (stageLe g) s,f⟩

theorem cauchy (b : Bool) (P Q : Site) : Cauchy (rows b P Q) := by
  intro k hk
  obtain ⟨n,g⟩ := later (b:=b) (P:=P) (Q:=Q) (need_pos hk)
  refine ⟨n,?_⟩
  intro x y a s
  obtain ⟨_,_,r,t,rfl⟩ := g _ a
  obtain ⟨_,_,u,v,rfl⟩ := g _ s
  exact perturb b hk u r v t

def value (b : Bool) (p : Circle P) (q : Circle Q) : Point :=
  CutHost.value (CleanCut.cut (supplied b p q) (cauchy b P Q))

def mul (p : Circle P) (q : Circle Q) : Site :=
  ⟨value false p q,value true p q⟩

theorem observe (b : Bool) (p : Circle P) (q : Circle Q) (hk : 0<k)
    (a : Seen (budget k) P A) (s : Seen (budget k) Q B) :
    CircleCover.Observe k (value b p q) (coord b (product A B)) := by
  have j : 0<2*(2*k) := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨n,g⟩ := later (b:=b) (P:=P) (Q:=Q) (budget_pos hk)
  let t := coord b (product A B)
  obtain ⟨l,u,v⟩ := CircleCompletion.shrink t hk
  obtain ⟨r,m,f⟩ := CircleCompletion.shrink (neg t) hk
  have d := OrientedCut.reflected.mpr m
  rw [OrientedCut.involution] at d
  have w := mt OrientedCut.reflected.mp f
  rw [OrientedCut.involution] at w
  refine ⟨⟨neg r,⟨_,j,n,?_⟩,w⟩,l,⟨_,j,n,?_⟩,v⟩
  · intro x h
    obtain ⟨_,_,c,e,rfl⟩ := g _ h
    exact (RelationalTail.split d _).resolve_left (perturb b j a c s e)
  intro x h
  obtain ⟨_,_,c,e,rfl⟩ := g _ h
  exact (RelationalTail.split u _).resolve_right (perturb b j c a e s)

theorem evaluate (p : Circle P) (q : Circle Q) (hk : 0<k)
    (a : Sample (budget k) P A) (s : Sample (budget k) Q B) :
    Sample k (mul p q) (product A B) := by
  have e := unit a.1 s.1
  have f (b : Bool) : Snap k (value b p q) (coord b (product A B)) :=
    ⟨(valid e b).1,(valid e b).2,observe b p q hk a.2 s.2⟩
  exact ⟨e,f false,f true⟩

theorem closed (p : Circle P) (q : Circle Q) : Circle (mul p q) := by
  apply circle
  intro k hk
  obtain ⟨_,a⟩ := dense p _ (budget_pos hk)
  obtain ⟨_,b⟩ := dense q _ (budget_pos hk)
  exact ⟨_,evaluate p q hk a b⟩

#print axioms perturb
#print axioms supplied
#print axioms cauchy
#print axioms value
#print axioms observe
#print axioms evaluate
#print axioms closed
end RealTurn
