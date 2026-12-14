import TurnProduct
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

def embed (A : Vertex) : Site := ⟨rat (coord false A),rat (coord true A)⟩

theorem fix (e : UnitVertex A) (hk : 0<k) : Sample k (embed A) A :=
  ⟨e,CircleSigned.fix hk (valid e false).1 (valid e false).2,
    CircleSigned.fix hk (valid e true).1 (valid e true).2⟩

theorem embedded (e : UnitVertex A) : Circle (embed A) :=
  circle (fun _ hk => ⟨_,fix e hk⟩)

theorem rational (a : UnitVertex A) (b : UnitVertex B) :
    SameSite (mul (embedded a) (embedded b)) (embed (product A B)) := by
  apply unique
  intro k hk
  have h := budget_pos hk
  exact ⟨_,(evaluate (embedded a) (embedded b) hk (fix a h) (fix b h)).2,(fix (unit a b) hk).2⟩

theorem pair {p q : TurnPair.Raw} (a : 0<TurnPair.norm p) (b : 0<TurnPair.norm q) :
    SameSite (mul (embedded (TurnPair.unit a)) (embedded (TurnPair.unit b)))
      (embed (TurnPair.read (TurnPair.compose p q) (by
        rw [TurnPair.norm_compose];exact mulPos a b))) := by
  rw [TurnPair.multiply a b]
  exact rational (TurnPair.unit a) (TurnPair.unit b)

theorem copy (e : SameSite P Q) (a : Sample k P A) : Sample k Q A :=
  ⟨a.1,ChartChord.copy e.1 a.2.1,ChartChord.copy e.2 a.2.2⟩

theorem congruent (p : Circle P) (q : Circle Q) (r : Circle R) (s : Circle S)
    (e : SameSite P R) (f : SameSite Q S) : SameSite (mul p q) (mul r s) := by
  apply unique
  intro k hk
  obtain ⟨_,a⟩ := dense p _ (budget_pos hk)
  obtain ⟨_,b⟩ := dense q _ (budget_pos hk)
  exact ⟨_,(evaluate p q hk a b).2,(evaluate r s hk (copy e a) (copy f b)).2⟩

theorem commutative (p : Circle P) (q : Circle Q) : SameSite (mul p q) (mul q p) := by
  apply unique
  intro k hk
  obtain ⟨A,a⟩ := dense p _ (budget_pos hk)
  obtain ⟨B,b⟩ := dense q _ (budget_pos hk)
  have eq : product A B = product B A := by
    unfold product
    congr 1
    · exact TurnPair.symm _ _
    exact timesComm _ _
  refine ⟨_,(evaluate p q hk a b).2,?_⟩
  rw [eq]
  exact (evaluate q p hk b a).2

private theorem relax (h : 0<k) (a : Sample (budget k) P A) : Sample k P A := by
  have g : k≤budget k := by
    have d : k≤32*k := by
      have e := rightScale h (show (1:Int)≤32 by decide)
      rw [Int.one_mul] at e
      exact e
    unfold budget need
    rw [←slide,←slide,←slide,←slide]
    exact d
  exact ⟨a.1,trim h g a.2⟩

theorem associative (p : Circle P) (q : Circle Q) (r : Circle R) :
    SameSite (mul (closed p q) r) (mul p (closed q r)) := by
  apply unique
  intro k hk
  have h := budget_pos hk
  obtain ⟨A,a⟩ := dense p _ (budget_pos h)
  obtain ⟨B,b⟩ := dense q _ (budget_pos h)
  obtain ⟨C,c⟩ := dense r _ (budget_pos h)
  have eq : product (product A B) C = product A (product B C) := by
    unfold product
    congr 1
    · exact TurnPair.assoc _ _ _
    exact slide _ _ _
  refine ⟨_,(evaluate (closed p q) r hk (evaluate p q h a b) (relax h c)).2,?_⟩
  rw [eq]
  exact (evaluate p (closed q r) hk (relax h a) (evaluate q r h b c)).2

def one : Vertex := ⟨(1,0),1,positive 0⟩
theorem neutral : Circle (embed one) := embedded (show UnitVertex one from rfl)

theorem identity (p : Circle P) : SameSite (mul p neutral) P := by
  apply unique
  intro k hk
  obtain ⟨A,a⟩ := dense p _ (budget_pos hk)
  have eq : product A one=A := by
    change (⟨TurnPair.compose A.num (TurnPair.real 1),A.den*1,mulPos A.pos (positive 0)⟩ : Vertex) = A
    congr 1
    · exact TurnPair.identity _
    rw [timesComm,Int.one_mul]
  refine ⟨_,(evaluate p neutral hk a (fix (A:=one) rfl (budget_pos hk))).2,?_⟩
  rw [eq]
  exact (relax hk a).2

def reverse (P : Site) : Site := ⟨P.x,CircleCover.reflect P.y⟩
def bar (A : Vertex) : Vertex := ⟨TurnPair.bar A.num,A.den,A.pos⟩

theorem bar_sample (a : Sample k P A) : Sample k (reverse P) (bar A) := by
  refine ⟨?_,a.2.1,CircleCover.push a.2.2⟩
  change sq A.num.1 + sq (-A.num.2) = sq A.den
  unfold sq
  rw [timesNeg,timesComm (-_),timesNeg,Int.neg_neg]
  exact a.1

theorem inverse_closed (p : Circle P) : Circle (reverse P) := by
  apply circle
  intro k hk
  obtain ⟨_,a⟩ := dense p _ hk
  exact ⟨_,bar_sample a⟩

theorem inverse (p : Circle P) : SameSite (mul p (inverse_closed p)) (embed one) := by
  apply unique
  intro k hk
  obtain ⟨A,a⟩ := dense p _ (budget_pos hk)
  refine ⟨_,(evaluate p (inverse_closed p) hk a (bar_sample a)).2,?_⟩
  have e := (fix (A:=one) rfl hk).2
  have t : CircleChart.Coincide one (product A (bar A)) := by
    change 1*(A.den*A.den)=(TurnPair.compose A.num (TurnPair.bar A.num)).1*1 ∧
      0*(A.den*A.den)=(TurnPair.compose A.num (TurnPair.bar A.num)).2*1
    have h : TurnPair.norm A.num=A.den*A.den := a.1
    rw [TurnPair.norm_form,h,Int.one_mul,zeroTimes]
    dsimp only [TurnPair.real]
    rw [timesComm _ 1,Int.one_mul,zeroTimes]
    exact ⟨rfl,rfl⟩
  exact ⟨CircleSigned.recode hk e.1 t.1,CircleSigned.recode hk e.2 t.2⟩

theorem reverse_congruent (h : SameSite P Q) : SameSite (reverse P) (reverse Q) :=
  ⟨h.1,fun x => ⟨(h.2 (OrientedCut.neg x)).2,(h.2 (OrientedCut.neg x)).1⟩⟩

-- This precision law characterizes the product even with only unit rational snapshots.
def Extends (P Q R : Site) :=
  ∀ k : Int, 0<k → ∀ A B, Sample (budget k) P A → Sample (budget k) Q B →
    Sample k R (product A B)

theorem characterization (p : Circle P) (q : Circle Q) :
    Extends P Q R ↔ SameSite (mul p q) R := by
  constructor
  · intro e
    apply unique
    intro k hk
    obtain ⟨_,a⟩ := dense p _ (budget_pos hk)
    obtain ⟨_,b⟩ := dense q _ (budget_pos hk)
    exact ⟨_,(evaluate p q hk a b).2,(e _ hk _ _ a b).2⟩
  exact fun h _ hk _ _ a b => copy h (evaluate p q hk a b)

#print axioms reverse_congruent
#print axioms characterization
#print axioms embedded
#print axioms rational
#print axioms pair
#print axioms congruent
#print axioms commutative
#print axioms associative
#print axioms identity
#print axioms inverse_closed
#print axioms inverse
end RealTurn
