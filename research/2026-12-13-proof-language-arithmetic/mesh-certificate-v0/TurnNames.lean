import TurnGroup
import CircleOverlap
set_option autoImplicit false
namespace TurnBranch
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open MovingWindow (Near atom)
open CircleChart (Vertex)
open CircleCover (Observe)
open CircleChoice (Input idle event input tip first second base size)
open ChartChord (Site SameSite)
open MixedMesh (stage)
variable {x y : Value} {T U : Point} {k : Int} {n : Nat} {c : Input}

def site (c : Input) : Site := ⟨c.horizontal,c.vertical⟩
def Prefix (n : Nat) (a b : Input) := ∀ j, j≤n → a.v j=b.v j
def eventName (n : Nat) (b : Bool) := input (event n b)


private theorem shot {s : Nat → Value} (f : CircleChoice.Fast s) (hk : 0<k)
    (e : stage n=2*k) : Observe k (CircleChoice.limit s f) (s n) := by
  obtain ⟨l,u,v⟩ := CircleCompletion.shrink (s n) hk
  obtain ⟨r,w,z⟩ := CircleCompletion.shrink (OrientedCut.neg (s n)) hk
  have d := OrientedCut.reflected.mpr w
  rw [OrientedCut.involution] at d
  have g := mt OrientedCut.reflected.mp z
  rw [OrientedCut.involution] at g
  have j : 0<2*(2*k) := mulPos (positive 1) (mulPos (positive 1) hk)
  refine ⟨⟨_,⟨_,j,n,?_⟩,g⟩,_,⟨_,j,n,?_⟩,v⟩
  · rintro y ⟨m,b,rfl⟩
    have h := f n m b
    rw [e] at h
    exact (RelationalTail.split d _).resolve_left h.1
  rintro y ⟨m,b,rfl⟩
  have h := f n m b
  rw [e] at h
  exact (RelationalTail.split u _).resolve_right h.2

theorem sample (c : Input) (hk : 0<k) (e : stage n=2*k) :
    RealTurn.Sample k (site c) (c.v n) :=
  ⟨c.unit _,⟨(RealTurn.valid (c.unit n) false).1,(RealTurn.valid (c.unit n) false).2,shot c.fx hk e⟩,
    (RealTurn.valid (c.unit n) true).1,(RealTurn.valid (c.unit n) true).2,shot c.fy hk e⟩

theorem actual (c : Input) : RealTurn.Circle (site c) := by
  apply RealTurn.circle
  intro k hk
  obtain ⟨i,e⟩ := oneRep (mulPos (positive 1) hk)
  exact ⟨_,sample c hk (n:=i) e.symm⟩

theorem dormant (n : Nat) : idle.v n = base := by
  have s : CircleChoice.scan (fun _ => none) n=none := by
    induction n with
    | zero => rfl
    | succ i h => rw [CircleChoice.scan,h];rfl
  change CircleChoice.path (fun _ => none) n = _
  rw [CircleChoice.path,s]

theorem east : SameSite (site idle) (RealTurn.embed RealTurn.one) := by
  apply RealTurn.unique
  intro k h
  obtain ⟨i,e⟩ := oneRep (mulPos (positive 1) h)
  have w := sample idle h (n:=i) e.symm
  rw [dormant] at w
  exact ⟨_,w.2,(RealTurn.fix (A:=RealTurn.one) rfl h).2⟩

theorem shared (n : Nat) (b : Bool) : Prefix n (eventName n b) idle := by
  intro i e
  rw [dormant]
  change CircleChoice.path (event n b) i=_
  rw [CircleChoice.path,CircleChoice.event_quiet n b i e]

theorem after (n : Nat) (b : Bool) (m : Nat) (h : n<m) : (eventName n b).v m=tip n b :=
  CircleChoice.settled (CircleChoice.event_fire n b) h

theorem approach (n : Nat) (b : Bool) :
    ∀ m, Near (2*stage n) (first base) (first ((eventName n b).v m)) ∧
      Near (2*stage n) (second base) (second ((eventName n b).v m)) := by
  intro m
  by_cases e : m≤n
  · rw [shared n b m e,dormant]
    have t (x : Value) : Near (2*stage n) x x := by
      have q : ¬Sep (2*stage n) x x := fun a => noLt (refl _)
        (RelationalTail.pos (mulPos (positive 1) (positive n)) a)
      exact ⟨q,q⟩
    exact ⟨t _,t _⟩
  rw [after n b m (Nat.lt_of_not_ge e)]
  exact CircleChoice.close (Nat.le_refl _) b

#print axioms sample
#print axioms actual
#print axioms east
#print axioms shared
#print axioms after
#print axioms approach
end TurnBranch
