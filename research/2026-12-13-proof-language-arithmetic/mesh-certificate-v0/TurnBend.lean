import TurnAlternative
import TurnTriangle
import TurnCost
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site SameSite)
open CircleChart (Vertex UnitVertex)
open RealTurn (Circle Sample embed)
open TurnPair (det)
open MixedMesh (stage)
open TurnBranch (site actual eventName)
open CircleChoice (Input idle input scan base tip size)
variable {k : Int} {n i j : Nat} {b : Bool} {f : Nat → Option Bool} {c : Input}

def west : Vertex := ⟨(-1,0),1,positive 0⟩
def south : Vertex := ⟨(0,-1),1,positive 0⟩

def bend (c : Input) : Vertices
  | 0 => embed west
  | 1 => embed south
  | _ => site c

theorem bend_circle (c : Input) (j : Nat) : Circle (bend c j) := by
  cases j with
  | zero => exact RealTurn.embedded (A:=west) rfl
  | succ j =>
    cases j
    · exact RealTurn.embedded (A:=south) rfl
    exact TurnBranch.actual c

theorem bend_first (c : Input) : Positive (bend c 0) (bend c 1) :=
  inject (A:=west) (B:=south) rfl rfl (by decide)

-- One common depth per accuracy, not a selector on arbitrary cuts.
def atLevel (k : Int) := (2*k).toNat - 1

theorem atLevel_stage (h : 0<k) : stage (atLevel k) = 2*k := by
  unfold atLevel
  obtain ⟨i,r⟩ := oneRep (mulPos (positive 1) h)
  change 2*k=Int.ofNat (i+1) at r
  rw [r]
  rfl

private theorem stageLe (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem afterLevel (hk : 0<k) (i : Nat) : ∃ j, i≤j ∧ Sample k (site c) (c.v j) := by
  obtain ⟨m,rfl⟩ := oneRep hk
  let j := (m+i)+(m+i)+1
  have e : stage j=2*stage (m+i) := by
    change Int.ofNat ((m+i)+(m+i)+1+1)=2*Int.ofNat (m+i+1)
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    have a (x : Nat) : x+x+1+1=x+1+(x+1) := by rw [Nat.add_assoc x 1,Nat.add_comm 1,←Nat.add_assoc,←Nat.add_assoc]
    exact congrArg Int.ofNat (a _)
  have w := TurnBranch.sample c (positive (m+i)) (n:=j) e
  have t := stageLe (Nat.le_add_right m i)
  exact ⟨j,Nat.le_trans (Nat.le_add_left i m)
    (Nat.le_succ_of_le (Nat.le_add_right _ _)),w.1,
    CircleSigned.trim hk t w.2.1,CircleSigned.trim hk t w.2.2⟩

theorem settled_read (h : scan f n=some (i,b)) : SameSite (site (input f)) (embed (tip i b)) := by
  apply RealTurn.unique
  intro k hk
  obtain ⟨j,l,u⟩ := afterLevel (c:=input f) hk n
  change Sample k _ (CircleChoice.path f j) at u
  rw [CircleChoice.settled h l] at u
  exact ⟨_,u.2,(RealTurn.fix (CircleChoice.unit_tip i b) hk).2⟩

private theorem reach (i : Nat) : 3≤size i*size i := by
  have t := scale (positive 3) (show (1:Int)≤stage i from positive i)
  rw [timesComm _ 1,Int.one_mul] at t
  exact tri (show (3:Int)≤4 by decide) (tri t (enough (CircleChoice.size_pos i) (CircleChoice.size_pos i)))

private theorem low (f : Nat → Option Bool) (i : Nat) :
    hit 2 south (CircleChoice.path f i) := by
  unfold CircleChoice.path
  cases scan f i with
  | none => unfold hit; decide
  | some p =>
    obtain ⟨j,b⟩ := p
    let D := size j
    change 1*(1+D*D) ≤ 2*(0*(if b then 2*D else -(2*D)) - (-1)*(D*D-1))
    rw [Int.one_mul,zeroTimes,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul,
        Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero,show (2:Int)=1+1 from rfl,
        distributeLeft,Int.one_mul,Int.sub_eq_add_neg,shuffle]
    have l := orderJoin (reach j) (refl ((-1:Int)+ -1))
    have m := orderJoin l (refl (D*D))
    rw [asc (size j*size j),comm ((-1:Int)+ -1),←asc (size j*size j)] at m
    exact m

theorem bend_last (f : Nat → Option Bool) :
    Positive (bend (input f) 1) (bend (input f) 2) := by
  have p : 0<precision 2 := ChartOrder.prec (positive 1)
  exact realize (positive 1) (RealTurn.fix (A:=south) rfl p)
    (TurnBranch.sample (input f) p (atLevel_stage p)) (low f _)

theorem bend_strict (f : Nat → Option Bool) : Strict 2 (bend (input f)) := by
  intro i h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with t|t
  · rw [t]; exact .inl (bend_last f)
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)]; exact .inl (bend_first _)

theorem bend_loose (f : Nat → Option Bool) : Loose 2 (bend (input f)) :=
  ⟨fun j _ => bend_circle _ j,fun i p => .inl (bend_strict f i p)⟩

#print axioms bend_circle
#print axioms bend_first
#print axioms atLevel_stage
#print axioms settled_read
#print axioms bend_last
#print axioms bend_strict
#print axioms bend_loose
end TurnFlux
