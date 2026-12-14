import TurnBend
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

private theorem same (S : Site) : SameSite S S :=
  ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

private theorem back {S T : Site} (e : SameSite S T) : SameSite T S :=
  ⟨fun p => ⟨(e.1 p).1.symm,(e.1 p).2.symm⟩,fun p => ⟨(e.2 p).1.symm,(e.2 p).2.symm⟩⟩

private theorem below_hit (i : Nat) :
    hit (1+size i*size i) west (tip i false) := by
  let D := size i
  change 1*(1+D*D) ≤ (1+D*D)*((-1)*(-(2*D))-0*(D*D-1))
  rw [Int.one_mul,timesNeg (-1),timesComm (-1),timesNeg,Int.neg_neg,timesComm _ 1,Int.one_mul,
      zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm (1+D*D) (2*D)]
  exact enough (tip i false).pos (mulPos (positive 1) (CircleChoice.size_pos i))

theorem lower_joint (e : scan f n=some (i,false)) : RationalJoint 2 (bend (input f)) := by
  let k := (tip i false).den
  have l : 0<k := (tip i false).pos
  have a : UnitVertex west := rfl
  have s := RealTurn.unit (twist_unit k) a
  have u := effort_pos k
  have z := RealTurn.fix s (ChartOrder.prec u)
  have x := realize u z (RealTurn.fix a (ChartOrder.prec u)) (close_first a l)
  have y := realize u z (RealTurn.fix (A:=south) rfl (ChartOrder.prec u))
    (close_second a (q:=by rfl) l
      (show hit k west south from enlarge_hit (positive 0) l (by unfold hit;decide)))
  have w := realize u z (RealTurn.fix (CircleChoice.unit_tip i false) (ChartOrder.prec u))
    (close_second a (CircleChoice.unit_tip i false) l (below_hit i))
  refine ⟨_,s,?_⟩
  intro j _
  cases j with
  | zero => exact x
  | succ l =>
    cases l
    · exact y
    exact ChartOrder.recode (same _) (back (settled_read e)) w

theorem upper_cycle (e : scan f n=some (i,true)) : Obstruction 2 (bend (input f)) (0,1,2) := by
  have r : 0<det (tip i true).num west.num := by
    let D := size i
    change 0<(D*D-1)*0-(2*D)*(-1)
    rw [Int.mul_zero,timesNeg,timesComm _ 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero]
    exact mulPos (positive 1) (CircleChoice.size_pos _)
  have h := inject (CircleChoice.unit_tip i true) (B:=west) rfl r
  exact ⟨⟨by decide,by decide,by decide⟩,bend_first _,bend_last f,
    ChartOrder.recode (back (settled_read e)) (same _) h⟩

private theorem conflict {U : Vertex} (hk : 0<k) (x : hit k U west) (y : hit k U base) : False := by
  have l := hit_strict hk x
  have r := hit_strict hk y
  change 0<U.num.1*0-U.num.2*(-1) at l
  change 0<U.num.1*0-U.num.2*1 at r
  rw [Int.mul_zero,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero] at l
  rw [Int.mul_zero,Int.sub_eq_add_neg,comm 0,Int.add_zero] at r
  have t := negOrder (weak l)
  rw [Int.neg_zero] at t
  exact noLt t r

theorem joint_event (h : Joint 2 (bend (input f))) : ∃ i b, f i=some b := by
  obtain ⟨S,s,u⟩ := h
  obtain ⟨k,hk,r⟩ := together u
  have m := ChartOrder.prec hk
  let j := atLevel (precision k)
  obtain ⟨U,p⟩ := RealTurn.dense s _ m
  let F : Nat → Vertex
    | 0 => west
    | 1 => south
    | _ => CircleChoice.path f j
  have g : Frame 2 (bend (input f)) k F := by
    intro i _
    cases i with
    | zero => exact RealTurn.fix (A:=west) rfl m
    | succ l =>
      cases l
      · exact RealTurn.fix (A:=south) rfl m
      exact TurnBranch.sample (input f) m (atLevel_stage m)
  have w := r k (refl _) F U g p
  cases q : scan f j with
  | some v => exact ⟨_,_,CircleChoice.found q⟩
  | none =>
    have a := w 2 (Nat.le_refl _)
    change hit k U (CircleChoice.path f j) at a
    rw [CircleChoice.path,q] at a
    exact False.elim (conflict hk (w 0 (Nat.zero_le _)) a)

theorem no_joint : ¬Joint 2 (bend idle) := by
  intro h
  obtain ⟨_,_,p⟩ := joint_event (f:=fun _ => none) h
  contradiction

private def cardinal : Nat → Vertex
  | 0 => west
  | 1 => south
  | _ => base

private theorem card (i : Nat) :
    UnitVertex (cardinal i) ∧ SameSite (bend idle i) (embed (cardinal i)) := by
  cases i with
  | zero => exact ⟨rfl,same _⟩
  | succ j =>
    cases j
    · exact ⟨rfl,same _⟩
    exact ⟨rfl,TurnBranch.east⟩

private theorem ordered (p : Positive (bend idle i) (bend idle j)) : i<j := by
  have h := (test (card i).1 (card j).1).mp (ChartOrder.recode (card i).2 (card j).2 p)
  have c (i : Nat) : i=0 ∨ i=1 ∨ ∃ m, i=m+2 := by
    cases i with
    | zero => exact .inl rfl
    | succ m =>
      cases m
      · exact .inr (.inl rfl)
      exact .inr (.inr ⟨_,rfl⟩)
  rcases c i with rfl|rfl|⟨a,rfl⟩ <;> rcases c j with rfl|rfl|⟨b,rfl⟩ <;>
    first | exact Nat.zero_lt_succ _ | exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
          | exact False.elim (noLt (refl (0:Int)) h)
          | exact False.elim (noLt (show (-1:Int)≤0 by decide) h)

theorem no_cycle : ¬∃ w, Obstruction 2 (bend idle) w := by
  rintro ⟨_,_,x,y,z⟩
  exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_trans (ordered x) (ordered y)) (ordered z))

theorem no_answer : Strict 2 (bend idle) ∧ Loose 2 (bend idle) ∧
    ¬(Joint 2 (bend idle) ∨ ∃ w, Obstruction 2 (bend idle) w) :=
  ⟨bend_strict _,bend_loose _,fun p => p.elim no_joint no_cycle⟩

theorem idle_none {F : Nat → Vertex} (h : Frame 2 (bend idle) (effort k) F) :
    inspect 2 k F=none := by
  cases t : inspect 2 k F with
  | none => rfl
  | some v =>
    have p := inspection h t
    cases v with
    | inl A =>
      obtain ⟨a,w⟩ := p
      exact False.elim (no_joint ⟨_,RealTurn.embedded a,w⟩)
    | inr w => exact False.elim (no_cycle ⟨w,p⟩)

theorem fork (n : Nat) :
    (∀ b, TurnBranch.Prefix n (eventName n b) idle ∧ Strict 2 (bend (eventName n b)) ∧
      SameSite (bend (eventName n b) 2) (embed (tip n b))) ∧
    RationalJoint 2 (bend (eventName n false)) ∧
    Obstruction 2 (bend (eventName n true)) (0,1,2) :=
  ⟨fun b => ⟨TurnBranch.shared n b,bend_strict _,settled_read (CircleChoice.event_fire n b)⟩,
    lower_joint (CircleChoice.event_fire n false),upper_cycle (CircleChoice.event_fire n true)⟩

#print axioms lower_joint
#print axioms upper_cycle
#print axioms joint_event
#print axioms no_joint
#print axioms no_cycle
#print axioms no_answer
#print axioms idle_none
#print axioms fork
end TurnFlux
