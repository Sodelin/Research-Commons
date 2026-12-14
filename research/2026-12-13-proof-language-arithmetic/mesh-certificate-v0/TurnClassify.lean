import TurnCover
set_option autoImplicit false
namespace TurnFlux
open SignedOrderCore PairArithmetic
open ChartOrder (Positive precision)
open ChartChord (Site)
open CircleChart (Vertex UnitVertex sq)
open RealTurn (Circle Sample embed)
open TurnPair (Raw det product)
variable {P Q A B : Vertex} {S T : Site} {k m x y a b : Int}

variable {U V : Vertex} {C D : Site} {t l : Int}
variable {n i : Nat} {X : Vertices} {F : Nat → Vertex} {z : Int}


variable {O : Vertex} {R : Site} {b c : Nat}

def classify (n : Nat) (k : Int) (F : Nat → Vertex) : Option Bool :=
  if (encloseAll n k F).isSome then some true
  else if covers n (effort k) F then some false
  else none

theorem yes (p : Frame n X (effort k) F) (h : classify n k F = some true) :
    RationalJoint n X := by
  unfold classify at h
  cases g : encloseAll n k F with
  | none => rw [g] at h;split at h
            · contradiction
            split at h <;> contradiction
  | some u => exact ⟨u,encloseAll_ok p g⟩

theorem no (c : ∀ j, j≤n → Circle (X j)) (p : Frame n X (effort k) F)
    (h : classify n k F=some false) : EveryMiss n X := by
  unfold classify at h
  split at h
  · contradiction
  split at h
  next w => exact (miss_iff c).mp (covers_ok (effort_pos k) p w)
  contradiction

def EventuallyClass (n : Nat) (X : Vertices) (v : Option Bool) :=
  Eventually (fun k => ∀ F, Frame n X (effort k) F → classify n k F=v)

theorem class_yes (h : Joint n X) : EventuallyClass n X (some true) := by
  obtain ⟨m,p,r⟩ := encloseAll_eventual h
  refine ⟨m,p,?_⟩
  intro k l F f
  rw [classify,r k l F f];rfl

theorem class_no (c : ∀ j, j≤n → Circle (X j)) (h : EveryMiss n X) :
    EventuallyClass n X (some false) := by
  have g := (miss_iff c).mpr h
  obtain ⟨m,p,r⟩ := incoming_tail g
  refine ⟨m,p,?_⟩
  intro k l F f
  have t := covers_iff.mpr (r _ (tri l (leverage (tri p l))) F f)
  cases a : encloseAll n k F with
  | none => rw [classify,a,t];rfl
  | some u => exact False.elim (no_common c g ((joint_iff c).mpr ⟨_,_,_,f,a⟩))

theorem class_boundary (c : ∀ j, j≤n → Circle (X j)) :
    (¬Joint n X ∧ ApproxClosed n X) ↔
      ∀ k F, Frame n X (effort k) F → classify n k F=none := by
  constructor
  · rintro ⟨a,b⟩ k F f
    cases h : classify n k F with
    | none => rfl
    | some z =>
      cases z
      · exact False.elim ((boundary_iff c).mpr b (no c f h))
      exact False.elim (a ((rational_iff c).mpr (yes f h)))
  intro h
  have bad (z : Bool) (p : EventuallyClass n X (some z)) : False := by
    obtain ⟨m,_,r⟩ := p
    obtain ⟨F,t⟩ := sample_all (n+1) X (fun j q => c j (Nat.le_of_lt_succ q)) _
      (ChartOrder.prec (effort_pos m))
    have g : Frame n X (effort m) F := fun i e => t i (Nat.succ_le_succ e)
    have u := r m (refl _) F g
    rw [h m F g] at u;contradiction
  exact ⟨fun e => bad _ (class_yes e),(boundary_iff c).mp fun e => bad _ (class_no c e)⟩

-- Four cardinal directions, no strictly oriented triangle.
def axes : Nat → Vertex
  | 1 => ⟨(0,1),1,positive 0⟩
  | 2 => west
  | 3 => south
  | _ => RealTurn.one

private theorem ax_unit (i : Nat) : UnitVertex (axes i) := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl

def axesSite : Vertices := fun i => embed (axes i)

private def vert (i : Nat) := decide ((axes i).num.1=0)

private theorem colored {j : Nat} (p : Positive (axesSite i) (axesSite j)) :
    vert i≠vert j := by
  have h := (test (ax_unit i) (ax_unit j)).mp p
  have w (t : Nat) : (axes t).num.1=0 ∨ (axes t).num.2=0 := by
    cases t with
    | zero => exact .inr rfl
    | succ t =>
      cases t with
      | zero => exact .inl rfl
      | succ t =>
        cases t with
        | zero => exact .inr rfl
        | succ t =>
          cases t
          · exact .inl rfl
          exact .inr rfl
  intro e
  unfold vert at e
  by_cases f : (axes i).num.1=0
  · rw [decide_eq_true f] at e
    rw [det,f,of_decide_eq_true e.symm,zeroTimes,Int.mul_zero,diag] at h
    exact noLt (refl _) h
  rw [decide_eq_false f] at e
  have z := (w j).resolve_left (fun r => Bool.noConfusion (e.trans (decide_eq_true r)))
  rw [det,z,(w i).resolve_left f,Int.mul_zero,zeroTimes,diag] at h
  exact noLt (refl _) h

theorem no_triangle : ¬∃ w, Obstruction 3 axesSite w := by
  rintro ⟨_,_,x,y,z⟩
  have b (i j l : Bool) (h : i≠j) (g : j≠l) (f : l≠i) : False := by
    cases i <;> cases j <;> cases l <;> first | exact h rfl | exact g rfl | exact f rfl
  exact b _ _ _ (colored x) (colored y) (colored z)

theorem four_miss : EveryMiss 3 axesSite :=
  (covered (fun j _ => RealTurn.embedded (ax_unit j))).mpr
    ⟨1,axes,positive 0,fun j _ => RealTurn.fix (ax_unit j) (ChartOrder.prec (positive 0)),by decide⟩

theorem three_boundary : ¬Joint 2 axesSite ∧ ApproxClosed 2 axesSite := by
  have t (j : Nat) (_ : j≤2) : Circle (axesSite j) := RealTurn.embedded (ax_unit j)
  have l (i : Nat) (e : i≤2) : i=0 ∨ i=1 ∨ i=2 := by
    rcases Nat.eq_or_lt_of_le e with r|r
    · exact .inr (.inr r)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with u|u
    · exact .inr (.inl u)
    exact .inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u))
  constructor
  · rintro ⟨U,u,h⟩
    obtain ⟨k,p,f⟩ := together h
    obtain ⟨V,v⟩ := RealTurn.dense u _ (ChartOrder.prec p)
    have w := f _ (refl _) axes V (fun j _ => RealTurn.fix (ax_unit j) (ChartOrder.prec p)) v
    have a := hit_strict p (w 0 (Nat.zero_le _))
    have b := hit_strict p (w 2 (Nat.le_refl _))
    change 0<V.num.1*0-V.num.2*1 at a
    change 0<V.num.1*0-V.num.2*(-1) at b
    rw [Int.mul_zero,Int.sub_eq_add_neg,comm 0,Int.add_zero] at a
    rw [Int.mul_zero,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm 0,Int.add_zero] at b
    have r := negOrder (weak b)
    rw [Int.neg_zero] at r
    exact noLt r a
  apply (boundary_iff t).mp
  intro e
  obtain ⟨j,r,h⟩ := e _ (t 0 (Nat.zero_le _))
  have z := (test (ax_unit j) (ax_unit 0)).mp h
  rcases l j r with rfl|rfl|rfl
  · exact noLt (refl _) z
  · exact noLt (show (-1:Int)≤0 by decide) z
  exact noLt (refl _) z

#print axioms three_boundary
#eval (classify 1 2 walk,classify 3 2 axes,classify 2 2 axes)

#print axioms yes
#print axioms no
#print axioms class_yes
#print axioms class_no
#print axioms class_boundary
#print axioms no_triangle
#print axioms four_miss
end TurnFlux
