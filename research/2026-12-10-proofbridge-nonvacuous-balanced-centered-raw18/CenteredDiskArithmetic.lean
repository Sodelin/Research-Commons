import Lean
set_option maxHeartbeats 1200000
namespace CenteredDiskArithmetic
def plusReps : List (Int × Int) := [(-483, 279), (-468, 72), (-453, 27), (-438, 294), (-423, -57), (-408, -102), (-354, 324), (-339, -309)]
def minusReps : List (Int × Int) := [(-483, 102), (-468, 57), (-453, 294), (-438, -27), (-423, -72), (-408, 309), (-354, -279), (-339, -324)]
def turns (p : Int × Int) : List (Int × Int) :=
  [p, (-p.2,p.1),(-p.1,-p.2),(p.2,-p.1)]
def plusSites := plusReps.flatMap turns
def minusSites := minusReps.flatMap turns
def insertAsc (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertAsc x ys
def sortAsc : List Int → List Int
  | [] => []
  | x::xs => insertAsc x (sortAsc xs)
def profile (a b : Int) (t : List (Int × Int)) : List Int :=
  sortAsc (t.map fun p => a*p.1+b*p.2)
theorem exactFour :
    profile 1 0 plusSites = profile 1 0 minusSites ∧
    profile 0 1 plusSites = profile 0 1 minusSites ∧
    profile 2 1 plusSites = profile 2 1 minusSites ∧
    profile (-1) 2 plusSites = profile (-1) 2 minusSites := by decide +kernel
theorem insertPerm (x : Int) (xs : List Int) :
    (insertAsc x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertAsc]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortPerm (xs : List Int) : (sortAsc xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x ys ih =>
    exact (insertPerm x (sortAsc ys)).trans (List.Perm.cons x ih)

theorem actualProfilePerm (a b : Int) (h : profile a b plusSites = profile a b minusSites) :
    (plusSites.map fun p => a*p.1+b*p.2).Perm (minusSites.map fun p => a*p.1+b*p.2) := by
  have hp := (sortPerm (plusSites.map fun p => a*p.1+b*p.2)).symm
  change (plusSites.map fun p => a*p.1+b*p.2).Perm (profile a b plusSites) at hp
  rw [h] at hp
  have hm := sortPerm (minusSites.map fun p => a*p.1+b*p.2)
  change (profile a b minusSites).Perm (minusSites.map fun p => a*p.1+b*p.2) at hm
  exact List.Perm.trans hp hm

theorem sitesDistinct : (plusSites ++ minusSites).Nodup := by decide +kernel
def strips (p : Int × Int) : Int × Int :=
  (441*128^2-4*(3*p.1+p.2)^2,441*128^2-4*(p.1-3*p.2)^2)
def strictInside (p : Int × Int) : Bool :=
  let (u,v) := strips p
  decide (0 < u ∧ 0 < v ∧ 1600*128^4 < u*v)
def strictOutside (p : Int × Int) : Bool :=
  let (u,v) := strips p
  decide (u < 0 ∨ v < 0 ∨ u*v < 1600*128^4)
theorem centerSigns :
    plusSites.all strictInside = true ∧ minusSites.all strictOutside = true := by decide +kernel
theorem scoreMargins :
    (300000 : Nat) - 5*56812 = 15940 ∧ 300000-4*56812 = 72752 := by decide
#print axioms exactFour
#print axioms actualProfilePerm
#print axioms sitesDistinct
#print axioms centerSigns
#print axioms scoreMargins
end CenteredDiskArithmetic
