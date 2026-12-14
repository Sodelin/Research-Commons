import Init
import Init.Omega
set_option autoImplicit false

/- Integer signed volume from oriented triangular faces.
   No unscaled volume, interior or simplicity predicate is built into a roster.
   The raw integer is six times signed volume in lattice units. -/
namespace Pyramid63
abbrev Point := Int × Int × Int
abbrev Face := Point × Point × Point
abbrev Edge := Point × Point
def O : Point := (0,0,0)
def diff (a b : Point) : Point := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def det (a b c : Point) : Int :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) + a.2.1*(b.2.2*c.1-b.1*c.2.2) +
  a.2.2*(b.1*c.2.1-b.2.1*c.1)
def cone (o : Point) (f : Face) :=
  det (diff f.1 o) (diff f.2.1 o) (diff f.2.2 o)

theorem cyc (a b c : Point) : det a b c = det b c a := by
  simp only [det,Int.mul_sub,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

theorem reverse (a b c : Point) : det a b c = -det a c b := by
  simp only [det,Int.mul_sub,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

theorem left (a b c d : Point) :
    det (diff a b) c d = det a c d - det b c d := by
  simp only [det,diff,Int.sub_mul]
  omega

theorem translation (o a b c : Point) :
    cone o (a,b,c) = det a b c - (det o a b + det o b c + det o c a) := by
  have rep (x y : Point) : det x y y = 0 := by have := reverse x y y; omega
  change det (diff a o) (diff b o) (diff c o) = _
  rw [left,cyc a,cyc o,left,left,cyc b _ a,cyc o _ a,cyc b _ o,cyc o _ o,
    left,left,left,left,rep,rep,cyc c a b,cyc o a o,rep,←cyc b o o,rep,←cyc o c a,cyc c o b]
  omega

def edges : List Face → List Edge
  | [] => []
  | (a,b,c)::fs => (a,b)::(b,c)::(c,a)::edges fs

def volume6 (o : Point) : List Face → Int
  | [] => 0
  | f::fs => cone o f + volume6 o fs

def moment (o : Point) : List Edge → Int
  | [] => 0
  | (a,b)::es => det o a b + moment o es

theorem drift (o : Point) (fs : List Face) :
    volume6 o fs = volume6 O fs - moment o (edges fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a,b,c⟩ := f
    have base : cone O (a,b,c) = det a b c := by
      simp only [cone,diff,O,Int.sub_zero]
    rw [volume6,volume6,translation,base,ih,edges,moment,moment,moment]
    omega

def Closed (fs : List Face) := (edges fs).Perm ((edges fs).map Prod.swap)

theorem perm_moment (o : Point) {u v : List Edge} (p : u.Perm v) : moment o u = moment o v := by
  induction p with
  | nil => rfl
  | cons e _ ih => obtain ⟨a,b⟩ := e; rw [moment,moment,ih]
  | swap e g l =>
    obtain ⟨a,b⟩ := e
    obtain ⟨c,d⟩ := g
    simp only [moment]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem closed_zero (o : Point) {fs : List Face} (h : Closed fs) : moment o (edges fs) = 0 := by
  have neg (es : List Edge) : moment o (es.map Prod.swap) = -moment o es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨a,b⟩ := e
      simp only [List.map_cons,Prod.swap,moment,ih]
      have := reverse o a b
      omega
  have t := perm_moment o h
  rw [neg] at t
  omega

theorem independent {fs : List Face} (h : Closed fs) (o p : Point) :
    volume6 o fs = volume6 p fs := by
  rw [drift o,drift p,closed_zero o h,closed_zero p h]

def X : Point := (1,0,0)
def Y : Point := (0,1,0)
def Z : Point := (0,0,1)

theorem components (o : Point) (es : List Edge) :
    moment o es = o.1*moment X es + o.2.1*moment Y es + o.2.2*moment Z es := by
  induction es with
  | nil => simp [moment]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [moment,ih,moment,moment,moment]
    simp only [X,Y,Z,det,Int.mul_add,Int.zero_mul,Int.one_mul,Int.add_zero,Int.zero_add]
    omega

-- A weaker, necessary AND sufficient check; not a test for a simple solid.
theorem independent_iff (fs : List Face) :
    (∀ o p, volume6 o fs = volume6 p fs) ↔
    moment X (edges fs) = 0 ∧ moment Y (edges fs) = 0 ∧ moment Z (edges fs) = 0 := by
  constructor
  · intro h
    have z (o : Point) : moment o (edges fs) = 0 := by
      have := drift o fs
      rw [h o O] at this
      omega
    exact ⟨z X,z Y,z Z⟩
  · rintro ⟨x,y,z⟩ o p
    have zero (u : Point) : moment u (edges fs) = 0 := by
      rw [components,x,y,z]; simp
    rw [drift o,drift p,zero,zero]

abbrev Tet := Point × Face
def shell (t : Tet) : List Face :=
  let (d,a,b,c) := t
  [(a,b,c),(d,b,a),(d,c,b),(d,a,c)]

theorem pyramid (o : Point) (t : Tet) :
    volume6 o (shell t) = cone t.1 t.2 := by
  obtain ⟨d,a,b,c⟩ := t
  simp only [shell,volume6,translation]
  have r := reverse d b a
  have s := reverse d c b
  have u := reverse d a c
  have v := reverse o b a
  have w := reverse o c b
  have x := reverse o a c
  have y := reverse o d a
  have z := reverse o d b
  have k := reverse o d c
  omega

def bulk6 : List Tet → Int
  | [] => 0
  | t::ts => cone t.1 t.2 + bulk6 ts

theorem volume_append (o : Point) (fs gs : List Face) :
    volume6 o (fs ++ gs) = volume6 o fs + volume6 o gs := by
  induction fs with
  | nil => simp [volume6]
  | cons f fs ih => rw [List.cons_append,volume6,volume6,ih,Int.add_assoc]

theorem boundary_volume (o : Point) (ts : List Tet) :
    volume6 o (ts.flatMap shell) = bulk6 ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons,volume_append,pyramid,ih,bulk6]

theorem regression (o : Point) : volume6 o (shell (O,X,Y,Z)) = 1 := by
  rw [pyramid]; decide

def flip (f : Face) : Face := (f.1,f.2.2,f.2.1)

theorem perm_volume (o : Point) {u v : List Face} (p : u.Perm v) : volume6 o u = volume6 o v := by
  induction p with
  | nil => rfl
  | cons e _ ih => rw [volume6,volume6,ih]
  | swap e g l => simp only [volume6]; omega
  | trans _ _ ih jh => exact ih.trans jh

-- Interior pairs use the same initial vertex and opposite orientation.
-- Geometry (no overlaps, dissection, consistent signs) is not inferred.
theorem exterior (o : Point) (ts : List Tet) (outside inside : List Face)
    (pairs : (ts.flatMap shell).Perm (outside ++ inside ++ inside.map flip)) :
    volume6 o outside = bulk6 ts := by
  have neg (fs : List Face) : volume6 o (fs.map flip) = -volume6 o fs := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      rw [List.map_cons,volume6,volume6,ih]
      have r : cone o (flip f) = -cone o f := reverse _ _ _
      rw [r,Int.neg_add]
  have h := perm_volume o pairs
  rw [boundary_volume,volume_append,volume_append,neg] at h
  omega

#print axioms translation
#print axioms drift
#print axioms independent
#print axioms independent_iff
#print axioms pyramid
#print axioms boundary_volume
#print axioms exterior
#print axioms regression
end Pyramid63
