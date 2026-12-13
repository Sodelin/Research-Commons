import Init

namespace ExactMesh

def span : List Nat → Nat
  | [] => 0
  | h::hs => h + span hs

def area2 : Nat → List Nat → Nat
  | _, [] => 0
  | x, h::hs => 2*x*h + area2 (x+h) hs

def defect : List Nat → Nat
  | [] => 0
  | h::hs => h*h + defect hs

theorem exact_square_telescoping (x : Nat) (hs : List Nat) :
    (x+span hs)*(x+span hs) = x*x + area2 x hs + defect hs := by
  induction hs generalizing x with
  | nil => simp [span,area2,defect]
  | cons h hs ih =>
    simp only [span,area2,defect]
    rw [← Nat.add_assoc, ih (x+h)]
    rw [Nat.add_mul, Nat.mul_add x, Nat.mul_add h, Nat.two_mul, Nat.add_mul]
    rw [Nat.mul_comm h x]
    omega

theorem defect_le (H : Nat) (hs : List Nat) (cap : ∀ h, h ∈ hs → h ≤ H) :
    defect hs ≤ H*span hs := by
  induction hs with
  | nil => simp [span,defect]
  | cons h hs ih =>
    simp only [span,defect,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right h (cap h (by simp)))
      (ih (fun k hk => cap k (by simp [hk])))

theorem from_zero (N H : Nat) (hs : List Nat) (total : span hs = N)
    (cap : ∀ h, h ∈ hs → h ≤ H) :
    area2 0 hs ≤ N*N ∧ N*N ≤ area2 0 hs + H*N := by
  have eq := exact_square_telescoping 0 hs
  simp only [total,Nat.zero_add,Nat.zero_mul] at eq
  have hb := defect_le H hs cap
  rw [total] at hb
  constructor
  · rw [eq]
    exact Nat.le_add_right _ _
  · rw [eq]
    exact Nat.add_le_add_left hb _

end ExactMesh

#print axioms ExactMesh.exact_square_telescoping
#print axioms ExactMesh.defect_le
#print axioms ExactMesh.from_zero

namespace ExactMesh.Compression

open ExactMesh

structure Summary where
  width : Nat
  squares : Nat

def summary (hs : List Nat) : Summary := ⟨span hs, defect hs⟩
def empty : Summary := ⟨0,0⟩
def splice (a b : Summary) : Summary := ⟨a.width+b.width, a.squares+b.squares⟩

theorem splice_assoc (a b c : Summary) :
    splice (splice a b) c = splice a (splice b c) := by
  cases a; cases b; cases c
  simp [splice,Nat.add_assoc]

theorem splice_comm (a b : Summary) : splice a b = splice b a := by
  cases a; cases b
  simp [splice,Nat.add_comm]

theorem empty_splice (a : Summary) : splice empty a = a := by
  cases a
  simp [splice,empty]

theorem splice_empty (a : Summary) : splice a empty = a := by
  cases a
  simp [splice,empty]

theorem span_append (u v : List Nat) : span (u++v)=span u+span v := by
  induction u with
  | nil => simp [span]
  | cons h u ih => simp [span,ih,Nat.add_assoc]

theorem defect_append (u v : List Nat) : defect (u++v)=defect u+defect v := by
  induction u with
  | nil => simp [defect]
  | cons h u ih => simp [defect,ih,Nat.add_assoc]

theorem summary_append (u v : List Nat) : summary (u++v)=splice (summary u) (summary v) := by
  simp [summary,splice,span_append,defect_append]

theorem area_append (x : Nat) (u v : List Nat) :
    area2 x (u++v)=area2 x u+area2 (x+span u) v := by
  induction u generalizing x with
  | nil => simp [span,area2]
  | cons h u ih =>
    change 2*x*h+area2 (x+h) (u++v) =
      (2*x*h+area2 (x+h) u)+area2 (x+(h+span u)) v
    rw [ih (x+h),Nat.add_assoc x h]
    omega

theorem shifted_area (x y : Nat) (hs : List Nat) :
    area2 (x+y) hs = area2 x hs+2*y*span hs := by
  induction hs generalizing x y with
  | nil => simp [span,area2]
  | cons h hs ih =>
    change 2*(x+y)*h+area2 (x+y+h) hs=
      (2*x*h+area2 (x+h) hs)+2*y*(h+span hs)
    have E : x+y+h=x+h+y := by omega
    rw [E,ih (x+h) y]
    simp only [Nat.mul_add,Nat.add_mul]
    omega

def endAt (x : Nat) (s : Summary) : Nat := x+s.width
def readArea (x : Nat) (s : Summary) : Nat := (x+s.width)*(x+s.width)-x*x-s.squares

theorem read_exact (x : Nat) (hs : List Nat) : readArea x (summary hs)=area2 x hs := by
  change (x+span hs)*(x+span hs)-x*x-defect hs = area2 x hs
  have E := exact_square_telescoping x hs
  omega

theorem pair_complete (u v : List Nat) :
    summary u = summary v ↔ area2 0 u=area2 0 v ∧ area2 1 u=area2 1 v := by
  constructor
  · intro H
    exact ⟨by rw [← read_exact 0 u,← read_exact 0 v,H],
      by rw [← read_exact 1 u,← read_exact 1 v,H]⟩
  · rintro ⟨H0,H1⟩
    have sU := shifted_area 0 1 u
    have sV := shifted_area 0 1 v
    simp only [Nat.zero_add,Nat.mul_one] at sU sV
    have E : span u=span v := by omega
    have tU := exact_square_telescoping 0 u
    have tV := exact_square_telescoping 0 v
    simp only [Nat.zero_add,Nat.zero_mul] at tU tV
    rw [E] at tU
    have D : defect u=defect v := by omega
    simp [summary,E,D]

theorem all_starts (u v : List Nat) :
    summary u = summary v ↔ ∀ x, area2 x u=area2 x v := by
  constructor
  · intro H x
    rw [← read_exact x u,← read_exact x v,H]
  · intro H
    exact (pair_complete u v).mpr ⟨H 0,H 1⟩

theorem contextual_at_zero (u v : List Nat) :
    summary u = summary v ↔ ∀ pre post, area2 0 (pre++u++post)=area2 0 (pre++v++post) := by
  constructor
  · intro H pre post
    apply (all_starts _ _).mp
    rw [summary_append,summary_append,summary_append,summary_append,H]
  · intro H
    have H0 := H [] []
    have H1 := H [1] []
    simp only [List.nil_append,List.append_nil] at H0
    simp only [List.append_nil,List.cons_append,List.nil_append,area2,Nat.mul_zero,Nat.zero_mul,
      Nat.zero_add] at H1
    exact (pair_complete u v).mpr ⟨H0,H1⟩

/-- Every sufficient statistic for all area queries refines this pair. -/
theorem every_adequate_refines {R : Type} (encode : List Nat → R) (decode : R → Nat → Nat)
    (correct : ∀ hs x, decode (encode hs) x=area2 x hs)
    (u v : List Nat) (h : encode u=encode v) :
    summary u=summary v := by
  apply (all_starts u v).mpr
  intro x
  rw [← correct u x,← correct v x,h]

theorem one_start_loses {x : Nat} (hx : 0<x) :
    area2 x [x+2]=area2 x [x,1] ∧
    summary [x+2]≠summary [x,1] ∧
    (∀ h ∈ [x+2,x,1], 0<h) := by
  constructor
  · simp only [area2,Nat.add_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul]
    omega
  constructor
  · intro E
    have e := congrArg Summary.width E
    simp [summary,span] at e
  · intro h hh
    simp at hh
    rcases hh with H | H | H <;> omega

theorem zero_start_loses : area2 0 [1]=area2 0 [2] ∧ summary [1]≠summary [2] := by
  constructor
  · rfl
  · intro h
    have e := congrArg Summary.width h
    change 1=2 at e
    cases e

theorem split_once (x a b : Nat) (pre post : List Nat) :
    span (pre++[a+b]++post)=span (pre++[a,b]++post) ∧
    defect (pre++[a+b]++post)=defect (pre++[a,b]++post)+2*a*b ∧
    area2 x (pre++[a,b]++post)=area2 x (pre++[a+b]++post)+2*a*b := by
  have S : span (pre++[a+b]++post)=span (pre++[a,b]++post) := by
    simp [span_append,span,Nat.add_assoc]
  have D : defect (pre++[a+b]++post)=defect (pre++[a,b]++post)+2*a*b := by
    simp only [defect_append,defect,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.two_mul]
    rw [Nat.mul_comm b a]
    omega
  refine ⟨S,D,?_⟩
  have A := exact_square_telescoping x (pre++[a+b]++post)
  have B := exact_square_telescoping x (pre++[a,b]++post)
  rw [S,D] at A
  omega

theorem same_summary_different_cap :
    summary [1,1,1,3]=summary [2,2,2] ∧
    (∀ h ∈ [2,2,2], h≤2) ∧ ¬(∀ h ∈ [1,1,1,3], h≤2) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h hmem
    simp at hmem
    omega
  · intro H
    exact (by decide : ¬ 3≤2) (H 3 (by simp))

#print axioms splice_assoc
#print axioms summary_append
#print axioms area_append
#print axioms shifted_area
#print axioms read_exact
#print axioms pair_complete
#print axioms contextual_at_zero
#print axioms every_adequate_refines
#print axioms one_start_loses
#print axioms split_once
#print axioms same_summary_different_cap

end ExactMesh.Compression

namespace ExactMesh.Compression
open ExactMesh

def maxWidth : List Nat → Nat
  | [] => 0
  | h::hs => max h (maxWidth hs)

theorem cap_iff {hs : List Nat} {H : Nat} :
    maxWidth hs≤H ↔ ∀ h ∈ hs, h≤H := by
  induction hs with
  | nil => simp [maxWidth]
  | cons h hs ih => simp only [maxWidth,Nat.max_le, List.forall_mem_cons,ih]

theorem max_width_append (u v : List Nat) :
    maxWidth (u++v)=max (maxWidth u) (maxWidth v) := by
  induction u with
  | nil => simp [maxWidth]
  | cons h u ih => simp [maxWidth,ih,Nat.max_assoc]

/-- Exact area tolerance is readable from the pair; a maximum-width premise is separate. -/
theorem tolerance_exact (x e : Nat) (hs : List Nat) :
    (x+span hs)*(x+span hs)-x*x ≤ area2 x hs+e ↔ (summary hs).squares ≤ e := by
  change (x+span hs)*(x+span hs)-x*x ≤ area2 x hs+e ↔ defect hs ≤ e
  have E := exact_square_telescoping x hs
  constructor <;> intro h <;> omega

theorem tol_does_not_imply_cap :
    (0+span [1,1,1,3])*(0+span [1,1,1,3])-0*0 ≤
      area2 0 [1,1,1,3]+2*span [1,1,1,3] ∧
      ¬ maxWidth [1,1,1,3] ≤ 2 ∧ maxWidth [2,2,2] ≤ 2 := by decide

#print axioms max_width_append
#print axioms tolerance_exact
#print axioms tol_does_not_imply_cap
end ExactMesh.Compression

namespace ExactMesh.QuadraticCompression

open ExactMesh ExactMesh.Compression

def quad : Nat → List Nat → Nat
  | _, [] => 0
  | x, h::hs => x*x*h+quad (x+h) hs

structure QSummary where
  width : Nat
  first2 : Nat
  second : Nat

def qsummary (hs : List Nat) : QSummary := ⟨span hs,area2 0 hs,quad 0 hs⟩

def qsplice (a b : QSummary) : QSummary :=
  ⟨a.width+b.width, a.first2+b.first2+2*a.width*b.width,
    a.second+b.second+a.width*a.width*b.width+a.width*b.first2⟩

def qread (x : Nat) (s : QSummary) : Nat := x*x*s.width+x*s.first2+s.second

theorem qread_exact (x : Nat) (hs : List Nat) : qread x (qsummary hs) = quad x hs := by
  induction hs generalizing x with
  | nil => simp [qread,qsummary,span,area2,quad]
  | cons h hs ih =>
    simp only [qread,qsummary,area2,quad,span,Nat.zero_mul,Nat.zero_add]
    have H1 := ih h
    have H2 := ih (x+h)
    simp only [qread,qsummary] at H1 H2
    rw [← H1,← H2]
    have E := shifted_area 0 h hs
    simp only [Nat.zero_add] at E
    rw [E]
    simp only [Nat.two_mul,Nat.mul_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    omega

theorem qsplice_assoc (a b c : QSummary) :
    qsplice (qsplice a b) c = qsplice a (qsplice b c) := by
  cases a; cases b; cases c
  simp only [qsplice, QSummary.mk.injEq, Nat.two_mul,Nat.mul_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  exact ⟨by omega, by omega, by omega⟩

theorem quad_append (x : Nat) (u v : List Nat) :
    quad x (u++v)=quad x u+quad (x+span u) v := by
  induction u generalizing x with
  | nil => simp [quad,span]
  | cons h u ih =>
    change x*x*h+quad (x+h) (u++v) =
      (x*x*h+quad (x+h) u)+quad (x+(h+span u)) v
    rw [ih (x+h),Nat.add_assoc x h]
    omega

theorem qsummary_append (u v : List Nat) :
    qsummary (u++v)=qsplice (qsummary u) (qsummary v) := by
  unfold qsummary qsplice
  rw [span_append,area_append,quad_append]
  simp only [Nat.zero_add]
  have S := shifted_area 0 (span u) v
  simp only [Nat.zero_add] at S
  rw [S,← qread_exact (span u) v]
  simp only [Nat.zero_add,qread,qsummary]
  have E : quad 0 u+(span u*span u*span v+span u*area2 0 v+quad 0 v)=
           quad 0 u+quad 0 v+span u*span u*span v+span u*area2 0 v := by omega
  rw [E,Nat.add_assoc (area2 0 u)]

theorem three_queries_complete (u v : List Nat) :
    qsummary u=qsummary v ↔ quad 0 u=quad 0 v ∧ quad 1 u=quad 1 v ∧ quad 2 u=quad 2 v := by
  constructor
  · intro E
    refine ⟨?_,?_,?_⟩ <;> rw [← qread_exact _ u,← qread_exact _ v,E]
  · rintro ⟨z,o,t⟩
    rw [← qread_exact 0 u,← qread_exact 0 v] at z
    rw [← qread_exact 1 u,← qread_exact 1 v] at o
    rw [← qread_exact 2 u,← qread_exact 2 v] at t
    simp only [qread,qsummary,Nat.zero_mul,Nat.zero_add,Nat.one_mul] at z o t
    change 4*span u + 2*area2 0 u + quad 0 u = 4*span v + 2*area2 0 v + quad 0 v at t
    have hs : span u=span v := by omega
    have hf : area2 0 u=area2 0 v := by omega
    simp [qsummary,hs,hf,z]

theorem old_pair_not_enough : summary [1,2]=summary [2,1] ∧
    quad 0 [1,2]=2 ∧ quad 0 [2,1]=4 := ⟨rfl,rfl,rfl⟩

#print axioms qread_exact
#print axioms qsplice_assoc
#print axioms qsummary_append
#print axioms three_queries_complete
#print axioms old_pair_not_enough

end ExactMesh.QuadraticCompression
