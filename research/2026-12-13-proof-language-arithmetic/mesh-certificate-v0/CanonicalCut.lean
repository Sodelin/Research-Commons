import CutMesh
import CleanCut
import NamedGraph
set_option autoImplicit false
namespace CanonicalCut
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Late Sep)
open SignedOrderCore PairArithmetic
open CutAudit (Core lt)
variable {L U : Value → Prop} {x y a b : Value} {X : Family}

-- Only the forward, strict cut tests are needed; no rate or Cauchy proof.
theorem consistent (c : Core L U) (l : L a) (u : U b)
    (f : ∀ x, L x → Lower X x) (g : ∀ x, U x → Upper X x) : Cauchy X := by
  intro k hk
  obtain ⟨p,q,lp,uq,narrow⟩ := CutMesh.narrow c l u hk
  obtain ⟨i,hi,n,h⟩ := f _ lp
  obtain ⟨j,hj,m,r⟩ := g _ uq
  refine ⟨n+m,?_⟩
  intro x y t s bad
  have py := RelationalTail.pos hi (h y (RelationalTail.lower_cutoff (Nat.le_add_right _ _) s))
  have xq := RelationalTail.pos hj (r x (RelationalTail.lower_cutoff (Nat.le_add_left _ _) t))
  exact narrow (CutMesh.left hk (weak py) (CutMesh.right hk (weak xq) bad))

theorem exactness (c : Core L U) (l : L a) (u : U b) (sx : Supply X)
    (f : ∀ x, L x → Lower X x) (g : ∀ x, U x → Upper X x) :
    ∀ x, (Lower X x ↔ L x) ∧ (Upper X x ↔ U x) := by
  have cx := consistent c l u f g
  intro x
  refine ⟨⟨?_,f x⟩,⟨?_,g x⟩⟩
  · intro t
    obtain ⟨y,h,z⟩ := CleanCut.roundedL sx cx t
    exact (c.locate x y h).resolve_right (fun r => RelationalTail.disjoint sx z (g _ r))
  intro t
  obtain ⟨y,h,z⟩ := CleanCut.roundedU sx cx t
  exact (c.locate y x h).resolve_left (fun r => RelationalTail.disjoint sx (f _ r) z)

-- Keep all rational lower approximants with a sufficiently close upper.
def name (L U : Value → Prop) : Family :=
  fun n x => L x ∧ ∃ y, U y ∧ ¬Sep (Int.ofNat n+1) x y

theorem supply (c : Core L U) (l : L a) (u : U b) : Supply (name L U) := by
  intro n
  obtain ⟨p,q,lp,uq,t⟩ := CutMesh.narrow c l u (positive n)
  exact ⟨p,n,Nat.le_refl n,lp,q,uq,t⟩

private theorem separate (h : lt x y) : Sep (x.d*y.d) x y := by
  have t := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at t
  exact t

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem lower (c : Core L U) (x : Value) (l : L x) : Lower (name L U) x := by
  obtain ⟨y,xy,ly⟩ := c.left _ l
  obtain ⟨z,yz,lz⟩ := c.left _ ly
  have hk := mulPos y.pos z.pos
  obtain ⟨n,e⟩ := oneRep hk
  refine ⟨_,mulPos x.pos y.pos,n,?_⟩
  rintro p ⟨i,ni,_,q,uq,h⟩
  apply CutMesh.right (mulPos x.pos y.pos) _ (separate xy)
  apply order
  intro py
  have bad := CutMesh.left hk (weak py) (CutMesh.right hk (weak (CutAudit.separated c lz uq)) (separate yz))
  have t : y.d*z.d≤Int.ofNat i+1 := by rw [e];exact castLe (Nat.succ_le_succ ni)
  exact h (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) t))

theorem upper (c : Core L U) (x : Value) (u : U x) : Upper (name L U) x := by
  obtain ⟨y,yx,uy⟩ := c.right _ u
  refine ⟨_,mulPos y.pos x.pos,0,?_⟩
  rintro p ⟨_,_,lp,_⟩
  exact CutMesh.left (mulPos y.pos x.pos) (weak (CutAudit.separated c lp uy)) (separate yx)

theorem realize (c : Core L U) (l : L a) (u : U b) :
    Supply (name L U) ∧ Cauchy (name L U) ∧
    ∀ x, (Lower (name L U) x ↔ L x) ∧ (Upper (name L U) x ↔ U x) :=
  ⟨supply c l u,consistent c l u (lower c) (upper c),
   exactness c l u (supply c l u) (lower c) (upper c)⟩

theorem agree (c : Core L U) (l : L a) (u : U b) (sx : Supply X)
    (f : ∀ x, L x → Lower X x) (g : ∀ x, U x → Upper X x) :
    NamedGraph.Agree X (name L U) := by
  obtain ⟨s,h,e⟩ := realize c l u
  exact (RelationalTail.same_iff sx s (consistent c l u f g) h).mpr
    (fun r => (exactness c l u sx f g r).1.trans (e r).1.symm)

#print axioms agree
#print axioms consistent
#print axioms exactness
#print axioms supply
#print axioms lower
#print axioms upper
#print axioms realize
end CanonicalCut
