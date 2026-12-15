import SpikeEnds
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair

theorem thin_join (hk : 0<k) (a : Fine (2*k) T X) (b : Fine (2*k) X Y) : Fine k T Y := by
  obtain ⟨p,t,l,r,e⟩ := a
  obtain ⟨u,q,g,h,s⟩ := b
  refine ⟨p,q,l,h,?_⟩
  intro gap
  exact s ((RelationalTail.split gap u).resolve_left
    (fun f => e (CutMesh.right (mulPos (positive 1) hk) (weak (CutAudit.separated X.core g r)) f)))

theorem reflex (X : Point) (hk : 0<k) : Fine k X X :=
  let ⟨_,p,q,l,r,e,_⟩ := ClosureTag.exists_estimate X hk
  ⟨p,q,l,r,e⟩

-- Exact endpoint availability is NOT imposed on the auxiliary mesh.
-- Choose one strictly interior eligible node per cell. Bridge to it
-- from the last selected node, retaining a half-cell of slack at exit.
theorem thread (hk : 0<k) (h : Mesh F (2*k) X Y S) (s : Rich F X Y)
    (a : F T A) (tx : ∀ p, X.U p → T.U p) (f : Fine (2*k) T X) :
    ∃ V B L R, F V B ∧ less V Y ∧ Fine (2*k) V Y ∧ Ends F k T V L R := by
  induction h generalizing T A with
  | @leaf X Y Z W o m _ _ =>
    obtain ⟨q,xq,yq⟩ := o
    obtain ⟨p,pq,xp⟩ := X.core.right q xq
    obtain ⟨V,B,vp,vq,b⟩ := s p q xp pq yq
    have tv : less T V := ⟨p,tx _ xp,vp⟩
    have xv : less X V := ⟨p,xp,vp⟩
    have vy : less V Y := ⟨q,vq,yq⟩
    obtain ⟨l,r,u,w,e⟩ := m
    exact ⟨V,B,_,_,b,vy,⟨l,r,to_left xv u,w,e⟩,
      .leaf tv (thin_join hk f ⟨l,r,u,to_right vy w,e⟩) a b⟩
  | join l r i j =>
    obtain ⟨V,B,L,R,b,o,d,p⟩ := i (s.left (ordered r)) a tx f
    obtain ⟨U,C,_,_,c,t,e,q⟩ := j (s.right (ordered l)) b (fun _ u => to_right o u) d
    exact ⟨U,C,_,_,c,t,e,.join p q⟩

theorem build (s : Rich F X Y) (o : less X Y) (x : F X A) (y : F Y B) (hk : 0<k) :
    ∃ L R, Ends F k X Y L R := by
  have d := mulPos (positive 1) hk
  obtain ⟨n,w⟩ := oneRep d
  change 2*k = stage n at w
  obtain ⟨v,t⟩ := (available.mpr ⟨o,s⟩) n
  obtain ⟨_,g,_⟩ := at_stage t
  rw [←w] at g
  obtain ⟨V,D,_,_,f,r,e,h⟩ := thread hk g s x (fun _ i => i) (reflex X d)
  exact ⟨_,_,.join h (.leaf r (thin_join hk e (reflex Y d)) f y)⟩

-- From the independently priced finite bills to strict rational bounds
-- on the actual arbitrary-partition integral.
theorem enclose (h : Ends F (stage n) X Y L R) (g : WeakRise F X Y)
    (s : Rich F X Y) (b : Boxed F X Y l u) (hk : 0<k)
    (short : Four k*delta u l < (u.d*l.d)*stage n) :
    ∃ p q, Lower L p ∧ Upper R q ∧ Lower (ordinary F X Y) p ∧
      Upper (ordinary F X Y) q ∧ ¬Sep k p q := by
  have d := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨a,c⟩ := h.sandwich g s
  obtain ⟨_,_,f,_,⟨i,r⟩,_⟩ := straddle a.lo d
  obtain ⟨_,_,_,e,_,⟨j,t⟩⟩ := straddle c.hi d
  refine ⟨_,_,f,e,RelationalTail.lower_transfer a.lo.1 a.bound f,Dom.upper c e,?_⟩
  intro gap
  obtain ⟨p,q,z,w,v⟩ := (once_at g b d short).receipts.osc _ _ (h.wedge g) (i+j)
  exact v (shift_gap hk gap (r p (lower_cutoff (Nat.le_add_right _ _) z))
    (t q (lower_cutoff (Nat.le_add_left _ _) w)))

theorem approximate (g : WeakRise F X Y) (o : less X Y) (s : Rich F X Y)
    (x : F X A) (y : F Y B) (hk : 0<k) :
    ∃ n L R p q, Ends F (stage n) X Y L R ∧ Lower L p ∧ Upper R q ∧
      Lower (ordinary F X Y) p ∧ Upper (ordinary F X Y) q ∧ ¬Sep k p q := by
  obtain ⟨l,u,b⟩ := brackets g o x y
  let n := (Four k*delta u l).toNat
  have w := rightScale (positive n) (show (1:Int) ≤ u.d*l.d from mulPos u.pos l.pos)
  rw [Int.one_mul] at w
  obtain ⟨L,R,h⟩ := build s o x y (positive n)
  obtain ⟨p,q,f⟩ := enclose h g s b hk (tri (next _) w)
  exact ⟨n,L,R,p,q,h,f⟩

-- Every strict integral test is already detected by one finite
-- endpoint sum. The witnessing partition may depend on the test.
theorem strict_tests (g : WeakRise F X Y) (o : less X Y) (s : Rich F X Y)
    (x : F X A) (y : F Y B) (v : Value) :
    (Lower (ordinary F X Y) v ↔ ∃ n L R, Ends F (stage n) X Y L R ∧ Lower L v) ∧
    (Upper (ordinary F X Y) v ↔ ∃ n L R, Ends F (stage n) X Y L R ∧ Upper R v) := by
  have w := (available.mpr ⟨o,s⟩)
  constructor
  · constructor
    · rintro ⟨k,hk,i,f⟩
      obtain ⟨n,L,R,p,q,t,l,_,_,⟨j,hj,m,r⟩,d⟩ := approximate g o s x y hk
      obtain ⟨z,u⟩ := w (i+m)
      have e := CutMesh.right hk (weak (RelationalTail.pos hj
        (r z (lower_cutoff (Nat.le_add_left _ _) u)))) (f z (lower_cutoff (Nat.le_add_right _ _) u))
      have b := (t.sandwich g s).1.lo
      exact ⟨n,L,R,t,CutAudit.down (CutHost.value (CleanCut.cut b.1 b.2)).core
        (order (fun a => d (CutMesh.left hk (weak a) e))) l⟩
    rintro ⟨_,_,_,t,h⟩
    have f := (t.sandwich g s).1
    exact RelationalTail.lower_transfer f.lo.1 f.bound h
  constructor
  · rintro ⟨k,hk,i,f⟩
    obtain ⟨n,L,R,p,q,t,_,r,⟨j,hj,m,l⟩,_,d⟩ := approximate g o s x y hk
    obtain ⟨z,u⟩ := w (i+m)
    have e := CutMesh.left hk (weak (RelationalTail.pos hj
      (l z (lower_cutoff (Nat.le_add_left _ _) u)))) (f z (lower_cutoff (Nat.le_add_right _ _) u))
    have b := (t.sandwich g s).2.hi
    exact ⟨n,L,R,t,CutAudit.up (CutHost.value (CleanCut.cut b.1 b.2)).core
      (order (fun a => d (CutMesh.right hk (weak a) e))) r⟩
  rintro ⟨_,_,_,t,h⟩
  exact Dom.upper (t.sandwich g s).2 h

#print axioms strict_tests
#print axioms thin_join
#print axioms reflex
#print axioms thread
#print axioms build
#print axioms enclose
#print axioms approximate
end Stair
end Twin
end Spike.Stack
