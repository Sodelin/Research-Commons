import RationalAnchor
import CutShape
import CutAudit
set_option autoImplicit false
namespace RationalFullCut
open ModulusZone RelationalTail RationalAnchor SignedOrderCore PairArithmetic

private theorem trans {x y z : Value} (p : CutShape.le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  change z.d*(x.v*y.d)≤z.d*(y.v*x.d) at f
  change x.d*(y.v*z.d)<x.d*(z.v*y.d) at g
  rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,
    switch z.d y.v,timesComm z.d x.d,switch y.v x.d] at f
  rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at g
  exact ltUnscale y.pos (weakStrict f g)

private theorem middle {p q : Value} (h : lt p q) :
    lt p (mid p q) ∧ lt (mid p q) q := by
  have d : 1≤q.v*p.d-p.v*q.d := (SignedOrderCore.gap _ _).mp h
  have c : Sep (p.d*q.d) p q := by
    have j := scale (mulPos p.pos q.pos) d
    rwa [Int.mul_one] at j
  have s := halve c
  have k := mulPos (positive 1) (mulPos p.pos q.pos)
  exact ⟨RelationalTail.pos k s.1,RelationalTail.pos k s.2⟩

theorem from_anchor {F : Family} {q : Value} (a : At F q) : CutShape.IsCut F := by
  have core : CutAudit.Core (Lower F) (Upper F) := by
    constructor
    · intro p l u
      exact SignedOrderCore.noLt (weak ((a p).1.mp l)) ((a p).2.mp u)
    · intro p r h
      by_cases e : p.v*q.d < q.v*p.d
      · exact .inl ((a p).1.mpr e)
      · exact .inr ((a r).2.mpr (trans (order e) h))
    · intro p l
      have m := middle ((a p).1.mp l)
      exact ⟨_,m.1,(a _).1.mpr m.2⟩
    · intro p u
      have m := middle ((a p).2.mp u)
      exact ⟨_,m.2,(a _).2.mpr m.1⟩
  have step (x : Int) : x<x+1 := by
    apply (SignedOrderCore.gap _ _).mpr
    change 0<(x+1)-x
    rw [comm x 1,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact positive 0
  have p : lt (⟨q.v-1,q.d,q.pos⟩ : Value) q := by
    have h := step (q.v-1)
    rw [Int.sub_eq_add_neg,asc,comm (-1),inverse,Int.add_zero] at h
    have z := ltScale q.pos h
    rwa [timesComm q.d (q.v + -1),timesComm q.d q.v] at z
  have r : lt q (⟨q.v+1,q.d,q.pos⟩ : Value) := by
    have z := ltScale q.pos (step q.v)
    rwa [timesComm q.d q.v,timesComm q.d (q.v+1)] at z
  exact ⟨⟨_,(a _).1.mpr p⟩,⟨_,(a _).2.mpr r⟩,fun _ _ => CutAudit.down core,
    fun _ _ => CutAudit.up core,core.left,core.right,
    fun _ _ => CutAudit.separated core,core.locate⟩

theorem affine (s t : Int) {a b : Value} (ab : a.v*b.d≤b.v*a.d) :
    CutShape.IsCut (WindowAddition.window (AffineGraph.graph s t) a b) :=
  from_anchor (fun p => affine_strict s t ab p)

#print axioms from_anchor
#print axioms affine
end RationalFullCut
