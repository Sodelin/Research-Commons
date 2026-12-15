import SignedSecantComposition1805
set_option autoImplicit false
namespace SignedChartComposition
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open CutHost (Point less)
open ClosureTag (Inside)
open RelationalTail (Sep)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
abbrev Up := CofinalChart.Chart
abbrev Down := DecreasingCofinalChart.Chart

def inc_after_dec {f g : Value→Value} {a b : Value}
    (F : Down f a b) (G : Up g (f b) (f a)) : Down (fun x=>g (f x)) a b := by
  have fit (x y : Value) (ax : le a x) (p : le x y) (yb : le y b) :
      le (f b) (f y) ∧ le (f x) (f a) := ⟨F.weak_order y b (transV ax p) yb (refl _),F.weak_order a x (refl _) ax (transV p yb)⟩
  refine ⟨F.ordered, ?_, ?_, ?_, ?_⟩
  · intro x y ax p yb
    obtain ⟨l,r⟩ := fit x y ax p yb
    exact G.weak_order (f y) (f x) l (F.weak_order x y ax p yb) r
  · intro x y ax p yb
    obtain ⟨l,r⟩ := fit x y ax (weak p) yb
    exact G.strict_order (f y) (f x) l (F.strict_order x y ax p yb) r
  · intro j hj
    obtain ⟨k,hk,K⟩ := G.forward_modulus j hj
    obtain ⟨i,hi,I⟩ := F.forward_modulus k hk
    refine ⟨i,hi,fun x y ax p yb s=>?_⟩
    obtain ⟨l,r⟩ := fit x y ax (weak p) yb
    exact I x y ax p yb (K (f y) (f x) l (F.strict_order x y ax p yb) r s)
  · intro j hj
    obtain ⟨k,hk,K⟩ := F.inverse_modulus j hj
    obtain ⟨i,hi,I⟩ := G.inverse_modulus k hk
    refine ⟨i,hi,fun x y ax yb s=>?_⟩
    obtain ⟨l,r⟩ := fit x y ax (weak (RelationalTail.pos hj s)) yb
    exact I (f y) (f x) l r (K x y ax yb s)

def dec_after_inc {f g : Value→Value} {a b : Value}
    (F : Up f a b) (G : Down g (f a) (f b)) : Down (fun x=>g (f x)) a b := by
  have fit (x y : Value) (ax : le a x) (p : le x y) (yb : le y b) :
      le (f a) (f x) ∧ le (f y) (f b) := ⟨F.weak_order a x (refl _) ax (transV p yb),F.weak_order y b (transV ax p) yb (refl _)⟩
  refine ⟨F.ordered, ?_, ?_, ?_, ?_⟩
  · intro x y ax p yb
    obtain ⟨l,r⟩ := fit x y ax p yb
    exact G.weak_order (f x) (f y) l (F.weak_order x y ax p yb) r
  · intro x y ax p yb
    obtain ⟨l,r⟩ := fit x y ax (weak p) yb
    exact G.strict_order (f x) (f y) l (F.strict_order x y ax p yb) r
  · intro j hj
    obtain ⟨k,hk,K⟩ := G.forward_modulus j hj
    obtain ⟨i,hi,I⟩ := F.forward_modulus k hk
    refine ⟨i,hi,fun x y ax p yb s=>?_⟩
    obtain ⟨l,r⟩ := fit x y ax (weak p) yb
    exact I x y ax p yb (K (f x) (f y) l (F.strict_order x y ax p yb) r s)
  · intro j hj
    obtain ⟨k,hk,K⟩ := F.inverse_modulus j hj
    obtain ⟨i,hi,I⟩ := G.inverse_modulus k hk
    refine ⟨i,hi,fun x y ax yb s=>?_⟩
    obtain ⟨l,r⟩ := fit x y ax (weak (RelationalTail.pos hj s)) yb
    exact I (f x) (f y) l r (K x y ax yb s)

def dec_after_dec {f g : Value→Value} {a b : Value}
    (F : Down f a b) (G : Down g (f b) (f a)) : Up (fun x=>g (f x)) a b := by
  have fit (x y : Value) (ax : le a x) (p : le x y) (yb : le y b) :
      le (f b) (f y) ∧ le (f x) (f a) := ⟨F.weak_order y b (transV ax p) yb (refl _),F.weak_order a x (refl _) ax (transV p yb)⟩
  refine ⟨F.ordered, ?_, ?_, ?_, ?_⟩
  · intro x y ax p yb
    obtain ⟨l,r⟩ := fit x y ax p yb
    exact G.weak_order (f y) (f x) l (F.weak_order x y ax p yb) r
  · intro x y ax p yb
    obtain ⟨l,r⟩ := fit x y ax (weak p) yb
    exact G.strict_order (f y) (f x) l (F.strict_order x y ax p yb) r
  · intro j hj
    obtain ⟨k,hk,K⟩ := G.forward_modulus j hj
    obtain ⟨i,hi,I⟩ := F.forward_modulus k hk
    refine ⟨i,hi,fun x y ax p yb s=>?_⟩
    obtain ⟨l,r⟩ := fit x y ax (weak p) yb
    exact I x y ax p yb (K (f y) (f x) l (F.strict_order x y ax p yb) r s)
  · intro j hj
    obtain ⟨k,hk,K⟩ := F.inverse_modulus j hj
    obtain ⟨i,hi,I⟩ := G.inverse_modulus k hk
    refine ⟨i,hi,fun x y ax yb s=>?_⟩
    obtain ⟨l,r⟩ := fit x y ax (weak (RelationalTail.pos hj s)) yb
    exact I (f y) (f x) l r (K x y ax yb s)


theorem inc_after_dec_order {f g : Value→Value} {a b : Value}
    (F : Down f a b) (G : Up g (f b) (f a))
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    less (DecreasingCofinalChart.forward (inc_after_dec F G) Y y) (DecreasingCofinalChart.forward (inc_after_dec F G) X x) ↔ less X Y :=
  DecreasingCofinalChart.forward_order (inc_after_dec F G) x y

theorem dec_after_dec_order {f g : Value→Value} {a b : Value}
    (F : Down f a b) (G : Down g (f b) (f a))
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    less (CofinalChart.forward (dec_after_dec F G) X x) (CofinalChart.forward (dec_after_dec F G) Y y) ↔ less X Y :=
  (CofinalChartOrder.exact (dec_after_dec F G) x y)

theorem pos_neg {u v : Value} (a : 0<u.v) (b : v.v<0) : (mul u v).v<0 := by
  change u.v*v.v<0
  have h := ltScale a b
  rwa [timesComm u.v 0,zeroTimes] at h

theorem neg_pos {u v : Value} (a : u.v<0) (b : 0<v.v) : (mul u v).v<0 := by
  change u.v*v.v<0
  rw [timesComm]
  exact pos_neg b a

theorem neg_neg {u v : Value} (a : u.v<0) (b : v.v<0) : 0<(mul u v).v := by
  have Ap := (gap _ _).mp a
  have Bp := (gap _ _).mp b
  rw [Int.sub_eq_add_neg,comm 0,Int.add_zero] at Ap Bp
  have h := mulPos Ap Bp
  rw [timesNeg,timesComm (-u.v) v.v,timesNeg,Int.neg_neg,timesComm] at h
  exact h

#print axioms inc_after_dec
#print axioms dec_after_inc
#print axioms dec_after_dec
#print axioms inc_after_dec_order
#print axioms dec_after_dec_order
#print axioms pos_neg
#print axioms neg_neg
end SignedChartComposition

