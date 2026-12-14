import IncrementSplit
import LeastCount
set_option autoImplicit false
namespace IncrementFTC
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum ordinary)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {D : Changes}

open RationalProgram.Fixed (index optimal interior)

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)


-- Only use of LeastCount is its formula-free integer budget:
-- stage(index) = floor(k*(b-a))+1, computed once for all subwindows.
theorem direct (ab : lt a b) (r : Refinable D a b) (hk : 0<k) (hm : 0<m)
    (e : Endpoints D G a b (show 0<stage (index a b k) from positive _) m)
    (fine : m≤j) (ax : le a x) (yb : le y b) (d : D x y w) (s : Sum G j x y v) :
    Near k v w := by
  have p := all_sums r hm e fine ax yb d s
  have t := interior hk ax yb (optimal ab hk).1.2
  rw [timesComm x.d y.d] at t
  exact ⟨GaugeLedger.small hk (positive _) t p.1,GaugeLedger.small hk (positive _) t p.2⟩

theorem uniform (ab : lt a b) (r : Refinable D a b) (e : Modulus D G a b)
    (hk : 0<k) : ∃ n, ∀ x y w v, le a x → le y b → D x y w →
      Late (ordinary G x y) n v → Near k v w := by
  obtain ⟨m,hm,h⟩ := e (stage (index a b k)) (positive _)
  obtain ⟨n,p⟩ := oneRep hm
  refine ⟨n,?_⟩
  rintro x y w v ax yb d ⟨i,t,s⟩
  have u := stageLe t
  exact direct ab r hk hm h (p.symm ▸ u) ax yb d s

theorem at_receipt (ab : lt a b) (r : Refinable D a b) (e : Modulus D G a b)
    (ax : le a x) (yb : le y b) (d : D x y w) (s : Supply (ordinary G x y)) :
    Cauchy (ordinary G x y) ∧ IsCut (ordinary G x y) ∧ At (ordinary G x y) w := by
  have c : Cauchy (ordinary G x y) := by
    intro k hk
    obtain ⟨n,h⟩ := uniform ab r e (show 0<2*k from mulPos (positive 1) hk)
    refine ⟨n,?_⟩
    intro p q u v bad
    exact (RelationalTail.split bad w).elim (h _ _ _ _ ax yb d v).1 (h _ _ _ _ ax yb d u).2
  refine ⟨c,CleanCut.cut s c,PrimitiveChord.anchor c ?_⟩
  intro n k hk
  obtain ⟨m,h⟩ := uniform ab r e hk
  obtain ⟨v,t⟩ := s (n+m)
  exact ⟨v,RelationalTail.lower_cutoff (Nat.le_add_right _ _) t,
    h _ _ _ _ ax yb d (RelationalTail.lower_cutoff (Nat.le_add_left _ _) t)⟩

theorem reverse (ab : lt a b) (r : Refinable D a b) (e : Modulus D G a b)
    (root : D a b w) (g : Dense G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    (∃ v, D x y v) ∧ Supply (ordinary G x y) ∧ IsCut (ordinary G x y) ∧
      ∀ v, D x y v → At (ordinary G x y) v := by
  obtain ⟨v,d⟩ := restrict ab r root ax xy yb
  have s := OrdinaryTag.supply.mpr ⟨xy,
    FreeReflection.interior (G:=G) g ax xy yb (fun _ _ _ _ t => t)⟩
  exact ⟨⟨v,d⟩,s,(at_receipt ab r e ax yb d s).2.1,
    fun _ p => (at_receipt ab r e ax yb p s).2.2⟩

theorem unique (ab : lt a b) (r : Refinable D a b) (e : Modulus D G a b)
    (g : Dense G a b) (ax : le a x) (xy : lt x y) (yb : le y b)
    (d : D x y v) (f : D x y u) : Same v u := by
  have s := OrdinaryTag.supply.mpr ⟨xy,
    FreeReflection.interior (G:=G) g ax xy yb (fun _ _ _ _ t => t)⟩
  have p := (at_receipt ab r e ax yb d s).2.2
  have q := (at_receipt ab r e ax yb f s).2.2
  exact anti (order (fun h => noLt (refl _) ((q u).1.mp ((p u).1.mpr h))))
    (order (fun h => noLt (refl _) ((p v).1.mp ((q v).1.mpr h))))

-- Even additivity for *independent* representatives is a conclusion:
-- the split premise commits only to existence of a compatible pair.
theorem independent (ab : lt a b) (r : Refinable D a b) (e : Modulus D G a b)
    (g : Dense G a b) (ax : le a x) (xt : lt x t) (ty : lt t y) (yb : le y b)
    (d : D x y w) (h : D x t u) (i : D t y v) : Same (add u v) w := by
  have tx : le a t := by
    apply unscale x.pos
    have s := scale t.pos ax
    have l := scale a.pos (weak xt)
    simp only [slide,timesComm,switch] at s l ⊢
    exact tri s l
  have tb : le t b := by
    apply unscale y.pos
    have s := scale b.pos (weak ty)
    have l := scale t.pos yb
    simp only [slide,timesComm,switch] at s l ⊢
    exact tri s l
  have xy : lt x y := by
    apply ltUnscale t.pos
    have s := ltScale y.pos xt
    have l := scale x.pos (weak ty)
    simp only [slide,timesComm,switch] at s l ⊢
    exact tri s l
  obtain ⟨_,_,p,q,j⟩ := r _ _ _ _ ax xy yb (weak xt) (weak ty) d
  exact AdjacentSplice.same_trans (carryAdd (unique ab r e g ax xt tb h p)
    (unique ab r e g tx ty yb i q)) j

#print axioms independent
#print axioms direct
#print axioms uniform
#print axioms at_receipt
#print axioms reverse
#print axioms unique
end IncrementFTC
