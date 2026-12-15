import SpikeStable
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


namespace Slits


-- Work strictly inside an open rational slit. A refiner returns
-- actual endpoints (Subtype in Type), not a propositional existence.
structure Slit (a b : Value) where
  lo : Value
  hi : Value
  low : lt a lo
  gap : lt lo hi
  high : lt hi b

def Sub (s t : Slit a b) := lt s.lo t.lo ∧ lt t.hi s.hi
def Within (s : Slit a b) (T : Point) := T.L s.lo ∧ T.U s.hi
def Refiner (a b : Value) (P : Point → Prop) :=
  (s : Slit a b) → {t : Slit a b // Sub s t ∧ ∀ X, Within t X → P X}

variable {P Q : Point → Prop} {s t u : Slit a b}

theorem Sub.trans (p : Sub s t) (q : Sub t u) : Sub s u :=
  ⟨TubePatch.smaller p.1 (weak q.1),TubePatch.smaller q.2 (weak p.2)⟩

theorem Within.back (p : Sub s t) (g : Within t T) : Within s T :=
  ⟨CutAudit.down T.core (weak p.1) g.1,CutAudit.up T.core (weak p.2) g.2⟩

def meet (f : Refiner a b P) (g : Refiner a b Q) : Refiner a b (fun X => P X ∧ Q X) :=
  fun s =>
    let r := f s
    let v := g r.val
    ⟨v.val,r.property.1.trans v.property.1,fun T h =>
      ⟨r.property.2 _ (Within.back v.property.1 h), v.property.2 T h⟩⟩

open GaugeBalls (low high interval)

private theorem includes (x : Value) (hk : 0<k) :
    lt (low x k hk) x ∧ lt x (high x k hk) := by
  have n : ¬Sep k x x := fun e => noLt (refl _) (RelationalTail.pos hk e)
  exact (interval hk).mpr ⟨n,n⟩

-- Cap the right endpoint at lo+1/k. Any strict refinement
-- then has width strictly less than 1/k.
def cap (s : Slit a b) (hk : 0<k) : Slit a b :=
  if h : (high s.lo k hk).v*s.hi.d < s.hi.v*(high s.lo k hk).d then
    ⟨s.lo,high s.lo k hk,s.low,(includes s.lo hk).2,TubePatch.smaller h (weak s.high)⟩
  else s

theorem capped (hk : 0<k) (s : Slit a b) :
    (cap s hk).lo=s.lo ∧ le (cap s hk).hi s.hi ∧ le (cap s hk).hi (high s.lo k hk) := by
  unfold cap
  by_cases e : (high s.lo k hk).v*s.hi.d < s.hi.v*(high s.lo k hk).d
  · rw [dif_pos e]
    exact ⟨rfl,weak e,refl _⟩
  rw [dif_neg e]
  exact ⟨rfl,refl _,order e⟩

theorem narrow (hk : 0<k) (r : Sub (cap s hk) t) :
    Sub s t ∧ ¬Sep k t.lo t.hi := by
  obtain ⟨i,j,f⟩ := capped hk s
  have l := r.1
  rw [i] at l
  have x := TubePatch.smaller (includes s.lo hk).1 (weak l)
  have y := TubePatch.smaller x (weak t.gap)
  have z := TubePatch.smaller r.2 f
  have g := ((interval hk).mp (And.intro y z)).2
  exact ⟨⟨l,TubePatch.smaller r.2 j⟩, fun b => g (CutMesh.left hk (weak l) b)⟩

#print axioms Sub.trans
#print axioms Within.back
#print axioms meet
#print axioms cap
#print axioms capped
#print axioms narrow
end Slits
end Spike.Stack
