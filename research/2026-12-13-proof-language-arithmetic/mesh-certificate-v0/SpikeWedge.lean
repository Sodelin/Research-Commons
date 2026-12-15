import SpikeDarboux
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

-- Only nonnegative per-cell differences are tested. The two ordinates
-- may come from different tags and need not be maximizers or minimizers.
inductive Wedge (F : Data) (k : Int) :
    Point → Point → Family → Family → Prop where
  | leaf {X Y T A V B} :
      less X Y → Fine k X Y → Tagged X T Y → F T A → Tagged X V Y → F V B →
      (¬less B A) → Wedge F k X Y (score X Y A) (score X Y B)
  | join {X M Y L R U V} :
      Wedge F k X M L R → Wedge F k M Y U V →
      Wedge F k X Y (pair L U) (pair R V)

theorem Wedge.link (h : Wedge F k X Y L R) : ∃ S, Link F F k X Y L R S := by
  induction h with
  | @leaf X Y T A V B o f t a v b _ =>
    obtain ⟨E,e⟩ := adds A B
    exact ⟨_,.leaf o f t a v b e⟩
  | join _ _ l r =>
    obtain ⟨_,p⟩ := l
    obtain ⟨_,q⟩ := r
    exact ⟨_,.join p q⟩

theorem Wedge.positive (h : Wedge F k X Y L R) : Dom L R := by
  induction h with
  | leaf o _ _ _ _ _ e => exact mono o e
  | join _ _ l r => exact l.sum r

-- Sort each leaf pair only inside a negative proof. No sorting function
-- or total comparison for real ordinates is part of the hypothesis.
theorem rectify (h : Link F F k X Y L R S) :
    ¬¬∃ U V, Wedge F k X Y U V ∧ Dom U L ∧ Dom R V := by
  induction h with
  | @leaf X Y T A B E Z o d t a z b _ =>
    intro bad
    apply order_cases A B
    · intro e
      exact bad ⟨_,_,.leaf o d z b t a e,mono o e,mono o e⟩
    intro e
    exact bad ⟨_,_,.leaf o d t a z b e,stay (RealGrid.weight _ _ _),stay (RealGrid.weight _ _ _)⟩
  | join _ _ l r =>
    intro bad
    apply l
    rintro ⟨_,_,p,x,y⟩
    apply r
    rintro ⟨_,_,q,u,v⟩
    exact bad ⟨_,_,.join p q,x.sum u,y.sum v⟩

-- Only *one* pair of raw rational readings per requested depth is
-- needed, not universal control of the error tubes of completed sums.
def Osc (F : Data) (X Y : Point) (k : Int) (n : Nat) :=
  ∀ L R, Wedge F (stage n) X Y L R → ∀ m, ∃ x y,
    Late L m x ∧ Late R m y ∧ ¬Sep k x y

theorem Spread.osc (d : Spread F X Y k n) : Osc F X Y k n := by
  intro L R w m
  obtain ⟨_,h⟩ := w.link
  have e := w.positive
  obtain ⟨i,f⟩ := center e.lo.2 (positive n)
  obtain ⟨j,g⟩ := center e.hi.2 (positive n)
  obtain ⟨x,p⟩ := e.lo.1 (m+i)
  obtain ⟨y,q⟩ := e.hi.1 (m+j)
  exact ⟨x,y,lower_cutoff (Nat.le_add_right _ _) p,lower_cutoff (Nat.le_add_right _ _) q,
    d _ _ _ x y h (f _ (lower_cutoff (Nat.le_add_left _ _) p))
      (g _ (lower_cutoff (Nat.le_add_left _ _) q))⟩

theorem thin {j' : Nat} (w : Wedge F (stage j') X Y L R) (e : n≤j') :
    Wedge F (stage n) X Y L R := by
  induction w with
  | leaf o f t a z b g =>
    obtain ⟨p,q,x,y,d⟩ := f
    exact .leaf o ⟨p,q,x,y,fun h => d (tri h
      (rightScale ((gap _ _).mp (RelationalTail.pos (positive n) h)) (TubeFTC.stageLe e)))⟩ t a z b g
  | join _ _ l r => exact .join l r

theorem pressures (h : Sep k x y) (a : ¬Sep (2*(2*k)) x p)
    (b : ¬Sep (2*(2*k)) q y) (c : ¬Sep (2*(2*k)) p q) (hk : 0<k) : False := by
  have f := mulPos (positive 1) hk
  have g := rightScale f (show (1:Int)≤2 from by decide)
  rw [Int.one_mul] at g
  rcases RelationalTail.split h p with e|e
  · exact a (tri e (rightScale ((gap _ _).mp (RelationalTail.pos f e)) g))
  exact (RelationalTail.split e q).elim c b

-- The tested fineness n may be completely unrelated to k. At stage j'
-- the tubes are forced small enough to spend at most a quarter each.
theorem Osc.test {j' : Nat} (hk : 0<k) (d : Osc F X Y (Four (Four k)) n)
    (e : n≤j') (f : Four k≤stage j') : Spread F X Y k j' := by
  intro L R S x y g t u bad
  apply rectify g
  rintro ⟨U,V,w,l,r⟩
  have a := mulPos (positive 1) (mulPos (positive 1) hk)
  have b := mulPos (positive 1) (mulPos (positive 1) a)
  obtain ⟨i,h⟩ := t
  obtain ⟨j,k'⟩ := u
  obtain ⟨m,c⟩ := l.bound _ b
  obtain ⟨o,v⟩ := r.bound _ b
  obtain ⟨p,P⟩ := l.hi.1 (i+m)
  obtain ⟨q,Q⟩ := r.lo.1 (j+o)
  obtain ⟨z,w,Z,W,gap⟩ := d _ _ (thin w e) (m+o)
  exact pressures (shift_gap hk bad
    (RationalProgram.clip a f (h _ (lower_cutoff (Nat.le_add_right _ _) P)))
    (RationalProgram.clip a f (k' _ (lower_cutoff (Nat.le_add_right _ _) Q))))
    (c _ _ (lower_cutoff (Nat.le_add_right _ _) Z) (lower_cutoff (Nat.le_add_left _ _) P))
    (v _ _ (lower_cutoff (Nat.le_add_left _ _) Q) (lower_cutoff (Nat.le_add_left _ _) W)) gap a

theorem oscillation_iff :
    Darboux F X Y ↔ ∀ k : Int, 0<k → ∃ n, Osc F X Y k n := by
  constructor
  · intro d k hk
    obtain ⟨n,h⟩ := d k hk
    exact ⟨n,h.osc⟩
  intro d k hk
  have a := mulPos (positive 1) (mulPos (positive 1) hk)
  obtain ⟨n,h⟩ := d _ (mulPos (positive 1) (mulPos (positive 1) a))
  obtain ⟨m,v⟩ := oneRep a
  change Four k = stage m at v
  exact ⟨n+m,h.test hk (Nat.le_add_right _ _)
    (v.symm ▸ TubeFTC.stageLe (Nat.le_add_left _ _))⟩

theorem oscillation_ready :
    Ready (ordinary F X Y) ↔
    Supply (ordinary F X Y) ∧ ∀ k : Int, 0<k → ∃ n, Osc F X Y k n :=
  ⟨fun h => ⟨h.1,oscillation_iff.mp (criterion.mp h).2⟩,
   fun h => criterion.mpr ⟨h.1,oscillation_iff.mpr h.2⟩⟩

#print axioms Wedge.link
#print axioms Wedge.positive
#print axioms rectify
#print axioms Spread.osc
#print axioms thin
#print axioms pressures
#print axioms Osc.test
#print axioms oscillation_iff
#print axioms oscillation_ready
end Twin
end Spike.Stack
