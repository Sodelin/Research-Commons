import LatticeGaugeCheck
set_option autoImplicit false
namespace DiagonalGauge0935
open ModulusZone (Value)
open RationalDensity (Graph)
open LocalGaugeCancellation (Local Mesh Covered)
open CompactLocalGauge (HasTag)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open MixedMesh (stage)
variable {a b x y v : Value} {G : Graph} {P : Value → Value} {k j E K : Int}
variable {R S : Value → Value → Nat → Prop}

private theorem stage_le {n m : Nat} (h : n≤m) : stage n≤stage m := by
  have r : Int.ofNat n≤Int.ofNat m := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin r (refl _)

theorem mesh_weaken (hk : 0<k) (ge : k≤K)
    (inc : ∀ t w m, R t w m → S t w m) (g : Mesh G R K x y v) :
    Mesh G S k x y v := by
  induction g with
  | leaf xy f xt ty g r l u =>
    refine .leaf xy (fun bad => f ?_) xt ty g (inc _ _ _ r) l u
    exact tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) ge)
  | join _ _ l r => exact .join l r

theorem local_weaken (jpos : 0<j) (ge : j≤E) {t w : Value} {m : Nat}
    (q : Local P a b E t w m) : Local P a b j t w m := by
  intro x y ax xy yb xt ty xt' ty'
  obtain ⟨c,e,n⟩ := q x y ax xy yb xt ty xt' ty'
  exact ⟨c,e,FiniteModulusSum.monotone jpos ge n⟩

/-- A single integer precision controls both local secant accuracy and
    global fineness. The actual chart list can be different at each span/level. -/
def CheckedDiagonal (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ n : Nat, ∀ x y, le a x → lt x y → le y b →
    ∃ (D U : Int) (N : Nat) (d : 0<D), Same ⟨U,D,d⟩ x ∧
    Same ⟨U+Int.ofNat N,D,d⟩ y ∧
    ∃ cs : List (LatticeGaugeCheck.Chart x y (HasTag G (Local P a b (stage n))) n D),
      LatticeGaugeCheck.check cs U N=true

private def chart_weaken {D : Int} {n m : Nat} (hn : n≤m)
    (jpos : 0<j) (he : j≤E)
    (c : LatticeGaugeCheck.Chart x y (HasTag G (Local P a b E)) m D) :
    LatticeGaugeCheck.Chart x y (HasTag G (Local P a b j)) n D :=
  ⟨c.lo,c.hi,c.center,c.rank,c.left,c.right,
    (let ⟨w,h,l⟩ := c.permitted; ⟨w,h,local_weaken jpos he l⟩),
    fun z p =>
      let g := c.sound z p
      let t := FiniteModulusSum.monotone (positive n) (stage_le hn) ⟨g.1.1,g.2.1⟩
      ⟨⟨t.1,g.1.2⟩,⟨t.2,g.2.2⟩⟩⟩

private theorem scan_weaken {D : Int} {n m : Nat} (hn : n≤m)
    (jpos : 0<j) (he : j≤E)
    (cs : List (LatticeGaugeCheck.Chart x y (HasTag G (Local P a b E)) m D))
    (U : Int) (N : Nat) :
    LatticeGaugeCheck.check (cs.map (chart_weaken hn jpos he)) U N =
      LatticeGaugeCheck.check cs U N := by
  have point (k : Int) : LatticeGaugeCheck.pointCheck k (cs.map (chart_weaken hn jpos he)) =
      LatticeGaugeCheck.pointCheck k cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      exact congrArg (fun b : Bool => if c.lo<k ∧ k<c.hi then true else b) ih
  induction N with
  | zero => exact point _
  | succ k ih =>
    change (if LatticeGaugeCheck.pointCheck (U+Int.ofNat (k+1))
      (cs.map (chart_weaken hn jpos he)) = true then
      LatticeGaugeCheck.check (cs.map (chart_weaken hn jpos he)) U k else false) = _
    rw [point,ih]
    rfl

theorem equivalent :
    CheckedDiagonal G P a b ↔ LatticeGaugeCheck.CheckedRosters G P a b := by
  constructor
  · intro f j hj n x y ax xy yb
    obtain ⟨i,he⟩ := oneRep hj
    change j=stage i at he
    let m := i+n
    have ji : j ≤ stage m := he.symm ▸ stage_le (Nat.le_add_right i n)
    obtain ⟨D,U,N,d,L,R,C,p⟩ := f m x y ax xy yb
    refine ⟨D,U,N,d,L,R,C.map (chart_weaken (Nat.le_add_left n i) hj ji),?_⟩
    exact (scan_weaken (Nat.le_add_left n i) hj ji C U N).trans p
  · intro f n x y ax xy yb
    exact f (stage n) (positive n) n x y ax xy yb

theorem diagonal_covered (f : CheckedDiagonal G P a b) : Covered G P a b := by
  intro j hj n x y ax xy yb
  obtain ⟨i,he⟩ := oneRep hj
  change j=stage i at he
  let m := i+n
  have l := stage_le (Nat.le_add_right i n)
  have r := stage_le (Nat.le_add_left n i)
  obtain ⟨D,U,N,d,L,R,C,p⟩ := f m x y ax xy yb
  obtain ⟨v,g⟩ := LatticeGaugeCheck.mesh xy d L R C p
  exact ⟨v,mesh_weaken (positive n) r (fun _ _ _ q=>local_weaken hj (he.symm ▸ l) q) g⟩

theorem diagonal_exact (f : CheckedDiagonal G P a b) (g : OrdinaryFreeSeam.Integrates G a b) :
    RationalCancellationTransfer.RationalExact G a b (CompletedPacket.increment P) :=
  LocalGaugeCancellation.exact P g (diagonal_covered f)

/-- The witness route needs primitive laws only at the two target endpoints,
    not a separately supplied local primitive law at every represented point. -/
theorem diagonal_represented (f : CheckedDiagonal G P a b)
    (g : OrdinaryFreeSeam.Integrates G a b) {X Y V W : CutHost.Point}
    (span : RealWindow.Span a b X Y)
    (px : CompletedLocalGauge.PrimitiveLaw P a b X V)
    (py : CompletedLocalGauge.PrimitiveLaw P a b Y W) :
    NamedGraph.Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  exact RationalCancellationTransfer.endpoint P g span (diagonal_exact f g)
    (PrimitiveEndpointCauchy.convergence (PrimitiveEndpointCauchy.local_continuity ab px))
    (PrimitiveEndpointCauchy.convergence (PrimitiveEndpointCauchy.local_continuity ab py))

#print axioms diagonal_represented
#print axioms equivalent
#print axioms mesh_weaken
#print axioms local_weaken
#print axioms diagonal_covered
#print axioms diagonal_exact
end DiagonalGauge0935
