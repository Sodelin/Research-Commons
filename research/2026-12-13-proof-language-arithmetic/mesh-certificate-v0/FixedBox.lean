import FreePlan
import RawRatio
set_option autoImplicit false
namespace FixedBox
open FreeSeam
open RawRatio (rising)
open RelationalTail (Sep)
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩

private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨q,weak h,refl _⟩
  exact ⟨p,refl _,order h⟩



variable {G H : Graph} {v w : Value}

-- Divide both sides of a closed rational interval by a positive width.
theorem unweight (xy : lt x y) (lo : le l (area x y v)) (hi : le (area x y v) u) :
    le (rising x y l xy) v ∧ le v (rising x y u xy) := by
  dsimp only [WindowSlope.le,rising,area] at lo hi ⊢
  simp only [slide,timesComm,switch] at lo hi ⊢
  exact ⟨lo,hi⟩

-- A supplied baseline reading. Other readings vary on this very same
-- finite grid. No refinement, graph density or coherence is required.
def Stable (G : Graph) (a c : Value) (g : Grid k x y) (v : Value) (j : Int) :=
  ∀ w, Read G a c g w → Near j w v

private theorem combine (d : lt x y → ∃ l u, Box G x y l u)
    (e : lt y z → ∃ l u, Box G y z l u)
    (f : lt x z) : ∃ l u, Box G x z l u := by
  by_cases p : x.v*y.d<y.v*x.d
  · by_cases q : y.v*z.d<z.v*y.d
    · obtain ⟨i,j,r⟩ := d p
      obtain ⟨s,t,w⟩ := e q
      obtain ⟨l,li,ls,_⟩ := BoundedSeam.smaller i s
      obtain ⟨u,ju,tu⟩ := bigger j t
      refine ⟨l,u,?_⟩
      intro a b xa az g
      by_cases h : a.v*y.d<y.v*a.d
      · obtain ⟨lower,upper⟩ := r a b xa (weak h) g
        exact ⟨trans li lower,trans upper ju⟩
      obtain ⟨lower,upper⟩ := w a b (order h) az g
      exact ⟨trans ls lower,trans upper tu⟩
    obtain ⟨i,j,r⟩ := d p
    exact ⟨i,j,fun a b xa az => r a b xa (trans az (order q))⟩
  have q : lt y z := by
    by_cases h : y.v*z.d<z.v*y.d
    · exact h
    exact False.elim (noLt (trans (order h) (order p)) f)
  obtain ⟨s,t,w⟩ := e q
  exact ⟨s,t,fun a b xa az => w a b (trans (order p) xa) az⟩

theorem fixed {grid : Grid k x y} (hk : 0<k) (hj : 0<j)
    (r : Read G a c grid v) (s : Stable G a c grid v j)
    (ax : le a x) (yc : le y c) (xy : lt x y) :
    ∃ l u, Box G x y l u := by
  induction r with
  | @leaf x y t _ fine _ =>
    let v := area x y t
    refine ⟨rising x y (low v j hj) xy,rising x y (high v j hj) xy,?_⟩
    intro z w xz zy g
    have w' := s _ (.leaf (inside hk ax xz zy yc g fine))
    obtain ⟨p,q⟩ := (GaugeBalls.interval (t:=v) hj).mpr w'
    exact unweight xy (weak p) (weak q)
  | @join x m y p q g h r t left right =>
    have sl : Stable G a c g p j := by
      intro w f
      obtain ⟨l,u⟩ := s _ (.join f t)
      exact ⟨fun bad => l ((shiftSep _ _ _ _).mpr bad),fun bad => u ((shiftSep _ _ _ _).mpr bad)⟩
    have sr : Stable G a c h q j := by
      intro w f
      obtain ⟨l,u⟩ := s _ (.join r f)
      rw [sym p w,sym p q] at l u
      exact ⟨fun bad => l ((shiftSep _ _ _ _).mpr bad),fun bad => u ((shiftSep _ _ _ _).mpr bad)⟩
    exact combine (left sl ax (trans (ordered h) yc))
      (right sr (trans ax (ordered g)) yc) xy

#print axioms unweight
#print axioms fixed

-- One good level suffices. Supply is used only once, after choosing the
-- unit Cauchy tolerance. The bound covers every raw graph output.
theorem global (ac : lt a c) (s : Supply (base G a c)) (d : Cauchy (base G a c)) :
    ∃ l u, Box G a c l u := by
  obtain ⟨n,h⟩ := d 1 (positive 0)
  obtain ⟨v,i,ni,g,r⟩ := s n
  have b : Late (base G a c) n v := ⟨i,ni,g,r⟩
  refine fixed (positive i) (positive 0) r ?_ (refl _) (refl _) ac
  intro w e
  have f : Late (base G a c) n w := ⟨i,ni,g,e⟩
  exact ⟨h v w b f,h w v f b⟩

theorem regular :
    FreePlan.Regular G a c ↔ lt a c ∧ Supply (base G a c) ∧ Cauchy (base G a c) := by
  constructor
  · rintro ⟨ac,s,d,_⟩
    exact ⟨ac,s,d⟩
  rintro ⟨ac,s,d⟩
  obtain ⟨l,u,h⟩ := global ac s d
  have both (b : Value) : FreePlan.Bounds G a b c :=
    ⟨l,u,1,positive 0,fun x y ax xc g _ => h x y ax xc g⟩
  exact ⟨ac,s,d,both a,both c⟩

theorem by_cut :
    FreePlan.Regular G a c ↔ lt a c ∧ Supply (base G a c) ∧ CutShape.IsCut (base G a c) := by
  constructor
  · rintro ⟨ac,s,d,_⟩
    exact ⟨ac,s,CleanCut.cut s d⟩
  rintro ⟨ac,s,d⟩
  exact regular.mpr ⟨ac,s,MixedCriterion.law d⟩

theorem seam (ab : lt a b) (bc : lt b c)
    (s : Supply (base G a b)) (d : Cauchy (base G a b))
    (t : Supply (base H b c)) (e : Cauchy (base H b c)) :
    FreePlan.Regular (glue b G H) a c ∧
      PlusCuts (base G a b) (base H b c) (base (glue b G H) a c) :=
  FreePlan.join (regular.mpr ⟨ab,s,d⟩) (regular.mpr ⟨bc,t,e⟩)

-- Positive width is essential: every rational ordinate on a singleton
-- gives total zero on every grid but admits no common finite upper bound.
def anyValue : Graph := fun _ _ => True

theorem singleton (x : Value) :
    Supply (base anyValue x x) ∧ Cauchy (base anyValue x x) ∧
    ¬∃ l u, Box anyValue x x l u := by
  have zeros {k : Int} {a c v : Value} {grid : Grid k a c} (e : Read anyValue x x grid v)
      (back : le c a) : v.v=0 := by
    induction e with
    | @leaf a c t ac _ _ =>
      dsimp only [area,AdjacentSplice.delta]
      rw [anti ac back,diag,zeroTimes]
    | @join a b c p q g h _ _ left right =>
      dsimp only [add,AdjacentSplice.plus]
      rw [left (trans (ordered h) back),right (trans back (ordered g)),zeroTimes,zeroTimes,Int.add_zero]
  refine ⟨?_,?_,?_⟩
  · intro n
    have fine : ¬Sep (stage n) x x := fun bad => noLt (refl _) (RelationalTail.pos (positive n) bad)
    exact ⟨_,n,Nat.le_refl _,.leaf (refl _) fine,
      .leaf (inside (positive n) (refl _) (refl _) (refl _) (refl _)
        (show anyValue x x from True.intro) fine)⟩
  · intro k hk
    refine ⟨0,?_⟩
    rintro v w ⟨_,_,_,e⟩ ⟨_,_,_,f⟩ bad
    have r := RelationalTail.pos hk bad
    rw [zeros e (refl _),zeros f (refl _),zeroTimes,zeroTimes] at r
    exact noLt (refl _) r
  rintro ⟨l,u,g⟩
  obtain ⟨y,uy⟩ := (CutHost.rat u).right
  exact noLt (g x y (refl _) (refl _) True.intro).2 uy

#print axioms global
#print axioms regular
#print axioms by_cut
#print axioms seam
#print axioms singleton
end FixedBox
