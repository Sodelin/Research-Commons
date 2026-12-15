import LocalGaugeCancellation
import GaugeLast
import FiniteUniformCover
set_option autoImplicit false
namespace CompactLocalGauge
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le area)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open MovingWindow (Near)
open MixedMesh (stage)
open LocalGaugeCancellation (Local Mesh)
open OrdinaryFreeSeam (Integrates)
open GaugeFront (Reach)
variable {G : Graph} {a b x y z x' y' v : Value} {R : Value → Value → Nat → Prop}
variable {k : Int}

private theorem carryNear (h : Same x x') (g : Same y y') (e : Near k x y) : Near k x' y' :=
  ⟨fun s=>e.1 (GaugeReplay.carrySep h.symm g.symm s),
    fun s=>e.2 (GaugeReplay.carrySep g.symm h.symm s)⟩

/-- Recode only the rational boundary spellings, never the tag or its local
    radius. This also lets a geometric chain discard all zero-width cells. -/
theorem reanchor (p : Mesh G R k x y v) (h : Same x x') (g : Same y y') :
    ∃ w, Mesh G R k x' y' w ∧ Same v w := by
  induction p generalizing x' y' with
  | leaf hxy f l r tag cert u v =>
    exact ⟨_,.leaf (GaugeReplay.carryLt h g hxy)
      (fun e=>f (GaugeReplay.carrySep h.symm g.symm e))
      (GaugeReplay.carryLe h rfl l) (GaugeReplay.carryLe rfl g r) tag cert
      (carryNear h rfl u) (carryNear rfl g v),GaugeReplay.carryArea h g rfl⟩
  | join _ _ left right =>
    obtain ⟨u,l,e⟩ := left h rfl
    obtain ⟨v,r,f⟩ := right rfl g
    exact ⟨_,.join l r,GaugeReplay.carryAdd e f⟩

def HasTag (G : Graph) (R : Value → Value → Nat → Prop) (t : Value) (m : Nat) :=
  ∃ v,G t v ∧ R t v m

private theorem self {n : Nat} (x : Value) : Near (stage n) x x :=
  let f := fun h=>noLt (refl _) (RelationalTail.pos (positive n) h)
  ⟨f,f⟩

theorem reach_mesh {n : Nat} (p : Reach a b (HasTag G R) n x) :
    Same a x ∨ ∃ w, Mesh G R (stage n) a x w := by
  induction p with
  | start => exact .inl rfl
  | @grow x y m prev xy _ f r ih =>
    by_cases h : x.v*y.d<y.v*x.d
    · have near : Near (stage m) x y :=
        ⟨f.2,fun e=>noLt xy (RelationalTail.pos (positive m) e)⟩
      have cell : ∃ w, Mesh G R (stage n) x y w := by
        cases r with
        | inl e =>
          obtain ⟨t,gt,rt⟩ := e
          exact ⟨_,.leaf h f.1 (refl _) xy gt rt (self x) near⟩
        | inr e =>
          obtain ⟨t,gt,rt⟩ := e
          exact ⟨_,.leaf h f.1 xy (refl _) gt rt near (self y)⟩
      obtain ⟨w,s⟩ := cell
      cases ih with
      | inl e =>
        obtain ⟨u,p,_⟩ := reanchor s e.symm rfl
        exact .inr ⟨u,p⟩
      | inr e =>
        obtain ⟨u,p⟩ := e
        exact .inr ⟨_,.join p s⟩
    have e : Same x y := anti xy (order h)
    cases ih with
    | inl f => exact .inl (same_trans f e)
    | inr f =>
      obtain ⟨w,p⟩ := f
      obtain ⟨q,r,_⟩ := reanchor p rfl e
      exact .inr ⟨q,r⟩

/-- Genuine finite geometric cover: no endpoint-center witness, alias
    stability of the graph, or ready-made chain is supplied. -/
theorem from_finite {n : Nat} (ab : lt a b) (c : GaugeBalls.Finite a b (HasTag G R) n) :
    ∃ w, Mesh G R (stage n) a b w := by
  have conn := GaugeAtlas.connected (GaugeFiniteAtlas.compile (weak ab) (GaugeBalls.intervals c))
  obtain ⟨v,p,bv⟩ := GaugeConnectivity.fill conn
  have vb : le v b := by cases p with
                         | start => exact weak ab
                         | grow _ _ h _ _ => exact h
  have e : Same v b := anti vb bv
  cases reach_mesh p with
  | inl f =>
    have z : Same a b := same_trans f e
    exact False.elim (noLt (refl _) (GaugeReplay.carryLt z rfl ab))
  | inr f =>
    obtain ⟨w,h⟩ := f
    obtain ⟨u,r,_⟩ := reanchor h rfl e
    exact ⟨u,r⟩

def FiniteCovers (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ j : Int, 0<j → ∀ n : Nat, ∀ x y, le a x → lt x y → le y b →
    GaugeBalls.Finite x y (HasTag G (Local P a b j)) n

theorem cover (P : Value → Value) (f : FiniteCovers G P a b) :
    LocalGaugeCancellation.Covered G P a b :=
  fun j hj n x y ax xy yb=>from_finite xy (f j hj n x y ax xy yb)

theorem exact (P : Value → Value) (g : Integrates G a b) (f : FiniteCovers G P a b) :
    RationalCancellationTransfer.RationalExact G a b (CompletedPacket.increment P) :=
  LocalGaugeCancellation.exact P g (cover P f)

private theorem finite_pick (N : Nat) (E : Nat → Value → Prop)
    (h : ∀ i, i<N → ∃ v,E i v) : ∃ F : Nat → Value,∀ i, i<N → E i (F i) := by
  induction N with
  | zero => exact ⟨fun _=>MovingWindow.atom 0,fun i p=>False.elim (Nat.not_lt_zero i p)⟩
  | succ n ih =>
    obtain ⟨F,f⟩ := ih (fun i p=>h i (Nat.lt_succ_of_lt p))
    obtain ⟨z,e⟩ := h n (Nat.lt_succ_self _)
    refine ⟨fun i=>if i=n then z else F i,?_⟩
    intro i hi
    dsimp only
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl h => subst i;rw [if_pos rfl];exact e
    | inr h => rw [if_neg (Nat.ne_of_lt h)];exact f i h

private theorem stage_le {i n : Nat} (h : i≤n) : stage i ≤ stage n := by
  have t : Int.ofNat i ≤ Int.ofNat n := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

/-- A dense set of *eligible* tags at a common minimum neighborhood size
    suffices; the actual graph can have many extra, ineligible ordinates. -/
theorem dense_rank_cover {E : Value → Prop} {n m : Nat} (ab : le a b)
    (d : RationalDensity.Dense (fun t _=>E t) a b) :
    GaugeBalls.Finite a b (fun t i=> i=m ∧ E t) n := by
  let r := n+m
  have hr := positive r
  have h2 := mulPos (positive 1) hr
  obtain ⟨p,eq⟩ := oneRep h2
  change 2*stage r=stage p at eq
  obtain ⟨N,T,M,net⟩ := FiniteUniformCover.uniform_cover ab p
  let Cond (i : Nat) (v : Value) :=
    le a (T i) → le (T i) b → le a v ∧ le v b ∧ E v ∧ Near (stage p) (T i) v
  have choose : ∀ i, i<N → ∃ v,Cond i v := by
    intro i _
    by_cases h : a.v*(T i).d≤(T i).v*a.d
    · by_cases k : (T i).v*b.d≤b.v*(T i).d
      · have near := self (n:=p) (T i)
        obtain ⟨l,u⟩ := (GaugeBalls.interval (t:=T i) (positive p)).mpr near
        obtain ⟨t,v,at',tb,lt,tu,g⟩ := d (T i) _ _ h k l u
        have z := (GaugeBalls.interval (t:=T i) (positive p)).mp ⟨lt,tu⟩
        exact ⟨t,fun _ _=>⟨at',tb,g,z.2,z.1⟩⟩
      exact ⟨T i,fun _ hb=>False.elim (k hb)⟩
    exact ⟨T i,fun ha _=>False.elim (h ha)⟩
  obtain ⟨U,w⟩ := finite_pick N Cond choose
  refine ⟨N,U,fun _=>m,?_⟩
  intro x ax xb
  obtain ⟨i,hi,at',tb,_,B⟩ := net x ax xb
  obtain ⟨au,ub,e,tc⟩ := w i hi at' tb
  have q : Near (stage p) x (T i) := ⟨B.1.1,B.2.1⟩
  have h := TubeAtlas.near_join (eq ▸ q) (eq ▸ tc)
  have hn := FiniteModulusSum.monotone (positive n) (stage_le (Nat.le_add_right n m)) h
  have hm := FiniteModulusSum.monotone (positive m) (stage_le (Nat.le_add_left m n)) h
  exact ⟨i,hi,au,ub,⟨rfl,e⟩,⟨hn.1,hm.1⟩,⟨hn.2,hm.2⟩⟩

theorem dense_local (P : Value → Value)
    (localDense : ∀ j : Int, 0<j → ∃ m : Nat,
      RationalDensity.Dense (fun t v=>G t v ∧ Local P a b j t v m) a b) :
    FiniteCovers G P a b := by
  intro j hj n x y ax xy yb
  obtain ⟨m,d⟩ := localDense j hj
  let E := fun t=>HasTag G (Local P a b j) t m
  have h : RationalDensity.Dense (fun t _=>E t) x y :=
    FreeReflection.interior d ax xy yb (fun t v _ _ q=>⟨v,q⟩)
  obtain ⟨N,T,M,f⟩ := dense_rank_cover (n:=n) (m:=m) (weak xy) h
  refine ⟨N,T,M,?_⟩
  intro z zx zy
  obtain ⟨i,hi,aT,Tb,h,c⟩ := f z zx zy
  exact ⟨i,hi,aT,Tb,h.1.symm ▸ h.2,c⟩

theorem dense_exact (P : Value → Value) (g : Integrates G a b)
    (h : ∀ j : Int, 0<j → ∃ m : Nat,
      RationalDensity.Dense (fun t v=>G t v ∧ Local P a b j t v m) a b) :
    RationalCancellationTransfer.RationalExact G a b (CompletedPacket.increment P) :=
  exact P g (dense_local P h)

#print axioms dense_exact
#print axioms dense_rank_cover
#print axioms dense_local
#print axioms reanchor
#print axioms reach_mesh
#print axioms from_finite
#print axioms cover
#print axioms exact
end CompactLocalGauge
