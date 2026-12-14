import SuffixRelabel
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/- Exact horizon for observations of *all suffix lengths up through m*.
   A zero body in core means that the reduced modulus is one.
   This is different from replacing all lengths >=m by a residue. -/
namespace FreeProofAction.SuffixHorizon
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount SuffixEuclid
open SuffixMachine (Valid)
open SuffixSharp (Ready machine)
open SuffixCache (classify)
open SuffixRelabel (send Label UpTo)
open RadixPhase (Letter Lead digit value run)
variable {r d q t u v a x y : Body} {j k m n : Nat}

def Horizon (r d : Body) (m : Nat) :=
  PrefixLE (core r d m) (span r d m) ∨ core r d (m+1) = .x

def Blind (r d : Body) (m : Nat) (x : Body) :=
  ∀ w : List (Letter r), w.length ≤ m → ¬ FactorsInto (.app d) (run digit x w)

def Short (r d : Body) (m : Nat) (x y : Body) :=
  ∀ w : List (Letter r), w.length ≤ m →
    (FactorsInto (.app d) (run digit x w) ↔ FactorsInto (.app d) (run digit y w))

def Collision (r d : Body) (m : Nat) (x y : Body) :=
  Blind r d m x ∧ Blind r d m y ∧
  ∃ w : List (Letter r), m < w.length ∧ FactorsInto (.app d) (run digit x w) ∧
    ¬ FactorsInto (.app d) (run digit y w)

theorem pad (h : Sees r d j x) (l : j≤m) : Sees r d m x := by
  induction l with
  | refl => exact h
  | step _ ih =>
    obtain ⟨w,e,g⟩ := ih
    refine ⟨RadixReader.zero r::w,congrArg Nat.succ e,?_⟩
    change FactorsInto _ (substituteArrow (RadixPhase.base r) (run digit x w))
    rw [scale_comm]
    exact factor_scale_right_body g _

theorem hidden (p : Profile r d m q t) (s : Slot q) (g : Req q t x s.val)
    (l : PrefixLE t s.val) : Blind r d m x :=
  fun w k h=> impossible ((interval_test p s g).mp (pad ⟨w,rfl,h⟩ k)) l

theorem one_missing (p : Profile r d m q t) (h : PrefixLE q t)
    (l : Short r d m x y) : state q x=state q y := by
  obtain ⟨s,g⟩ := slot q (substituteArrow t x)
  obtain ⟨z,f⟩ := slot q (substituteArrow t y)
  rcases prefix_next_dichotomy t s.val with a|a
  · rcases prefix_next_dichotomy t z.val with b|b
    · have w := prefix_antisymm s.property (prefix_trans_body h a)
      have v := prefix_antisymm z.property (prefix_trans_body h b)
      exact (slot_eq p (s:=s) (w:=z) g f).mpr (Subtype.ext (w.trans v.symm))
    obtain ⟨w,e,k⟩ := (interval_test p _ f).mpr b
    exact reflect_hit p w e ((l w (Nat.le_of_eq e)).mpr k) k
  obtain ⟨w,e,k⟩ := (interval_test p _ g).mpr a
  exact reflect_hit p w e k ((l w (Nat.le_of_eq e)).mp k)

theorem enough (h : Horizon r d m) (l : Short r d m x y) : Future r d 0 x y := by
  intro w _
  rcases Nat.le_total w.length m with k|k
  · exact l w k
  rcases h with g|g
  · exact forward (computed ..) (one_missing (computed ..) g l) w k
  rcases Nat.eq_or_lt_of_le k with e|e
  · exact l w (Nat.le_of_eq e.symm)
  apply forward (computed r d (m+1)) _ w e
  have single (s : Slot (core r d (m+1))) : s.val=.x :=
    prefix_zero_only (prefix_trans_body s.property (g.symm ▸ prefix_refl .x))
  exact Subtype.ext ((single _).trans (single _).symm)

theorem outside (p : Profile r d n q t) (g : PrefixLE (.app q) t)
    (w : state q x≠state q y) : ∃ b : List (Letter r), b.length=n ∧
      FactorsInto (.app d) (run digit x b) ∧ ¬ FactorsInto (.app d) (run digit y b) := by
  obtain ⟨s,h⟩ := slot q (substituteArrow t x)
  obtain ⟨a,e⟩ := s.property
  obtain ⟨b,k,l⟩ := (interval_test p s h).mpr (prefix_trans_body ⟨a,congrArg Body.app e⟩ g)
  exact ⟨b,k,l,fun z=> w (reflect_hit p b k l z)⟩

theorem zeros (p : Profile r d n u v) (h : FactorsInto (.app u) x) :
    ∃ w : List (Letter r), w.length=n ∧ FactorsInto (.app d) (run digit x w) := by
  have b : Lt .x (width r n) := by
    cases e : width r n with
    | x => exact False.elim (positive r n e)
    | app z => exact ⟨z,rfl⟩
  obtain ⟨w,e,f⟩ := (interval r n .x).mpr b
  exact ⟨w,e,by rw [formula,e,f];exact (reduce p _).mpr h⟩

-- Adjacent invisible offsets. In a proper drop pick Q-Q' and its
-- successor if possible: the first is a multiple of Q', the second
-- is not, so appending m+1 zeroes distinguishes them.
theorem gap_pair (p : Profile r d m q t) (p' : Profile r d (m+1) u v)
    (e : splice a u=q) (l : PrefixLE t a) (h : u≠.x) :
    Collision r d m (solve q t a).val (solve q t (.app a)).val := by
  have g : PrefixLE (.app a) q := by
    cases u with
    | x => exact False.elim (h rfl)
    | app z => exact ⟨z,(splice_right_app a z).symm.trans e⟩
  let s : Slot q := ⟨a,⟨u,e⟩⟩
  let z : Slot q := ⟨.app a,g⟩
  have h1 := solve_ok p a
  have h2 := solve_ok p (.app a)
  have m1 : FactorsInto (.app u) a := by
    apply factor_suffix_body (b:=.app q) _ (factors_refl_body _) (mod_iff p p').1
    rw [splice_comm,splice_right_app,e]
  have k := mod_iff p p'
  have fx := (k.2 _).mp (factor_suffix_body rfl m1 (factors_trans k.1 h1))
  obtain ⟨w,c,b⟩ := zeros p' fx
  refine ⟨hidden p s h1 l,hidden p z h2 (prefix_app_right l),
    w,Nat.le_of_eq c.symm,b,?_⟩
  intro n
  have eq := (congruent k.1 k.2 h1 h2).mp (reflect_hit p' w c b n)
  have r1 : state u a = state u (splice a unit) := by
    unfold unit;rw [splice_right_app,splice_zero_right];exact eq
  obtain ⟨j,f⟩ := (BinaryPhase.difference ..).mp r1.symm
  exact h (Body.app.inj (product_unit_left_body f))

#print axioms pad
#print axioms hidden
#print axioms one_missing
#print axioms enough
#print axioms outside
#print axioms zeros
#print axioms gap_pair

-- If T already exceeds the gap, T and T+1 are a blind pair.
-- A later full-width layer still separates them.
theorem end_pair (h : Ready r d m) (p : Profile r d m (core r d m) t)
    (l : Lt t (core r d m)) :
    Collision r d m (solve (core r d m) t t).val (solve (core r d m) t (.app t)).val := by
  let q := core r d m
  let s : Slot q := ⟨t,prefix_trans_body (prefix_app_right (prefix_refl _)) l⟩
  let z : Slot q := ⟨.app t,l⟩
  have f := solve_ok p t
  have g := solve_ok p (.app t)
  refine ⟨hidden p s f (prefix_refl _),hidden p z g (prefix_app_right (prefix_refl _)),?_⟩
  have neq : state (core r d m) (solve q t t).val ≠ state (core r d m) (solve q t (.app t)).val := by
    intro e
    have j := (slot_eq p (s:=s) (w:=z) f g).mp e
    exact impossible (a:=t) (b:=t) (show PrefixLE (.app t) t from
      ⟨.x,(splice_zero_right _).trans (congrArg Subtype.val j.symm)⟩) (prefix_refl _)
  rcases SuffixSharp.advance h with st|v
  · let n := m+1+rank d
    have b : m<n := Nat.le_add_right (m+1) _
    have eq := (SuffixStop.stationary st (Nat.le_of_lt b)).1
    obtain ⟨w,k,u,v⟩ := outside (computed r d n)
      (end_layer (computed ..) (SuffixStop.high r d (m+1)))
      (x:=(solve q t t).val) (y:=(solve q t (.app t)).val) (by rw [eq];exact neq)
    exact ⟨w,by rw [k];exact b,u,v⟩
  have k : state (core r d (m+1)) (solve q t t).val ≠
      state (core r d (m+1)) (solve q t (.app t)).val := by
    intro e
    have n1 := hidden p s f (prefix_refl _)
    have n2 := hidden p z g (prefix_app_right (prefix_refl _))
    apply neq
    apply (SuffixSharp.sufficient h _ _).mp
    apply (peel p).mpr
    exact .inr ⟨fun ⟨w,l',z⟩=>n1 _ (Nat.le_of_eq l') z,
      fun ⟨w,l',z⟩=>n2 _ (Nat.le_of_eq l') z,forward (computed ..) e⟩
  obtain ⟨w,l',b,c⟩ := outside (computed ..) (end_layer (computed ..) v) k
  exact ⟨w,Nat.le_of_eq l'.symm,b,c⟩

theorem fail (h : ¬Horizon r d m) :
    ∃ x y : Slot (core r d m), Collision r d m x.val y.val := by
  have p := computed r d m
  have p' := computed r d (m+1)
  obtain ⟨a,e⟩ := gap p p'
  rcases prefix_next_dichotomy (span r d m) a with g|g
  · exact ⟨_,_,gap_pair p p' e g (fun u=>h (.inr u))⟩
  have l := (SuffixSharp.exact_gap e).mpr (prefix_trans_body (prefix_app_right (prefix_refl _)) g)
  rcases prefix_next_dichotomy (core r d m) (span r d m) with z|z
  · exact False.elim (h (.inl z))
  exact ⟨_,_,end_pair l p z⟩

theorem check (r d : Body) (m : Nat) : Horizon r d m ∨ ¬Horizon r d m := by
  rcases prefix_next_dichotomy (core r d m) (span r d m) with z|z
  · exact .inl (.inl z)
  cases bodyEq (core r d (m+1)) .x with
  | isTrue t => exact .inl (.inr t)
  | isFalse t => exact .inr (fun g=>g.elim (impossible z) t)

theorem short (h : Collision r d m x y) : Short r d m x y :=
  fun w g=>⟨fun p=>False.elim (h.1 w g p),fun p=>False.elim (h.2.1 w g p)⟩

theorem apart (h : Collision r d m x y) : ¬Future r d 0 x y := by
  obtain ⟨w,_,f,g⟩ := h.2.2
  exact fun z=>g ((z w (Nat.zero_le _)).mp f)

theorem exact_horizon (r d : Body) (m : Nat) :
    (∀ x y, Short r d m x y → Future r d 0 x y) ↔ Horizon r d m := by
  refine ⟨?_,fun h _ _=>enough h⟩
  intro g
  rcases check r d m with h|h
  · exact h
  obtain ⟨x,y,b⟩ := fail h
  exact False.elim (apart b (g _ _ (short b)))

#print axioms end_pair
#print axioms fail
#print axioms short
#print axioms apart
#print axioms exact_horizon

-- The collision is reachable even after fixing any valid starting
-- prefix and an arbitrary lower bound on complete input value.
theorem preserve (c : Collision r d m x y) {a b : Body}
    (e : Future r d 0 x a) (f : Future r d 0 y b) : Collision r d m a b := by
  obtain ⟨w,l,g,u⟩ := c.2.2
  exact ⟨fun z k i=>c.1 z k ((e _ (Nat.zero_le _)).mpr i),
    fun z k i=>c.2.1 z k ((f _ (Nat.zero_le _)).mpr i),
    w,l,(e _ (Nat.zero_le _)).mp g,fun h=>u ((f _ (Nat.zero_le _)).mpr h)⟩

theorem prefixed (h : ¬ Horizon r d m) (a : Lead r) (p : List (Letter r)) (b : Body) :
    ∃ w z, PrefixLE b (value a (w ++ p)) ∧ PrefixLE b (value a (z ++ p)) ∧
    Collision r d m (value a (w ++ p)) (value a (z ++ p)) := by
  obtain ⟨x,y,c⟩ := fail h
  obtain ⟨w,u,e⟩ := SuffixMachine.reach a p b d x.val
  obtain ⟨z,v,f⟩ := SuffixMachine.reach a p b d y.val
  exact ⟨w,z,u,v,preserve c e f⟩

theorem labels (s : Ready r d j) (t : Ready r d k) (x y : Body) :
    UpTo s t (classify r d 0 j x) (classify r d 0 k y) m ↔ Short r d m x y := by
  have e (n : Nat) (g : Ready r d n) (z : Body) (w : List (Letter r)) :
      run (machine g).edge (classify r d 0 n z) w = (machine g).accept ↔
          FactorsInto (.app d) (run digit z w) := by
    change run (SuffixDecode.edge r d n) _ _ = classify _ _ _ _ .x ↔ _
    rw [SuffixSharp.walk g]
    exact SuffixSharp.accepts g _
  exact ⟨fun h w l=>(e _ s _ w).symm.trans ((h w l).trans (e _ t _ w)),
    fun h w l=>(e _ s _ w).trans ((h w l).trans (e _ t _ w).symm)⟩

theorem criterion (s : Ready r d j) (t : Ready r d k) (m : Nat) :
    (∀ i a, UpTo s t i a m → send r d j k i=a) ↔ Horizon r d m := by
  constructor
  · intro h
    apply (exact_horizon ..).mp
    intro x y l
    apply (SuffixSharp.complete t _ _).mpr
    exact (SuffixRelabel.natural s t x).symm.trans (h _ _ ((labels s t _ _).mpr l))
  intro h i a g
  have e := enough (x:=SuffixDecode.decode r d j i) (y:=SuffixDecode.decode r d k a) h
    (fun w l=>(SuffixRelabel.reads s i w).symm.trans ((g w l).trans (SuffixRelabel.reads t a w)))
  exact ((SuffixSharp.complete t _ _).mp e).trans (SuffixSharp.decode_ok t a).2

theorem state_test (s : Ready r d j) (m : Nat) :
    (∀ i a, UpTo s s i a m → i=a) ↔ Horizon r d m := by
  apply Iff.trans _ (criterion s s m)
  exact ⟨fun h i a g=>(SuffixRelabel.identity s i).trans (h i a g),
    fun h i a g=>(SuffixRelabel.identity s i).symm.trans (h i a g)⟩

theorem later (h : Horizon r d m) (l : m≤n) : Horizon r d n :=
  (exact_horizon ..).mp fun _ _ e=>enough h fun w k=>e w (Nat.le_trans k l)

theorem wide (h : Valid r d m) : Horizon r d m :=
  .inl (prefix_trans_body (prefix_app_right (prefix_refl _)) (end_layer (computed ..) h))

def yes (r d : Body) (m : Nat) : Decidable (Horizon r d m) :=
  if h : rank (core r d m) ≤ rank (span r d m) then isTrue (.inl ((rank_iff ..).mpr h))
  else match bodyEq (core r d (m+1)) .x with
    | isTrue e => isTrue (.inr e)
    | isFalse e => isFalse (fun z=>z.elim (fun k=>h ((rank_iff ..).mp k)) e)

def first (r d : Body) (m : Nat) : (fuel : Nat) → Valid r d (m+fuel) →
    {n : Nat // Horizon r d n ∧ ∀ i, m≤i → Horizon r d i → n≤i}
  | 0,h => ⟨m,wide h,fun _ k _=>k⟩
  | n+1,h =>
    match yes r d m with
    | isTrue t => ⟨m,t,fun _ k _=>k⟩
    | isFalse e =>
      let b := first r d (m+1) n (by rw [Nat.succ_add];exact h)
      ⟨b.val,b.property.1,fun i k l=> b.property.2 i
        (Nat.lt_of_le_of_ne k (fun z=>e (show Horizon r d m from z.symm ▸ l))) l⟩

def length (r d : Body) := (first r d 0 (rank d) (SuffixStop.high r d 0)).val

theorem least (s : Ready r d j) (m : Nat) :
    length r d ≤ m ↔ ∀ i a, UpTo s s i a m → i=a := by
  have h := (first r d 0 (rank d) (SuffixStop.high r d 0)).property
  apply Iff.trans _ (state_test s m).symm
  exact ⟨later h.1,fun f=>h.2 m (Nat.zero_le _) f⟩

#print axioms preserve
#print axioms prefixed
#print axioms labels
#print axioms criterion
#print axioms state_test
#print axioms later
#print axioms first
#print axioms length
#print axioms least


-- Positive optimum is attained by a pair after any prescribed prefix,
-- not merely the negation of a universal test at a smaller depth.
private theorem ask (r d : Body) (n : Nat) (x : Body) :
    Sees r d n x ∨ Blind r d n x := by
  have p := computed r d n
  obtain ⟨s,h⟩ := slot (core r d n) (substituteArrow (span r d n) x)
  rcases prefix_next_dichotomy (span r d n) s.val with t|t
  · exact .inr (hidden p s h t)
  exact .inl ((interval_test p _ h).mpr t)

theorem at_limit (h : Horizon r d (m+1)) (c : Collision r d m x y) :
    ∃ w : List (Letter r), w.length=m+1 ∧
      ¬ (FactorsInto (.app d) (run digit x w) ↔ FactorsInto (.app d) (run digit y w)) := by
  have no (w : List (Letter r)) (e : w.length=m+1)
      (a : FactorsInto (.app d) (run digit x w))
      (b : FactorsInto (.app d) (run digit y w)) : False := by
    apply apart c
    intro z _
    rcases Nat.le_total z.length m with l|l
    · exact short c z l
    rcases Nat.eq_or_lt_of_le l with f|f
    · exact short c z (Nat.le_of_eq f.symm)
    exact forward (computed ..) (reflect_hit (computed ..) w e a b) z f
  rcases ask r d (m+1) x with ⟨w,e,a⟩|a
  · exact ⟨w,e,fun z=>no w e a (z.mp a)⟩
  rcases ask r d (m+1) y with ⟨w,e,b⟩|b
  · exact ⟨w,e,fun z=>no w e (z.mpr b) b⟩
  exact False.elim (apart c (enough h
    (fun w g=>⟨fun z=>False.elim (a w g z),fun z=>False.elim (b w g z)⟩)))

theorem attained (e : length r d = m+1) (a : Lead r) (p : List (Letter r)) (b : Body) :
    ∃ w z, PrefixLE b (value a (w ++ p)) ∧ PrefixLE b (value a (z ++ p)) ∧
    Blind r d m (value a (w ++ p)) ∧ Blind r d m (value a (z ++ p)) ∧
    ∃ v : List (Letter r), v.length=length r d ∧
      ¬ (FactorsInto (.app d) (run digit (value a (w ++ p)) v) ↔
         FactorsInto (.app d) (run digit (value a (z ++ p)) v)) := by
  have k := (first r d 0 (rank d) (SuffixStop.high r d 0)).property
  have eq : Horizon r d (m+1) := by rw [←e];exact k.1
  have no : ¬Horizon r d m :=
    fun h=>Nat.lt_irrefl m (Nat.le_trans (Nat.le_of_eq e.symm) (k.2 m (Nat.zero_le _) h))
  obtain ⟨w,z,l,o,c⟩ := prefixed no a p b
  obtain ⟨v,y,f⟩ := at_limit eq c
  exact ⟨w,z,l,o,c.1,c.2.1,v,y.trans e.symm,f⟩

#print axioms at_limit
#print axioms attained

-- Opposite inequalities, so neither depth can serve as the other.
set_option maxRecDepth 10000 in
theorem separate :
    let r := PrimeOrbit.body 8
    let d := PrimeOrbit.body 15
    let e := PrimeOrbit.body 9
    SuffixSharp.depth r d = 1 ∧ length r d = 2 ∧
    SuffixSharp.depth r e = 1 ∧ length r e = 0 := ⟨rfl,rfl,rfl,rfl⟩
#print axioms separate
end FreeProofAction.SuffixHorizon
