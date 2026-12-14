import SuffixStop
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Exact semantic stopping: a length-j terminal reading may use the
   entire residue modulo Q_j iff the accessible offset range covers
   Q_j − Q_(j+1). This need not be a stationary modulus or full width. -/
namespace FreeProofAction.SuffixSharp
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount SuffixEuclid
open SuffixMachine (Valid code)
open SuffixStop (Stable)
open RadixPhase (base)
variable {r d q t u v a b x y : Body} {j k n : Nat}

def Ready (r d : Body) (j : Nat) :=
  rank (core r d j) - rank (core r d (j+1)) ≤ rank (span r d j)

def Full (r d : Body) (j : Nat) :=
  ∀ x y, Future r d j x y ↔ state (core r d j) x = state (core r d j) y

theorem exact_gap (e : splice a (core r d (j+1)) = core r d j) :
    Ready r d j ↔ PrefixLE a (span r d j) := by
  unfold Ready
  rw [count_gap e]
  exact (rank_iff ..).symm

-- When the gap exceeds T, the offsets T and T+Q' are both invisible.
-- Their preimages agree on all later suffixes but differ modulo Q.
theorem miss (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    (e : splice a u = q) (h : Lt t a) :
    ∃ x y : Slot q, Future r d j x.val y.val ∧ x≠y := by
  have l : PrefixLE (splice t (.app u)) q := by
    obtain ⟨w,g⟩ := h
    exact ⟨w,by rw [splice_right_app];change splice (splice (.app t) u) w=q;rw [splice_assoc,splice_comm u w,←splice_assoc,g,e]⟩
  let s : Slot q := ⟨t,prefix_trans_body ⟨.app u,rfl⟩ l⟩
  let z : Slot q := ⟨_,l⟩
  let X := solve q t s.val
  let Y := solve q t z.val
  have f : Req q t X.val s.val := solve_ok p _
  have g : Req q t Y.val z.val := solve_ok p _
  have gr := mod_iff p p'
  have eq : state u s.val = state u z.val :=
    ((BinaryPhase.difference _ _).mpr (factors_refl_body _)).symm
  have late := forward p' ((congruent gr.1 gr.2 f g).mpr eq)
  refine ⟨X,Y,(peel p).mpr (.inr ⟨?_,?_,late⟩),?_⟩
  · exact fun hh=>impossible ((interval_test p s f).mp hh) (prefix_refl t)
  · exact fun hh=>impossible ((interval_test p z g).mp hh) ⟨.app u,rfl⟩
  intro eq
  have v1 := (slot_eq p (s:=s) (w:=z) f g).mp (congrArg (fun b:Slot q=>state q b.val) eq)
  exact no_proper_append t u (congrArg Subtype.val v1.symm)

theorem necessary (h : Full r d j) : Ready r d j := by
  obtain ⟨a,e⟩ := gap (computed r d j) (computed r d (j+1))
  apply (exact_gap e).mpr
  rcases prefix_next_dichotomy a (span r d j) with z|z
  · exact z
  obtain ⟨x,y,l,n⟩ := miss (computed ..) (computed ..) e z
  exact False.elim (n ((reaches x).symm.trans (((h _ _).mp l).trans (reaches y))))

private theorem join (g : PrefixLE a t) (h : PrefixLE b x) : PrefixLE (splice a b) (splice t x) := by
  obtain ⟨s,e⟩ := g
  obtain ⟨z,f⟩ := h
  exact ⟨splice s z,by rw [splice_assoc,←splice_assoc b,splice_comm b s,
    splice_assoc s,←splice_assoc a,e,f]⟩

-- A proper modulus drop is by a factor at least two. Thus covering
-- its gap forces full width one layer later in every allowed base.
theorem near (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    (e : splice a u=q) (g : PrefixLE a t) (h : a≠.x) : Valid r d (j+1) := by
  have m : FactorsInto (.app u) a := by
    apply factor_suffix_body (b:=.app q) _ (factors_refl_body _) (mod_iff p p').1
    rw [splice_comm,splice_right_app,e]
  have l := join g (prefix_trans_body (factor_prefix_of_nonzero m h) g)
  rw [splice_right_app,e] at l
  have z : PrefixLE (.app q) (substituteArrow (base r) t) :=
    prefix_trans_body l ⟨substituteArrow r t,splice_assoc ..⟩
  obtain ⟨s,k⟩ := z
  let c := bodyGCD (.app d) (width r j)
  refine ⟨substituteArrow c s,?_⟩
  rw [width,←p.stretch,←substitute_assoc,scale_comm (base r),substitute_assoc,←k,
    mul_splice_right_body,p.modulus]

theorem full_width (h : Valid r d j) : Full r d j := by
  intro x y
  refine ⟨?_,forward (computed ..)⟩
  intro f
  have w := (SuffixMachine.code_ok r d j 0 h x y).mp f
  exact ((size _).2 _).symm.trans ((congrArg (place _) w).trans ((size _).2 _))

theorem step (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    (e : splice a u=q) (g : PrefixLE a t)
    (k : ∀ x y, Future r d (j+1) x y → state u x=state u y)
    (h : Future r d j x y) : state q x = state q y := by
  rcases (peel p).mp h with s|s
  · exact s
  obtain ⟨i,f⟩ := slot q (substituteArrow t x)
  obtain ⟨w,l⟩ := slot q (substituteArrow t y)
  have lower (b : Slot q) (z : Body) (p1 : Req q t z b.val) (n : ¬Sees r d j z) : PrefixLE a b.val := by
    rcases prefix_next_dichotomy t b.val with b1|b1
    · exact prefix_trans_body g b1
    exact False.elim (n ((interval_test p _ p1).mpr b1))
  have v1 := mod_iff p p'
  have eq := (congruent v1.1 v1.2 f l).mp (k _ _ s.2.2)
  exact (slot_eq p (s:=i) (w:=w) f l).mpr (band_eq e (lower _ _ f s.1) (lower _ _ l s.2.1) eq)

theorem advance (h : Ready r d j) : Stable r d j ∨ Valid r d (j+1) := by
  obtain ⟨a,e⟩ := gap (computed r d j) (computed r d (j+1))
  cases a with
  | x => exact .inl e.symm
  | app a => exact .inr (near (computed ..) (computed ..) e ((exact_gap e).mp h) (fun z=>nomatch z))

theorem sufficient (h : Ready r d j) : Full r d j := by
  rcases advance h with z|z
  · exact SuffixStop.future z
  obtain ⟨a,e⟩ := gap (computed r d j) (computed r d (j+1))
  exact fun _ _=>⟨step (computed ..) (computed ..) e ((exact_gap e).mp h)
    (fun x y=>(full_width z x y).mp),forward (computed ..)⟩

theorem criterion (r d : Body) (j : Nat) : Full r d j ↔ Ready r d j :=
  ⟨necessary,sufficient⟩

theorem later (h : Ready r d j) (l : j≤k) : Ready r d k := by
  rcases Nat.eq_or_lt_of_le l with e|g
  · rw [←e];exact h
  rcases advance h with s|w
  · exact necessary (SuffixStop.future (SuffixStop.stationary s l).2)
  exact necessary (full_width (SuffixStop.late w g))

theorem all_later (r d : Body) (j : Nat) :
    Full r d j ↔ ∀ k, j≤k → Ready r d k :=
  ⟨fun h _ g=>later (necessary h) g,fun h=>sufficient (h _ (Nat.le_refl _))⟩

#print axioms miss
#print axioms necessary
#print axioms near
#print axioms full_width
#print axioms step
#print axioms advance
#print axioms sufficient
#print axioms criterion
#print axioms later
#print axioms all_later

-- First layer that permits a bare terminal residue. This is a semantic
-- test on the suffix language, not a claim about computation time.
def first (r d : Body) (j : Nat) : (fuel : Nat) → Valid r d (j+fuel) →
    {m : Nat // Ready r d m ∧ ∀ i, j≤i → Ready r d i → m≤i}
  | 0,h => ⟨j,necessary (full_width h),fun _ k _=>k⟩
  | n+1,h =>
    if e : rank (core r d j) - rank (core r d (j+1)) ≤ rank (span r d j) then
      ⟨j,e,fun _ k _=>k⟩
    else
      let b := first r d (j+1) n (by rw [Nat.succ_add];exact h)
      ⟨b.val,b.property.1,fun i k l=> b.property.2 i
        (Nat.lt_of_le_of_ne k (fun z=>e (show Ready r d j from z.symm ▸ l))) l⟩

def depth (r d : Body) := (first r d 0 (rank d) (SuffixStop.high r d 0)).val

theorem least (r d : Body) (j : Nat) : depth r d ≤ j ↔ Full r d j := by
  have k := (first r d 0 (rank d) (SuffixStop.high r d 0)).property
  exact ⟨fun h=>sufficient (later k.1 h),fun f=>k.2 j (Nat.zero_le _) (necessary f)⟩

theorem earlier (r d : Body) : depth r d ≤ (SuffixStop.depth r d).val := by
  apply (least ..).mpr
  rcases (SuffixStop.depth r d).property with s|v
  · exact SuffixStop.future s
  exact full_width v

-- All layers preceding a ready terminal can reuse the original tags.
theorem exact_code (h : Ready r d (j+k)) (x y : Body) :
    Future r d j x y ↔ code r d j k x = code r d j k y := by
  induction k generalizing j x y with
  | zero =>
    apply (sufficient h x y).trans
    exact ⟨congrArg index,fun e=> ((size _).2 _).symm.trans
      ((congrArg (place _) e).trans ((size _).2 _))⟩
  | succ k ih =>
    have p : Ready r d (j+1+k) := by rw [Nat.succ_add];exact h
    exact SuffixMachine.tag_ok (computed r d j) (computed r d (j+1)) (ih p) _ _

theorem exact_count (h : Ready r d (j+k)) : Exact r d j (Fin (count r d j k)) := by
  induction k generalizing j with
  | zero =>
    let q := core r d j
    refine ⟨fun x i=>state q x=place q i,fun x=>⟨index (state q x),((size q).2 _).symm⟩,
      fun i=>⟨(place q i).val,reaches _⟩,?_⟩
    intro x y i l e f
    apply (sufficient h x y).trans
    change state q x=state q y ↔ i=l
    rw [e,f]
    exact ⟨fun g=> ((size q).1 i).symm.trans ((congrArg index g).trans ((size q).1 l)),congrArg (place q)⟩
  | succ k ih =>
    exact layer (computed r d j) (computed r d (j+1)) (ih (by rw [Nat.succ_add];exact h))

#print axioms first
#print axioms depth
#print axioms least
#print axioms earlier
#print axioms exact_code
#print axioms exact_count

-- Decimal 16: direct proof that the earlier sufficient rule misses
-- the earliest semantically complete residue layer.
private def ten := PrimeOrbit.body 8
private def sixteen := PrimeOrbit.body 15
set_option maxRecDepth 10000 in
theorem example16 : depth ten sixteen = 1 ∧ (SuffixStop.depth ten sixteen).val = 2 ∧
    Full ten sixteen 1 ∧ ¬ Full ten sixteen 0 := by
  have d : depth ten sixteen = 1 := rfl
  exact ⟨d,rfl,(least ..).mp (Nat.le_of_eq d),fun g=> Nat.not_succ_le_zero 0
    (Nat.le_trans (Nat.le_of_eq d.symm) ((least ..).mpr g))⟩
#print axioms example16
end FreeProofAction.SuffixSharp
