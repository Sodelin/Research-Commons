import VisibleSuffix
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Exact classifier for all suffix tests: reserve each offset below
   min(T,Q-Q'), pass the other observations to the next-length classifier.
   Representatives exist and every code is used, with no quotient type.
   At T ≥ Q every residue is visible, terminating the refinement. -/
namespace FreeProofAction.SuffixLayer
open ActionPrimes VisibleSuffix
open BinaryPhase (difference)
open RadixPhase (base digit run Letter)
variable {r d q t u v x y a b c z : Body} {j : Nat}

def Req (q t x s : Body) := FactorsInto (.app q) (splice s (substituteArrow t x))

theorem mod_iff (p : Profile r d j q t) (p' : Profile r d (j+1) u v) :
    FactorsInto (.app u) (.app q) ∧
      ∀ n, FactorsInto (.app u) (substituteArrow t n) ↔ FactorsInto (.app u) n := by
  constructor
  · apply (adjacent p p' _).mpr
    exact ⟨_,scale_comm _ _⟩
  intro n
  apply (adjacent p p' _).trans
  rw [←substitute_assoc,scale_comm (base r),substitute_assoc]
  exact (cancel p _).trans (adjacent p p' n).symm

theorem times {z : Body}
    (k : ∀ n, FactorsInto (.app z) (substituteArrow t n) ↔ FactorsInto (.app z) n) :
    state z (substituteArrow t x) = state z (substituteArrow t y) ↔ state z x = state z y := by
  have f (a b : Body) : state z (substituteArrow t (splice a b)) =
      state z (substituteArrow t a) ↔ state z (splice a b) = state z a := by
    rw [mul_splice_right_body]
    exact (difference _ _).trans ((k b).trans (difference _ _).symm)
  rcases cut_compare x y with ⟨w,e⟩|⟨w,e⟩
  · rw [←(cut_iff_splice _ _ _).mp e]
    exact ⟨fun g=>((f _ _).mp g.symm).symm,fun g=>((f _ _).mpr g.symm).symm⟩
  rw [←(cut_iff_splice _ _ _).mp e]
  exact f _ _

theorem congruent (f : FactorsInto (.app z) (.app q))
    (k : ∀ n, FactorsInto (.app z) (substituteArrow t n) ↔ FactorsInto (.app z) n)
    (h : Req q t x a) (l : Req q t y b) :
    state z x = state z y ↔ state z a = state z b := by
  have h1 := factors_trans f h
  have h2 := factors_trans f l
  apply (times k).symm.trans
  constructor
  · intro e
    have h3 := (transfer e _).mp h1
    rw [splice_comm] at h3 h2
    exact shifted h3 h2
  intro e
  rw [splice_comm] at h1
  have h3 := (transfer e _).mp h1
  rw [splice_comm] at h3
  exact shifted h3 h2

theorem slot_eq (p : Profile r d j q t) {s w : Slot q}
    (h : Req q t x s.val) (l : Req q t y w.val) :
    state q x = state q y ↔ s = w := by
  apply (congruent (factors_refl_body _) (cancel p) h l).trans
  rw [reaches,reaches]

theorem gap (p : Profile r d j q t) (p' : Profile r d (j+1) u v) :
    ∃ a, splice a u = q := by
  have f := factor_prefix_of_nonzero (mod_iff p p').1 (fun z=>nomatch z)
  obtain ⟨a,e⟩ := prefix_strip_app_body f
  exact ⟨a,(splice_comm ..).trans e⟩

theorem band_eq (e : splice a u = q) {s w : Slot q}
    (g : PrefixLE a s.val) (l : PrefixLE a w.val)
    (k : state u s.val = state u w.val) : s=w := by
  have decomp (b : Slot q) (h : PrefixLE a b.val) :
      ∃ i : Slot u, splice a i.val=b.val := by
    obtain ⟨i,f⟩ := h
    obtain ⟨v,c⟩ := b.property
    have z : PrefixLE i u := ⟨v,suffix_unique (by rw [←splice_assoc,f,c]) e⟩
    exact ⟨⟨i,z⟩,f⟩
  obtain ⟨i,ci⟩ := decomp s g
  obtain ⟨m,cm⟩ := decomp w l
  rw [←ci,←cm] at k
  have w1 : state u i.val = state u m.val := by
    apply (residual _ _ _).mpr
    intro c
    obtain ⟨n,h⟩ := slot u a
    have j1 (b : Body) : state u (splice (splice c n.val) (splice a b)) = state u (splice c b) := by
      have h2 : state u (splice b (splice n.val a)) = state u b := (difference _ _).mpr h
      rw [splice_assoc,←splice_assoc n.val,splice_comm (splice n.val a)]
      unfold state at *
      rw [interpret_splice,interpret_splice tick (home u) c b,h2]
    have eq := (j1 i.val).symm.trans (Eq.trans
      (show state u (splice (splice c n.val) (splice a i.val)) =
          state u (splice (splice c n.val) (splice a m.val)) from by
        unfold state at *
        rw [interpret_splice,interpret_splice tick (home u) (splice c n.val) (splice a m.val),k])
      (j1 m.val))
    exact (observe _ _).symm.trans (by rw [eq];exact observe _ _)
  rw [reaches,reaches] at w1
  apply Subtype.ext; rw [←ci,←cm,w1]

#print axioms mod_iff
#print axioms congruent
#print axioms slot_eq
#print axioms gap
#print axioms band_eq

def Exact (r d : Body) (j : Nat) (A : Type) : Prop :=
  ∃ L : Body → A → Prop, (∀ x, ∃ i, L x i) ∧ (∀ i, ∃ x, L x i) ∧
    ∀ x y i k, L x i → L y k → (Future r d j x y ↔ i=k)

def added (q t u : Body) := min (rank t) (rank q - rank u)

theorem count_gap (e : splice a u = q) : rank q - rank u = rank a := by
  rw [←e]
  clear e
  induction u with
  | x => rw [splice_zero_right];rfl
  | app u ih => rw [splice_right_app,rank,rank,Nat.succ_sub_succ];exact ih

theorem reserve_iff (e : splice a u = q) :
    rank z < added q t u ↔ Lt z t ∧ Lt z a := by
  unfold added
  rw [count_gap e]
  have v (k : Body) : rank z < rank k ↔ Lt z k := (rank_iff (.app z) _).symm
  rcases Nat.lt_or_ge (rank a) (rank t) with hh|h
  · rw [Nat.min_def,if_neg (Nat.not_le_of_lt hh)]
    exact ⟨fun b=>⟨(v _).mp (Nat.lt_of_lt_of_le b (Nat.le_of_lt hh)),(v _).mp b⟩,fun b=>(v _).mpr b.2⟩
  · rw [Nat.min_eq_left h]
    exact ⟨fun b=>⟨(v _).mp b,(v _).mp (Nat.lt_of_lt_of_le b h)⟩,fun b=>(v _).mpr b.1⟩

theorem survivor (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    (e : splice a u = q) (x : Body) :
    ∃ y, ∃ s : Slot q, Req q t y s.val ∧ ¬rank s.val < added q t u ∧ Future r d (j+1) x y := by
  obtain ⟨b,g⟩ := slot u (substituteArrow t x)
  have l : PrefixLE (splice a b.val) q := by
    obtain ⟨w,h⟩ := b.property
    exact ⟨w,by rw [splice_assoc,h,e]⟩
  let s : Slot q := ⟨_,l⟩
  obtain ⟨c,k⟩ := all_slots p s
  have m : FactorsInto (.app u) a := by
    apply factor_suffix_body (b:=.app q) _ (factors_refl_body _) (mod_iff p p').1
    rw [splice_comm,splice_right_app,e]
  have z : FactorsInto (.app u) (splice s.val (substituteArrow t x)) := by
    change FactorsInto _ (splice (splice a b.val) _)
    rw [splice_assoc]; exact factor_splice_body m g
  exact ⟨c.val,s,k,fun h=>impossible ((reserve_iff e).mp h).2 ⟨b.val,rfl⟩,
    forward p' ((times (mod_iff p p').2).mp (shifted z (factors_trans (mod_iff p p').1 k)))⟩

theorem survivors (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    (e : splice a u = q) {s w : Slot q}
    (h : Req q t x s.val) (l : Req q t y w.val)
    (ns : ¬rank s.val < added q t u) (nw : ¬rank w.val < added q t u) :
    Future r d j x y ↔ Future r d (j+1) x y := by
  refine ⟨fun k b i=> k b (Nat.le_of_succ_le i),?_⟩
  intro f
  have hit (i : Slot q) (m : Body) (g : Req q t m i.val)
      (n : ¬rank i.val < added q t u) (b : Sees r d j m) :
      PrefixLE a i.val ∧ PrefixLE a t := by
    have v := (interval_test p i g).mp b
    rcases prefix_next_dichotomy a i.val with k|k
    · exact ⟨k,prefix_trans_body k (prefix_trans_body (prefix_app_right (prefix_refl _)) v)⟩
    exact False.elim (n ((reserve_iff e).mpr ⟨v,k⟩))
  have advance (x : Body) (b : Sees r d j x) : Sees r d (j+1) x := by
    obtain ⟨w,m,g⟩ := b
    refine ⟨RadixReader.zero r::w,congrArg Nat.succ m,?_⟩
    change FactorsInto (.app d) (substituteArrow (base r) (run digit x w))
    rw [scale_comm];exact factor_scale_right_body g _
  have force (b : PrefixLE a t) (i : Slot q) (n : ¬rank i.val < added q t u) : PrefixLE a i.val := by
    rcases prefix_next_dichotomy a i.val with k|k
    · exact k
    exact False.elim (n ((reserve_iff e).mpr ⟨prefix_trans_body k b,k⟩))
  have strong (m : state u x = state u y) (b : PrefixLE a t) : Future r d j x y := by
    have z := (congruent (mod_iff p p').1 (mod_iff p p').2 h l).mp m
    exact forward p ((slot_eq p h l).mpr (band_eq e (force b s ns) (force b w nw) z))
  rcases (peel p').mp f with k|k
  · rcases prefix_next_dichotomy a t with b|b
    · exact strong k b
    have nn : ¬ PrefixLE a t := impossible b
    exact (peel p).mpr (.inr ⟨fun g=>nn (hit s x h ns g).2,fun g=>nn (hit w y l nw g).2,f⟩)
  exact (peel p).mpr (.inr ⟨fun g=>k.1 (advance _ g),fun g=>k.2.1 (advance _ g),f⟩)

#print axioms count_gap
#print axioms reserve_iff
#print axioms survivor
#print axioms survivors

variable {A : Type}
def labels (q t u : Body) (L : Body → A → Prop) (x : Body) :
    Sum (Fin (added q t u)) A → Prop
  | .inl i => ∃ s : Slot q, Req q t x s.val ∧ rank s.val=i.val
  | .inr i => ∃ s : Slot q, Req q t x s.val ∧ ¬rank s.val < added q t u ∧ L x i

theorem grow (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    (old : Exact r d (j+1) A) : Exact r d j (Sum (Fin (added q t u)) A) := by
  obtain ⟨a,e⟩ := gap p p'
  obtain ⟨L,dom,cod,iff⟩ := old
  refine ⟨labels q t u L,?_,?_,?_⟩
  · intro x
    obtain ⟨s,h⟩ := slot q (substituteArrow t x)
    rcases Nat.lt_or_ge (rank s.val) (added q t u) with yes|no
    · exact ⟨.inl ⟨_,yes⟩,s,h,rfl⟩
    obtain ⟨i,m⟩ := dom x
    exact ⟨.inr i,s,h,Nat.not_lt_of_ge no,m⟩
  · intro i
    cases i with
    | inl i =>
      have b : i.val < rank (.app q) := by
        have z : added q t u ≤ rank a := by
          unfold added
          rw [count_gap e,Nat.min_def]
          split
          next w => exact w
          next => exact Nat.le_refl _
        have l := Nat.lt_of_lt_of_le i.isLt z
        exact Nat.lt_of_lt_of_le l ((rank_iff ..).mp (prefix_app_right ⟨u,e⟩))
      let s := place q ⟨i.val,b⟩
      obtain ⟨x,h⟩ := all_slots p s
      exact ⟨x.val,s,h,congrArg Fin.val ((size q).1 ⟨i.val,b⟩)⟩
    | inr i =>
      obtain ⟨x,h⟩ := cod i
      obtain ⟨y,s,l,b,k⟩ := survivor p p' e x
      obtain ⟨o,m⟩ := dom y
      have z := (iff x y i o h m).mp k
      rw [z]
      exact ⟨y,s,l,b,m⟩
  have force {x y : Body} {s w : Slot q} (a1 : Req q t x s.val) (a2 : Req q t y w.val)
      (b : rank s.val < added q t u) (f : Future r d j x y) : s=w := by
    have hit := (interval_test p s a1).mpr ((reserve_iff e).mp b).1
    rcases (peel p).mp f with h|h
    · exact (slot_eq p a1 a2).mp h
    exact False.elim (h.1 hit)
  intro x y i k g h
  cases i <;> cases k
  · next i k =>
      obtain ⟨s,b,m⟩ := g
      obtain ⟨w,c,n⟩ := h
      constructor
      · intro f
        have z := force b c (m.symm ▸ i.isLt) f
        rw [z] at m
        exact congrArg Sum.inl (Fin.ext (m.symm.trans n))
      intro eq
      have z := Sum.inl.inj eq
      rw [z] at m
      have w1 : s=w := ((size q).2 s).symm.trans
        ((congrArg (place q) (Fin.ext (m.trans n.symm))).trans ((size q).2 w))
      exact forward p ((slot_eq p b c).mpr w1)
  · next i k =>
      obtain ⟨s,b,m⟩ := g
      obtain ⟨w,c,n,_⟩ := h
      refine ⟨?_,fun l=>nomatch l⟩
      intro f
      have z := force b c (m.symm ▸ i.isLt) f
      rw [z] at m
      exact False.elim (n (m.symm ▸ i.isLt))
  · next i k =>
      obtain ⟨s,b,m,_⟩ := g
      obtain ⟨w,c,n⟩ := h
      refine ⟨?_,fun l=>nomatch l⟩
      intro f
      have z := force c b (n.symm ▸ k.isLt) (fun w v => (f w v).symm)
      rw [z] at n
      exact False.elim (m (n.symm ▸ k.isLt))
  next i k =>
    obtain ⟨s,b,m,g⟩ := g
    obtain ⟨w,c,n,h⟩ := h
    apply (survivors p p' e b c m n).trans
    apply (iff _ _ _ _ g h).trans
    exact ⟨congrArg Sum.inr,Sum.inr.inj⟩

#print axioms grow

theorem terminal (p : Profile r d j q t) (b : PrefixLE (.app q) t) :
    Exact r d j (Fin (rank (.app q))) := by
  refine ⟨fun x i=> state q x = place q i,fun x=> ⟨index (state q x),((size q).2 _).symm⟩,
    fun i=> ⟨(place q i).val,reaches _⟩,?_⟩
  intro x y i k m n
  constructor
  · intro f
    have e : state q x = state q y := by
      rcases (peel p).mp f with h|h
      · exact h
      obtain ⟨s,g⟩ := slot q (substituteArrow t x)
      have lt : Lt s.val t := by
        obtain ⟨a,e⟩ := s.property
        exact prefix_trans_body ⟨a,congrArg Body.app e⟩ b
      exact False.elim (h.1 ((interval_test p s g).mpr lt))
    have z := congrArg index (m.symm.trans (e.trans n))
    rw [(size q).1,(size q).1] at z
    exact z
  intro h
  rw [h] at m
  exact forward p (m.trans n.symm)

private def combine (m n : Nat) : Sum (Fin m) (Fin n) → Fin (m+n)
  | .inl i => Fin.castAdd n i
  | .inr i => Fin.natAdd m i

private theorem full {m n : Nat} (i : Fin (m+n)) :
    ∃ s, combine m n s=i := by
  rcases Nat.lt_or_ge i.val m with l|l
  · exact ⟨.inl ⟨i.val,l⟩,Fin.ext rfl⟩
  have add {x : Nat} (h : m≤x) : ∃ z,m+z=x := by
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step _ ih => obtain ⟨z,e⟩ := ih;exact ⟨z+1,congrArg Nat.succ e⟩
  obtain ⟨z,e⟩ := add l
  have w := i.isLt
  rw [←e] at w
  exact ⟨.inr ⟨z,Nat.lt_of_add_lt_add_left w⟩,Fin.ext e⟩

private theorem inj {m n : Nat} (s z : Sum (Fin m) (Fin n))
    (e : combine m n s = combine m n z) : s=z := by
  have k := congrArg Fin.val e
  cases s <;> cases z
  · exact congrArg Sum.inl (Fin.ext k)
  · next i l =>
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right m l.val) (show m+l.val < m from
        Eq.mp (congrArg (fun a=>a<m) (show i.val=m+l.val from k)) i.isLt))
  · next i l =>
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right m i.val) (show m+i.val < m from
        Eq.mp (congrArg (fun a=>a<m) (show l.val=m+i.val from k.symm)) l.isLt))
  · next i l =>
      have cancel (m : Nat) {x y : Nat} (h : m+x=m+y) : x=y := by
        induction m with
        | zero => rw [Nat.zero_add,Nat.zero_add] at h;exact h
        | succ m ih =>
          rw [Nat.succ_add,Nat.succ_add] at h
          exact ih (Nat.succ.inj h)
      exact congrArg Sum.inr (Fin.ext (cancel m k))

theorem layer {n : Nat} (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    (old : Exact r d (j+1) (Fin n)) : Exact r d j (Fin (added q t u+n)) := by
  obtain ⟨L,l,h,k⟩ := grow p p' old
  refine ⟨fun x i=>∃ b,L x b ∧ combine _ _ b=i,?_,?_,?_⟩
  · intro x
    obtain ⟨b,a⟩ := l x
    exact ⟨_,b,a,rfl⟩
  · intro i
    obtain ⟨b,a⟩ := full i
    obtain ⟨x,f⟩ := h b
    exact ⟨x,b,f,a⟩
  rintro x y i z ⟨s,hs,rfl⟩ ⟨w,hw,rfl⟩
  exact (k x y s w hs hw).trans ⟨congrArg _,inj s w⟩

theorem decimal_twelve : Exact (PrimeOrbit.body 8) (PrimeOrbit.body 11) 0 (Fin 7) :=
  layer decimal.1 decimal.2.1 (layer decimal.2.1 decimal.2.2
    (terminal decimal.2.2 ⟨PrimeOrbit.body 22,rfl⟩))

#print axioms terminal
#print axioms layer
#print axioms decimal_twelve
end FreeProofAction.SuffixLayer
