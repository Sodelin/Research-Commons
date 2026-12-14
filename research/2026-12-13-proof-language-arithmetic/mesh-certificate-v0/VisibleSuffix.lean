import RadixReader
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Arbitrary radix B, modulus D, suffix length j. Profile encodes Q=D/g
   as .app q and T=B^j/g as t for g=gcd(D,B^j). A prefix x sees length j
   precisely if its required offset modulo Q is below T. Every residue
   is realized. Future compares all suffix lengths >= j; peel removes
   exactly one length without presupposing a minimized machine. -/
namespace FreeProofAction.VisibleSuffix
open ActionPrimes
open RadixPhase (base digit Letter run value Lead)
open BinaryPhase (difference)
variable {r d x y g t q s : Body} {j : Nat}

def width (r : Body) : Nat → Body
  | 0 => unit
  | j+1 => substituteArrow (base r) (width r j)

def Lt (x y : Body) := PrefixLE (.app x) y

theorem impossible {a b : Body} (l : Lt a b) (p : PrefixLE b a) : False := by
  obtain ⟨v,h⟩ := prefix_trans_body l p
  exact no_proper_append a v ((splice_right_app a v).trans h)

theorem stretch {a b : Body} (hg : g ≠ .x) :
    Lt (substituteArrow g a) (substituteArrow g b) ↔ Lt a b := by
  constructor
  · intro h
    rcases prefix_next_dichotomy b a with ⟨v,e⟩|k
    · exact False.elim (impossible h ⟨substituteArrow g v, by rw [←mul_splice_right_body,e]⟩)
    exact k
  rintro ⟨v,e⟩
  cases g with
  | x => exact False.elim (hg rfl)
  | app g =>
    refine ⟨splice g (substituteArrow (.app g) v),?_⟩
    rw [←e,mul_splice_right_body,←splice_assoc]
    have w : substituteArrow (.app g) (.app a) = splice (.app (substituteArrow (.app g) a)) g := by
      rw [scale_comm (.app g) (.app a),substituteArrow,scale_comm a,splice_comm (.app g),splice_right_app]
      rfl
    rw [w]

theorem place_digit (c : Letter r) (x t : Body) :
    Lt (digit c x) (substituteArrow (base r) t) ↔ Lt x t := by
  have lo : PrefixLE (substituteArrow (base r) x) (digit c x) := ⟨c.val,splice_comm ..⟩
  constructor
  · intro h
    exact (stretch (g:=base r) (fun q=>nomatch q)).mp
      (prefix_trans_body (show PrefixLE (.app (substituteArrow (base r) x)) (.app (digit c x))
       from by obtain ⟨v,e⟩ := lo; exact ⟨v,congrArg Body.app e⟩) h)
  rintro ⟨v,e⟩
  obtain ⟨u,b⟩ := c.property
  refine ⟨splice u (substituteArrow (base r) v),?_⟩
  rw [←e,mul_splice_right_body,scale_comm (base r) (.app x),substituteArrow,scale_comm x,
    ←splice_assoc]
  unfold digit
  have j : splice (.app (splice c.val (substituteArrow (base r) x))) u =
      splice (base r) (substituteArrow (base r) x) := by
    change Body.app (splice (splice c.val (substituteArrow (base r) x)) u) = _
    rw [splice_assoc,splice_comm (substituteArrow (base r) x),←splice_assoc,b]
    rfl
  rw [j]

def offset (w : List (Letter r)) := run digit .x w

theorem interval (r : Body) (j : Nat) (v : Body) :
    (∃ w : List (Letter r), w.length=j ∧ offset w=v) ↔ Lt v (width r j) := by
  induction j generalizing v with
  | zero =>
    constructor
    · rintro ⟨w,e,f⟩
      cases w with
      | nil => rw [←f];exact prefix_refl _
      | cons b w => exact False.elim (Nat.noConfusion e)
    intro h
    exact ⟨[],rfl,(prefix_zero_only (prefix_strip_app_body h)).symm⟩
  | succ j ih =>
    constructor
    · rintro ⟨w,e,f⟩
      cases w with
      | nil => exact False.elim (Nat.noConfusion e)
      | cons b w =>
        rw [←f]
        exact (place_digit b (offset w) _).mpr ((ih _).mp ⟨w,Nat.succ.inj e,rfl⟩)
    intro h
    obtain ⟨p,u,l,e,t⟩ := split_exists (.app r) v
    let c : Letter r := ⟨u,⟨l,(splice_comm u l).trans (Body.app.inj t)⟩⟩
    have f : digit c p = v := by
      change splice u (substituteArrow (base r) p) = v
      rw [splice_comm,scale_comm];exact e
    rw [←f] at h
    obtain ⟨w,g,z⟩ := (ih _).mpr ((place_digit c p _).mp h)
    exact ⟨c::w,congrArg Nat.succ g,(congrArg (digit c) z).trans f⟩

theorem formula (x : Body) (w : List (Letter r)) :
    run digit x w = splice (offset w) (substituteArrow (width r w.length) x) := by
  induction w with
  | nil => change x=splice x .x; exact (splice_zero_right x).symm
  | cons c w ih =>
    rw [run,ih,←RadixPhase.shift,List.length_cons,width,substitute_assoc]
    rfl

theorem positive (r : Body) (j : Nat) : width r j ≠ .x := by
  induction j with
  | zero => exact fun h=>nomatch h
  | succ j ih => exact applied_product_ne_x _ _ ih

#print axioms stretch
#print axioms place_digit
#print axioms interval
#print axioms formula
#print axioms positive

structure Profile (r d : Body) (j : Nat) (q t : Body) : Prop where
  modulus : substituteArrow (bodyGCD (.app d) (width r j)) (.app q) = .app d
  stretch : substituteArrow (bodyGCD (.app d) (width r j)) t = width r j

theorem profile (r d : Body) (j : Nat) : ∃ q t, Profile r d j q t := by
  obtain ⟨v,g⟩ := bodyGCD_dvd_left (.app d) (width r j)
  obtain ⟨t,h⟩ := bodyGCD_dvd_right (.app d) (width r j)
  cases v with
  | x => rw [mul_zero_right] at g;nomatch g
  | app q => exact ⟨q,t,g,h⟩

theorem reflect (hg : g ≠ .x) :
    FactorsInto (substituteArrow g x) (substituteArrow g y) ↔ FactorsInto x y := by
  constructor
  · rintro ⟨v,h⟩
    rw [substitute_assoc,scale_comm g,scale_comm g] at h
    exact ⟨v,scale_cancel_positive hg h⟩
  rintro ⟨v,h⟩
  exact ⟨v,by rw [substitute_assoc,h]⟩

theorem reduce (p : Profile r d j q t) (x : Body) :
    FactorsInto (.app d) (substituteArrow (width r j) x) ↔ FactorsInto (.app q) x := by
  let g := bodyGCD (.app d) (width r j)
  have hg : g ≠ .x := bodyGCD_ne_zero_left (fun h=>nomatch h)
  have a : FactorsInto (.app d) (substituteArrow g x) ↔ FactorsInto (.app q) x := by
    have h := reflect (x:=.app q) (y:=x) hg
    rw [p.modulus] at h
    exact h
  constructor
  · intro h
    exact a.mp (bodyGCD_transport _ _ _ _ ⟨x,rfl⟩ h)
  intro h
  rw [←p.stretch,substitute_assoc,scale_comm t,←substitute_assoc]
  exact factor_scale_right_body (a.mpr h) _

theorem cancel (p : Profile r d j q t) (x : Body) :
    FactorsInto (.app q) (substituteArrow t x) ↔ FactorsInto (.app q) x := by
  have z := reflect (x:=.app q) (y:=substituteArrow t x)
    (bodyGCD_ne_zero_left (a:=.app d) (b:=width r j) (fun h=>nomatch h))
  rw [p.modulus,←substitute_assoc,p.stretch] at z
  exact z.symm.trans (reduce p x)

def Sees (r d : Body) (j : Nat) (x : Body) :=
  ∃ w : List (Letter r), w.length=j ∧ FactorsInto (.app d) (run digit x w)

theorem visible (p : Profile r d j q t) (x : Body) :
    Sees r d j x ↔ ∃ s, Lt s t ∧ FactorsInto (.app q) (splice s (substituteArrow t x)) := by
  let g := bodyGCD (.app d) (width r j)
  have hg : g ≠ .x := bodyGCD_ne_zero_left (fun h=>nomatch h)
  have z (s : Body) : FactorsInto (.app d) (splice (substituteArrow g s)
      (substituteArrow (width r j) x)) ↔ FactorsInto (.app q) (splice s (substituteArrow t x)) := by
    have h := reflect (x:=.app q) (y:=splice s (substituteArrow t x)) hg
    rw [p.modulus,mul_splice_right_body,←substitute_assoc,p.stretch] at h
    exact h
  have eq (s : Body) : Lt (substituteArrow g s) (width r j) ↔ Lt s t := by
    have h := stretch (a:=s) (b:=t) hg
    rw [p.stretch] at h
    exact h
  constructor
  · rintro ⟨w,k,h⟩
    rw [formula,k] at h
    have hh : FactorsInto g (offset w) := factor_suffix_body (splice_comm _ (offset w))
      (factor_scale_right_body (bodyGCD_dvd_right _ _) x) (factors_trans (bodyGCD_dvd_left _ _) h)
    obtain ⟨s,e⟩ := hh
    rw [←e] at h
    exact ⟨s,(eq _).mp ((interval _ _ _).mp ⟨w,k,e.symm⟩),(z s).mp h⟩
  rintro ⟨s,k,h⟩
  obtain ⟨w,b,e⟩ := (interval r j _).mpr ((eq s).mpr k)
  exact ⟨w,b,by rw [formula,b,e];exact (z _).mpr h⟩

#print axioms profile
#print axioms reflect
#print axioms reduce
#print axioms cancel
#print axioms visible

theorem shifted {u v : Body} (hu : FactorsInto (.app q) (splice s u))
    (hv : FactorsInto (.app q) (splice s v)) : state q u = state q v := by
  have f (a b : Body) (k : FactorsInto (.app q) (splice s a))
      (j : FactorsInto (.app q) (splice s (splice a b))) : state q (splice a b) = state q a :=
    (difference _ _).mpr (factor_suffix_body (splice_assoc ..) k j)
  rcases cut_compare u v with ⟨w,e⟩|⟨w,e⟩
  · rw [←(cut_iff_splice _ _ _).mp e] at hv ⊢
    exact (f _ _ hu hv).symm
  rw [←(cut_iff_splice _ _ _).mp e] at hu ⊢
  exact f _ _ hv hu

theorem transfer {u v : Body} (e : state q u = state q v) (s : Body) :
    FactorsInto (.app q) (splice s u) ↔ FactorsInto (.app q) (splice s v) :=
  (entails_iff _ _).symm.trans (((residual _ _ _).mp e s).trans (entails_iff _ _))

theorem slot (q u : Body) : ∃ s : Slot q, FactorsInto (.app q) (splice s.val u) := by
  obtain ⟨v,z,l,e,k⟩ := split_exists q u
  rw [←e]
  cases z with
  | x =>
    refine ⟨home q,?_⟩
    change FactorsInto (.app q) (splice (substituteArrow v (.app q)) .x)
    rw [splice_zero_right,scale_comm];exact ⟨v,rfl⟩
  | app z =>
    have p : PrefixLE (.app l) q := ⟨z,Body.app.inj ((splice_right_app _ _).symm.trans k)⟩
    refine ⟨⟨.app l,p⟩,?_⟩
    change FactorsInto (.app q) (splice (.app l) _)
    rw [splice_comm (substituteArrow v _),←splice_assoc,k,scale_comm]
    exact factor_splice_body (factors_refl_body _) ⟨v,rfl⟩

theorem interval_test (p : Profile r d j q t) (b : Slot q)
    (h : FactorsInto (.app q) (splice b.val (substituteArrow t x))) :
    Sees r d j x ↔ Lt b.val t := by
  apply (visible p x).trans
  constructor
  · rintro ⟨a,l,f⟩
    rw [splice_comm] at h f
    have e := (reaches b).symm.trans (shifted h f)
    rw [e,position]
    have g : PrefixLE (split q a).r a := ⟨_, (splice_comm _ _).trans (split_ok q a).2⟩
    obtain ⟨v,m⟩ := g
    exact prefix_trans_body ⟨v,congrArg Body.app m⟩ l
  exact fun l => ⟨b.val,l,h⟩

theorem permutation (p : Profile r d j q t) (u v : Body) :
    state q (substituteArrow t u) = state q (substituteArrow t v) ↔ state q u = state q v := by
  have f (a b : Body) : state q (substituteArrow t (splice a b)) =
      state q (substituteArrow t a) ↔ state q (splice a b) = state q a := by
    rw [mul_splice_right_body]
    exact (difference _ _).trans ((cancel p b).trans (difference _ _).symm)
  rcases cut_compare u v with ⟨w,e⟩|⟨w,e⟩
  · rw [←(cut_iff_splice _ _ _).mp e]
    exact ⟨fun g=>((f _ _).mp g.symm).symm,fun g=>((f _ _).mpr g.symm).symm⟩
  rw [←(cut_iff_splice _ _ _).mp e]
  exact f _ _

theorem all_slots (p : Profile r d j q t) (b : Slot q) :
    ∃ a : Slot q, FactorsInto (.app q) (splice b.val (substituteArrow t a.val)) := by
  let f := fun a : Slot q => state q (substituteArrow t a.val)
  have inj (a c : Slot q) (e : f a = f c) : a=c :=
    (reaches a).symm.trans (((permutation p _ _).mp e).trans (reaches c))
  obtain ⟨v,k⟩ := slot q b.val
  obtain ⟨i,_,m,_,_,_,e⟩ := PrimeOrbit.loops f v index (fun u w g =>
    ((size q).2 u).symm.trans ((congrArg (place q) g).trans ((size q).2 w)))
  rw [splice_comm,interpret_splice] at e
  have back (n : Body) (a c : Slot q) (g : interpret f a n=interpret f c n) : a=c := by
    induction n with
    | x => exact g
    | app n ih => exact ih (inj _ _ g)
  have z : f (interpret f v m) = v := back _ _ _ e
  rw [splice_comm] at k
  exact ⟨interpret f v m,(transfer (z.trans (reaches v).symm) b.val).mpr k⟩

#print axioms shifted
#print axioms transfer
#print axioms slot
#print axioms interval_test
#print axioms permutation
#print axioms all_slots

def Future (r d : Body) (j : Nat) (x y : Body) :=
  ∀ w : List (Letter r), j ≤ w.length →
    (FactorsInto (.app d) (run digit x w) ↔ FactorsInto (.app d) (run digit y w))

theorem adjacent {q' t' : Body} (p : Profile r d j q t) (p' : Profile r d (j+1) q' t') (u : Body) :
    FactorsInto (.app q') u ↔ FactorsInto (.app q) (substituteArrow (base r) u) := by
  apply (reduce p' _).symm.trans
  rw [width,scale_comm (base r),substitute_assoc]
  exact reduce p _

theorem forward (p : Profile r d j q t) (e : state q x = state q y) : Future r d j x y := by
  have f (a u : Body) (h : state q (splice a u) = state q a) : Future r d j (splice a u) a := by
    have late (i : Nat) (k : j ≤ i) : FactorsInto (.app d) (substituteArrow (width r i) u) := by
      induction k with
      | refl => exact (reduce p u).mpr ((difference _ _).mp h)
      | step _ ih =>
        rw [width,substitute_assoc,scale_comm]
        exact factor_scale_right_body ih _
    intro w hw
    rw [formula,formula,mul_splice_right_body]
    exact transfer ((difference _ _).mpr (late _ hw)) _
  rcases cut_compare x y with ⟨u,k⟩|⟨u,k⟩
  · rw [←(cut_iff_splice _ _ _).mp k] at e ⊢
    exact fun w hw => (f _ _ e.symm w hw).symm
  rw [←(cut_iff_splice _ _ _).mp k] at e ⊢
  exact f _ _ e

theorem reflect_hit (p : Profile r d j q t) (w : List (Letter r)) (k : w.length=j)
    (a : FactorsInto (.app d) (run digit x w))
    (b : FactorsInto (.app d) (run digit y w)) : state q x = state q y := by
  rw [formula,k] at a b
  have z := shifted a b
  have f (c u : Body) (e : state d (substituteArrow (width r j) (splice c u)) =
      state d (substituteArrow (width r j) c)) : state q (splice c u) = state q c := by
    rw [mul_splice_right_body] at e
    exact (difference _ _).mpr ((reduce p _).mp ((difference _ _).mp e))
  rcases cut_compare x y with ⟨u,k⟩|⟨u,k⟩
  · rw [←(cut_iff_splice _ _ _).mp k] at z ⊢
    exact (f _ _ z.symm).symm
  rw [←(cut_iff_splice _ _ _).mp k] at z ⊢
  exact f _ _ z

theorem peel (p : Profile r d j q t) :
    Future r d j x y ↔ state q x = state q y ∨
    (¬ Sees r d j x ∧ ¬ Sees r d j y ∧ Future r d (j+1) x y) := by
  constructor
  · intro f
    cases bodyEq (state q x).val (state q y).val with
    | isTrue e => exact .inl (Subtype.ext e)
    | isFalse n =>
      refine .inr ⟨?_,?_,fun w h=> f w (Nat.le_of_succ_le h)⟩
      · rintro ⟨w,k,a⟩
        exact n (congrArg Subtype.val (reflect_hit p w k a ((f w (Nat.le_of_eq k.symm)).mp a)))
      rintro ⟨w,k,b⟩
      exact n (congrArg Subtype.val (reflect_hit p w k ((f w (Nat.le_of_eq k.symm)).mpr b) b))
  rintro (e|⟨a,b,h⟩)
  · exact forward p e
  intro w k
  rcases Nat.eq_or_lt_of_le k with c|c
  · exact ⟨fun u=>False.elim (a ⟨w,c.symm,u⟩),fun v=>False.elim (b ⟨w,c.symm,v⟩)⟩
  exact h w c

#print axioms adjacent
#print axioms forward
#print axioms reflect_hit
#print axioms peel

-- Decimal modulus 12: effective (q,t) profiles are (12,1), (6,5), (3,25).
private def dec := PrimeOrbit.body 8
private def eleven := PrimeOrbit.body 11
private def five := PrimeOrbit.body 5
set_option maxRecDepth 8192 in
theorem decimal : Profile dec eleven 0 eleven unit ∧
    Profile dec eleven 1 five five ∧ Profile dec eleven 2 double (PrimeOrbit.body 25) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

-- Of prefixes 1 to 6, only 5 admits no accepting one-digit suffix.
private def letters (r : Body) : List (Letter r) :=
  (List.finRange (rank (base r))).map (place (.app r))
#eval (List.range 6).map fun i =>
      (letters dec).any fun c => match factorDecision (.app eleven) (digit c (PrimeOrbit.body (i+1))) with
        | .isTrue _ => true
        | .isFalse _ => false
#print axioms decimal
end FreeProofAction.VisibleSuffix
