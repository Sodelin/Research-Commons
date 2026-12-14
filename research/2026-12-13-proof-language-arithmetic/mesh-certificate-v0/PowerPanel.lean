import SuffixCover
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- A pure power D=B^n. Each informative suffix is indispensable:
   two actual prefixes disagree on precisely that suffix. -/
namespace FreeProofAction.PowerPanel
open SuffixPanel (Separates Detects lower flag passes Crosses EdgeCover)
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter run digit base)
open RadixReader (zero)
open SuffixWitness (Accept)
open VisibleSuffix (width)
variable {r d : Body} {j k n m : Nat}

def zeros (r : Body) : Nat → List (Letter r)
  | 0 => []
  | n+1 => zero r :: zeros r n

def hit (r : Body) (n : Nat) (x : Body) (w : List (Letter r)) :=
  FactorsInto (width r n) (run digit x w)

theorem peel (n : Nat) (x : Body) (c : Letter r) (w : List (Letter r)) :
    hit r (n+1) x (c::w) ↔ c=zero r ∧ hit r n x w := by
  have shift : hit r (n+1) x (zero r::w) ↔ hit r n x w :=
    VisibleSuffix.reflect (g:=base r) (fun e=>nomatch e)
  constructor
  · intro h
    have f : FactorsInto (base r) (run digit x (c::w)) :=
      factors_trans ⟨width r n,rfl⟩ h
    have t : FactorsInto (base r) c.val := factor_suffix_body (splice_comm _ c.val)
      ⟨run digit x w,rfl⟩ f
    have l : c=zero r := by
      apply Subtype.ext
      change c.val = .x
      cases z : c.val with
      | x => rfl
      | app a =>
        obtain ⟨v,e⟩ := prefix_trans_body (factor_prefix_of_nonzero t (fun g=>by rw [z] at g;nomatch g)) c.property
        exact False.elim (no_proper_append (.app r) v ((splice_right_app ..).trans e))
    rw [l] at h
    exact ⟨l,shift.mp h⟩
  rintro ⟨e,h⟩
  rw [e]
  exact shift.mpr h

theorem constant_or_zeros (n : Nat) (x y : Body) (w : List (Letter r))
    (h : hit r n x w) (g : ¬hit r n y w) :
    ∃ m, m<n ∧ w=zeros r m := by
  induction n generalizing w with
  | zero => exact False.elim (g ⟨run digit y w,splice_zero_right _⟩)
  | succ n ih =>
    cases w with
    | nil => exact ⟨0,Nat.succ_pos _,rfl⟩
    | cons c w =>
      obtain ⟨e,l⟩ := (peel n x c w).mp h
      obtain ⟨m,t,k⟩ := ih w l (fun z=>g ((peel ..).mpr ⟨e,z⟩))
      rw [e,k]
      exact ⟨m+1,Nat.succ_lt_succ t,rfl⟩

theorem bigger (r : Body) (t m : Nat) :
    FactorsInto (width r t) (width r (t+m)) := by
  induction m with
  | zero => exact factors_refl_body _
  | succ m ih =>
    rw [Nat.add_succ,VisibleSuffix.width,scale_comm]
    exact factor_scale_right_body ih _

theorem too_small (r : Body) (t : Nat) :
    ¬ FactorsInto (width r (t+1)) (width r t) := by
  intro h
  have b := factor_prefix_of_nonzero h (VisibleSuffix.positive r t)
  rw [VisibleSuffix.width] at b
  change PrefixLE (splice (width r t) (substituteArrow (.app r) (width r t))) _ at b
  obtain ⟨v,z⟩ := b
  rw [splice_assoc] at z
  have g : substituteArrow (.app r) (width r t) ≠ .x :=
    applied_product_ne_x _ _ (VisibleSuffix.positive r t)
  cases e : substituteArrow (.app r) (width r t) with
  | x => exact g e
  | app a =>
    rw [e] at z
    exact no_proper_append _ (splice a v) z

-- The pair B^(t+1), B^t, modulus B^(t+1+m), distinguishes exactly
-- the length-m all-zero word. In particular it can distinguish [].
theorem one_word (r : Body) (t m : Nat) :
    hit r (t+1+m) (width r (t+1)) (zeros r m) ∧
    ¬ hit r (t+1+m) (width r t) (zeros r m) ∧
    ∀ w : List (Letter r), w≠zeros r m →
      (hit r (t+1+m) (width r (t+1)) w ↔ hit r (t+1+m) (width r t) w) := by
  induction m with
  | zero =>
    refine ⟨factors_refl_body _,too_small r t,?_⟩
    intro w h
    cases w with
    | nil => exact False.elim (h rfl)
    | cons c w =>
      apply (peel ..).trans
      apply Iff.trans _ (peel ..).symm
      have link (x : Body) (hx : FactorsInto (width r t) x) :
          hit r t x w ↔ FactorsInto (width r t) (VisibleSuffix.offset w) := by
        unfold hit
        rw [VisibleSuffix.formula,splice_comm]
        have z := factor_scale_right_body hx (width r w.length)
        rw [scale_comm] at z
        exact ⟨fun q=>factor_suffix_body rfl z q,fun q=>factor_splice_body z q⟩
      have g := (link _ (bigger r t 1)).trans (link _ (factors_refl_body _)).symm
      exact ⟨fun q=>⟨q.1,g.mp q.2⟩,fun q=>⟨q.1,g.mpr q.2⟩⟩
  | succ m ih =>
    rw [Nat.add_succ,zeros]
    refine ⟨(peel ..).mpr ⟨rfl,ih.1⟩,fun g=>ih.2.1 ((peel ..).mp g).2,?_⟩
    intro w h
    cases w with
    | nil =>
      have left : ¬hit r (t+1+m+1) (width r (t+1)) [] :=
        fun g=>too_small r (t+1) (factors_trans (bigger r (t+1+1) m) (by
          rw [Nat.succ_add];exact g))
      have right : ¬hit r (t+1+m+1) (width r t) [] :=
        fun g=>too_small r t (factors_trans (bigger r (t+1) (m+1)) g)
      exact ⟨fun g=>False.elim (left g),fun g=>False.elim (right g)⟩
    | cons c w =>
      apply (peel ..).trans
      apply Iff.trans _ (peel ..).symm
      have f (e : c=zero r) := ih.2.2 w (fun g=>h (by rw [e,g]))
      exact ⟨fun g=>⟨g.1,(f g.1).mp g.2⟩,fun g=>⟨g.1,(f g.1).mpr g.2⟩⟩

#print axioms peel
#print axioms constant_or_zeros
#print axioms bigger
#print axioms too_small
#print axioms one_word

variable (s : Ready r d j) (power : Body.app d = width r n)
variable (p : Fin k → List (Letter r))

include power in
theorem interpreted (x : Body) (w : List (Letter r)) :
    Accept s (SuffixCache.classify r d 0 j x) w ↔ hit r n x w := by
  change run (SuffixDecode.edge r d j) _ w = SuffixCache.classify r d 0 j .x ↔ _
  rw [SuffixSharp.walk s]
  apply (SuffixSharp.accepts s _).trans
  rw [power]
  exact Iff.rfl

include power in
theorem crucial (m : Nat) (l : m<n) :
    ∃ a b : Label r d j, Accept s a (zeros r m) ∧ ¬Accept s b (zeros r m) ∧
      ∀ w : List (Letter r), w≠zeros r m → (Accept s a w ↔ Accept s b w) := by
  have split : ∃ t, n=t+(m+1) := by
    have l' : m+1≤n := l
    clear power l
    induction l' with
    | refl => exact ⟨0,(Nat.zero_add _).symm⟩
    | step q ih =>
      obtain ⟨t,e⟩ := ih
      exact ⟨t+1,by rw [e,Nat.succ_add]⟩
  obtain ⟨t,e⟩ := split
  have f : n=t+1+m := by rw [Nat.add_assoc, Nat.add_comm 1 m];exact e
  rw [f] at power
  obtain ⟨ha,hb,g⟩ := one_word r t m
  exact ⟨_,_,(interpreted s power _ _).mpr ha,
    fun h=>hb ((interpreted s power _ _).mp h),
    fun w q=>(interpreted s power _ _).trans ((g w q).trans (interpreted s power _ _).symm)⟩

def Contains (r : Body) (n : Nat) (p : Fin k → List (Letter r)) :=
  ∀ m, m<n → ∃ i, p i=zeros r m

include power in
theorem complete : Separates s p ↔ Contains r n p := by
  constructor
  · intro sep m l
    obtain ⟨a,b,ha,hb,g⟩ := crucial s power m l
    letI : DecidableEq Body := bodyEq
    letI : DecidableEq (Letter r) := by unfold Letter ActionPrimes.Slot;infer_instance
    cases SuffixPanel.seek (fun i=>p i=zeros r m) (fun _=>by infer_instance) with
    | mk o z =>
      cases o with
      | some i => exact ⟨i,z.1⟩
      | none =>
        have eq := sep a b (fun i=>g _ (z i i.isLt))
        exact False.elim (hb (eq ▸ ha))
  intro c a b v
  have transfer (a b : Label r d j) (w : List (Letter r))
      (g : ∀ i, Accept s a (p i) ↔ Accept s b (p i))
      (h : Accept s a w) : Accept s b w := by
    cases SuffixPanel.testLabel s b w with
    | isTrue t => exact t
    | isFalse t =>
      have u (i) : Accept s i w ↔ hit r n (SuffixDecode.decode r d j i) w := by
        apply (reads ..).trans
        rw [power];exact Iff.rfl
      obtain ⟨m,l,e⟩ := constant_or_zeros n _ _ w ((u a).mp h) (fun y=>t ((u b).mpr y))
      obtain ⟨i,z⟩ := c m l
      have p' := g i
      rw [z,←e] at p'
      exact p'.mp h
  apply (SuffixRelabel.identity s a).symm.trans
  apply (SuffixRelabel.unique s s a b).mp
  exact fun w=>⟨transfer a b w v,transfer b a w (fun i=>(v i).symm)⟩

include s power in
theorem pure_count : count r d 0 j=n+1 := by
  have upper := lower s (fun i : Fin n=>zeros r i.val)
    ((complete s power _).mpr (fun m h=>⟨⟨m,h⟩,rfl⟩))
  have cp : RadixReader.Coprime r .x := by
    unfold RadixReader.Coprime
    have g := factor_prefix_of_nonzero (bodyGCD_dvd_left (.app .x) (base r)) (fun h=>nomatch h)
    apply prefix_antisymm g
    have h := bodyGCD_ne_zero_left (a:=Body.app .x) (b:=base r) (fun e=>nomatch e)
    cases e : bodyGCD (.app .x) (base r) with
    | x => exact False.elim (h e)
    | app a => exact ⟨a,rfl⟩
  have eq : RadixChain.divisor r .x n = width r n := by
    clear power upper
    induction n with
    | zero => rfl
    | succ n ih => rw [RadixChain.divisor,RadixChain.scale,ih,scale_comm,VisibleSuffix.width]
  let M := SuffixSharp.machine s
  let a := RadixPhase.first r
  have bot := RadixChain.slots_needed cp n a [] .x M.edge (M.edge a.val M.accept)
    (fun x=>x=M.accept) (fun u _ _=>by
      have nil : ∀ u : List (Letter r), u ++ [] = u := by
        intro b
        induction b with
        | nil => rfl
        | cons c w ih => exact congrArg (List.cons c) ih
      rw [eq,←power,nil]
      exact M.spec a u)
  change 1+n ≤ _ at bot
  rw [Nat.add_comm 1 n] at bot
  exact Nat.le_antisymm upper bot

#print axioms interpreted
#print axioms crucial
#print axioms complete
#print axioms pure_count

variable (sep : Separates s p) (tight : count r d 0 j=k+1)
variable (q : Fin m → List (Letter r))

-- No physical suffix can cover an edge unless it is literally the
-- retained word at that edge. No restriction on the extra word's length.
include sep tight power in
theorem crosses_iff (u : Fin k) (w : List (Letter r)) :
    Crosses s p sep tight u w ↔ w=p u := by
  constructor
  · intro g
    have informative (a b : Label r d j) (ha : flag s w a=true) (hb : flag s w b=false) :
        ∃ i, p i=w := by
      have raw (x) : flag s w x=true ↔ hit r n (SuffixDecode.decode r d j x) w := by
        apply (passes ..).trans
        apply (reads ..).trans
        rw [power]
        exact Iff.rfl
      obtain ⟨i,l,e⟩ := constant_or_zeros n _ _ w ((raw a).mp ha)
        (fun z=>by have v := (raw b).mpr z;rw [hb] at v;nomatch v)
      obtain ⟨v,t⟩ := (complete s power p).mp sep i l
      exact ⟨v,t.trans e.symm⟩
    have found : ∃ v, p v=w := by
      unfold Crosses at g
      cases e : flag s w (SuffixPanel.anchors s p sep tight u false) <;>
        cases f : flag s w (SuffixPanel.anchors s p sep tight u true) <;>
        first | exact False.elim (g (e.trans f.symm)) | exact informative _ _ e f | exact informative _ _ f e
    obtain ⟨v,e⟩ := found
    rw [←e] at g
    exact e.symm.trans (congrArg p ((SuffixPanel.own_column s p sep tight u v).mp g))
  intro e
  rw [e]
  exact (SuffixPanel.own_column s p sep tight u u).mpr rfl

include sep tight power in
theorem duplication :
    Detects s p q ↔ ∀ u, ∃ i, q i=p u := by
  apply (SuffixPanel.edge_iff s p sep tight q).trans
  exact ⟨fun h u=>(h u).elim (fun i g=>⟨i,(crosses_iff s power p sep tight u _).mp g⟩),
    fun h u=>(h u).elim (fun i g=>⟨i,(crosses_iff s power p sep tight u _).mpr g⟩)⟩

include sep tight power in
theorem detector_iff : Detects s p q ↔ Separates s q := by
  apply (duplication s power p sep tight q).trans
  constructor
  · intro h x y e
    apply sep x y
    intro u
    obtain ⟨i,l⟩ := h u
    rw [←l]
    exact e i
  intro g u
  have w := (SuffixPanel.own_column s p sep tight u u).mpr rfl
  unfold Crosses at w
  letI : DecidableEq Body := bodyEq
  letI : DecidableEq (Letter r) := by unfold Letter ActionPrimes.Slot;infer_instance
  cases SuffixPanel.seek (fun i=>q i=p u) (fun _=>by infer_instance) with
  | mk o z =>
    cases o with
    | some i => exact ⟨i,z.1⟩
    | none =>
      have eq := g (SuffixPanel.anchors s p sep tight u false)
        (SuffixPanel.anchors s p sep tight u true) (fun i=>by
        have h := (crosses_iff s power p sep tight u (q i)).mp
        apply Iff.trans (passes ..).symm
        apply Iff.trans _ (passes ..)
        have hh : flag s (q i) (SuffixPanel.anchors s p sep tight u false) =
            flag s (q i) (SuffixPanel.anchors s p sep tight u true) := by
          exact Decidable.byContradiction (fun a=>z i i.isLt (h a))
        rw [hh])
      exact False.elim (w (congrArg (flag s (p u)) eq))

include sep tight power in
theorem minimum :
    k=n ∧ Detects s p p ∧
    ∀ z, ∀ q : Fin z → List (Letter r), Detects s p q → n≤z := by
  have e := pure_count s power
  refine ⟨Nat.succ.inj (tight.symm.trans e),SuffixPanel.twice s p,?_⟩
  intro z v h
  have g := lower s v ((detector_iff s power p sep tight v).mp h)
  rw [e] at g
  exact Nat.le_of_succ_le_succ g

include sep tight power in
theorem no_fresh (nz : 0<n) (fresh : ∀ i u, q i≠p u) : ¬Detects s p q := by
  intro g
  obtain ⟨e,_⟩ := minimum s power p sep tight
  let a : Fin k := ⟨0,by rw [e];exact nz⟩
  obtain ⟨i,l⟩ := (duplication s power p sep tight q).mp g a
  exact fresh i a l

#print axioms crosses_iff
#print axioms duplication
#print axioms detector_iff
#print axioms minimum
#print axioms no_fresh
end FreeProofAction.PowerPanel
