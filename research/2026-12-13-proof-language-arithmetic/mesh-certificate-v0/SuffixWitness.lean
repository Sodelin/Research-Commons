import SuffixHorizon
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Fixed-width Euclidean decoding; no search over suffix words or slots.
   At each width only the least possible accepted offset is needed. -/
namespace FreeProofAction.SuffixWitness
open ActionPrimes VisibleSuffix SuffixCount
open SuffixCache (complement)
open RadixPhase (run digit base Letter)
variable {r d x y v : Body} {j k m : Nat}

def low (r v : Body) : Letter r :=
  let z := split (.app r) v
  ⟨z.r,⟨z.left,(splice_comm z.r z.left).trans (Body.app.inj (split_ok (.app r) v).1)⟩⟩

theorem shift (r v : Body) : digit (low r v) (split (.app r) v).q = v := by
  change splice (split (.app r) v).r (substituteArrow (base r) (split (.app r) v).q) = v
  rw [splice_comm,scale_comm]
  exact (split_ok (.app r) v).2

-- The list stores the least significant digit at its head; 'run'
-- consequently consumes the most significant digit first.
def digits (r : Body) : Nat → Body → List (Letter r)
  | 0,_ => []
  | n+1,z => low r z :: digits r n (split (.app r) z).q

theorem digits_ok (h : Lt v (width r j)) :
    (digits r j v).length = j ∧ offset (digits r j v) = v := by
  induction j generalizing v with
  | zero => exact ⟨rfl,(prefix_zero_only (prefix_strip_app_body h)).symm⟩
  | succ j ih =>
    have h' : Lt (digit (low r v) (split (.app r) v).q)
        (substituteArrow (base r) (width r j)) := by rw [shift];exact h
    obtain ⟨l,g⟩ := ih ((place_digit ..).mp h')
    exact ⟨congrArg Nat.succ l,(congrArg (digit (low r v)) g).trans (shift r v)⟩

def need (r d x : Body) (m : Nat) : Body :=
  (complement d (substituteArrow (width r m) x)).val.val

def Hit (d x : Body) (w : List (Letter r)) :=
  FactorsInto (.app d) (run digit x w)

theorem narrow (r d x : Body) (m : Nat) : PrefixLE (need r d x m) d :=
  (complement ..).val.property

theorem least (x : Body) (w : List (Letter r)) (h : Hit d x w) :
    PrefixLE (need r d x w.length) (offset w) := by
  let u := substituteArrow (width r w.length) x
  have k := (complement d u).property
  unfold Hit at h
  rw [formula,splice_comm] at h
  rw [splice_comm] at k
  have eq := (reaches _).symm.trans (shifted k h)
  change PrefixLE (complement d u).val.val (offset w)
  rw [eq,position]
  exact ⟨_,(splice_comm ..).trans (split_ok ..).2⟩

theorem hit (w : List (Letter r)) (l : w.length=m) (e : offset w=need r d x m) :
    Hit d x w := by
  unfold Hit
  rw [formula,l,e]
  exact (complement ..).property

def small (r d x y : Body) (m : Nat) :=
  if rank (need r d x m) ≤ rank (need r d y m) then need r d x m else need r d y m

theorem pick (r d x y : Body) (m : Nat) :
    (small r d x y m = need r d x m ∨ small r d x y m = need r d y m) ∧
    PrefixLE (small r d x y m) (need r d x m) ∧
    PrefixLE (small r d x y m) (need r d y m) := by
  unfold small
  split
  · next h => exact ⟨.inl rfl,prefix_refl _,(rank_iff ..).mpr h⟩
  · next h => exact ⟨.inr rfl,(rank_iff ..).mpr (Nat.le_of_lt (Nat.lt_of_not_ge h)),prefix_refl _⟩

def Fits (r d x y : Body) (m : Nat) := Lt (small r d x y m) (width r m)

theorem cost (w : List (Letter r)) (h : Hit d x w ∨ Hit d y w) :
    PrefixLE (small r d x y w.length) (offset w) ∧ Fits r d x y w.length := by
  have p := (pick r d x y w.length).2
  have l : PrefixLE (small r d x y w.length) (offset w) :=
    h.elim (fun a => prefix_trans_body p.1 (least x w a))
           (fun b => prefix_trans_body p.2 (least y w b))
  have u := (interval r w.length (offset w)).mp ⟨w,rfl,rfl⟩
  refine ⟨l,?_⟩
  obtain ⟨v,e⟩ := l
  exact prefix_trans_body ⟨v,congrArg Body.app e⟩ u

def first (r d x y : Body) (m : Nat) : (fuel : Nat) → SuffixMachine.Valid r d (m+fuel) →
    {n : Nat // Fits r d x y n ∧ ∀ i, m≤i → Fits r d x y i → n≤i}
  | 0,h => by
    refine ⟨m,?_,fun _ k _=>k⟩
    obtain ⟨v,e⟩ := prefix_trans_body (pick r d x y m).2.1 (narrow ..)
    exact prefix_trans_body ⟨v,congrArg Body.app e⟩ h
  | n+1,h =>
    if l : rank (.app (small r d x y m)) ≤ rank (width r m)
    then ⟨m,(rank_iff ..).mpr l,fun _ k _=>k⟩
    else
      let b := first r d x y (m+1) n (by rw [Nat.succ_add];exact h)
      ⟨b.val,b.property.1,fun i k f=> b.property.2 i
        (Nat.lt_of_le_of_ne k (fun z=>l ((rank_iff ..).mp
          (show Fits r d x y m from z.symm ▸ f)))) f⟩

def depth (r d x y : Body) :=
  (first r d x y 0 (rank d) (SuffixStop.high r d 0)).val

def answer (r d x y : Body) : List (Letter r) :=
  let n := depth r d x y
  digits r n (small r d x y n)

theorem spec (r d x y : Body) :
    let w := answer r d x y
    w.length=depth r d x y ∧ (Hit d x w ∨ Hit d y w) ∧
    ∀ z : List (Letter r), Hit d x z ∨ Hit d y z →
      w.length ≤ z.length ∧ (w.length=z.length → PrefixLE (offset w) (offset z)) := by
  have p := (first r d x y 0 (rank d) (SuffixStop.high r d 0)).property
  obtain ⟨l,e⟩ := digits_ok (r:=r) (j:=depth r d x y) (v:=small r d x y (depth r d x y)) p.1
  refine ⟨l,?_,?_⟩
  · exact (pick r d x y _).1.elim (fun z=>.inl (hit _ l (e.trans z)))
      (fun z=>.inr (hit _ l (e.trans z)))
  intro z h
  obtain ⟨m,t⟩ := cost z h
  refine ⟨Nat.le_trans (Nat.le_of_eq l) (p.2 _ (Nat.zero_le _) t),?_⟩
  intro eq
  have g := l.symm.trans eq
  change PrefixLE (offset (digits _ _ _)) _
  rw [e,g]; exact m

#print axioms shift
#print axioms digits_ok
#print axioms least
#print axioms hit
#print axioms pick
#print axioms cost
#print axioms first
#print axioms spec

-- If one least accepted word is common to both sides, they are
-- indistinguishable at all lengths; every shorter word is rejected.
theorem before (z : List (Letter r)) (l : z.length < (answer r d x y).length) :
    ¬ Hit d x z ∧ ¬ Hit d y z :=
  ⟨fun h=>Nat.not_le_of_lt l (((spec r d x y).2.2 z (.inl h)).1),
   fun h=>Nat.not_le_of_lt l (((spec r d x y).2.2 z (.inr h)).1)⟩

theorem common_hit (p : Hit d x (answer r d x y)) (q : Hit d y (answer r d x y)) :
    Future r d 0 x y := by
  intro z _
  rcases Nat.lt_or_ge z.length (answer r d x y).length with l|l
  · have h := before z l
    exact ⟨fun u=>False.elim (h.1 u),fun v=>False.elim (h.2 v)⟩
  exact forward (computed ..) (reflect_hit (computed ..) _ rfl p q) z l

theorem eq_test (r d x y : Body) :
    need r d x (depth r d x y)=need r d y (depth r d x y) ↔ Future r d 0 x y := by
  let m := depth r d x y
  have p := (first r d x y 0 (rank d) (SuffixStop.high r d 0)).property
  obtain ⟨l,e⟩ := digits_ok (r:=r) (j:=m) (v:=small r d x y m) p.1
  have a := pick r d x y m
  constructor
  · intro h
    have u := a.1.elim id (fun z=>z.trans h.symm)
    exact common_hit (hit _ l (e.trans u)) (hit _ l ((e.trans u).trans h))
  intro f
  have g := f (answer r d x y) (Nat.zero_le _)
  have h := (spec r d x y).2.1
  have i := least x _ (show Hit d x (answer r d x y) from h.elim id g.mpr)
  have j := least y _ (show Hit d y (answer r d x y) from h.elim g.mp id)
  change (digits r m _).length = m at l
  unfold answer at i j
  dsimp only at i j
  change PrefixLE (need r d x (digits r m (small r d x y m)).length)
    (offset (digits r m (small r d x y m))) at i
  change PrefixLE (need r d y (digits r m (small r d x y m)).length)
    (offset (digits r m (small r d x y m))) at j
  rw [l,e] at i j
  exact (prefix_antisymm i a.2.1).trans (prefix_antisymm a.2.2 j)

def witness (r d x y : Body) : Option (List (Letter r)) :=
  let m := depth r d x y
  match bodyEq (need r d x m) (need r d y m) with
  | isTrue _ => none
  | isFalse _ => some (digits r m (small r d x y m))

theorem none_iff (r d x y : Body) : witness r d x y=none ↔ Future r d 0 x y := by
  apply Iff.trans _ (eq_test r d x y)
  unfold witness
  dsimp only
  split
  · next h _ => exact ⟨fun _=>h,fun _=>rfl⟩
  · next h _ => exact ⟨fun e=>(nomatch e),fun e=>False.elim (h e)⟩

theorem some_iff (r d x y : Body) (w : List (Letter r)) :
    witness r d x y=some w ↔ ¬ Future r d 0 x y ∧ answer r d x y=w := by
  unfold witness
  dsimp only
  split
  · next h _ => exact ⟨fun e=>(nomatch e),fun p=>False.elim (p.1 ((eq_test ..).mp h))⟩
  · next h _ => exact ⟨fun e=>⟨fun u=>h ((eq_test ..).mpr u),Option.some.inj e⟩,
      fun p=>congrArg some p.2⟩

theorem exact_word {w : List (Letter r)} (e : witness r d x y = some w) :
    ((Hit d x w ∧ ¬Hit d y w) ∨ (Hit d y w ∧ ¬Hit d x w)) ∧
    (∀ z : List (Letter r), z.length<w.length → ¬Hit d x z ∧ ¬Hit d y z) ∧
    (∀ z : List (Letter r), z.length=w.length → Hit d x z ∨ Hit d y z →
      PrefixLE (offset w) (offset z)) ∧ w.length ≤ SuffixHorizon.length r d := by
  obtain ⟨n,eq⟩ := (some_iff ..).mp e
  rw [←eq]
  have p := (spec r d x y).2
  refine ⟨p.1.elim (fun a=>.inl ⟨a,fun b=>n (common_hit a b)⟩)
    (fun b=>.inr ⟨b,fun a=>n (common_hit a b)⟩),fun z=>before z,
    fun z l h=>(p.2 z h).2 l.symm,?_⟩
  rcases Nat.le_total (answer r d x y).length (SuffixHorizon.length r d) with k|k
  · exact k
  rcases Nat.eq_or_lt_of_le k with h|h
  · exact Nat.le_of_eq h.symm
  apply False.elim
  apply n
  apply SuffixHorizon.enough (SuffixHorizon.first r d 0 (rank d) (SuffixStop.high r d 0)).property.1
  intro z t
  have u := before z (Nat.lt_of_le_of_lt t h)
  exact ⟨fun a=>False.elim (u.1 a),fun b=>False.elim (u.2 b)⟩

#print axioms before
#print axioms common_hit
#print axioms eq_test
#print axioms none_iff
#print axioms some_iff
#print axioms exact_word

-- Typed canonical states, possibly at different correct compiler depths.
open SuffixRelabel (Label send reads)
open SuffixSharp (Ready machine)
open SuffixDecode (decode)

def compareLabels (r d : Body) (j k : Nat) (i : Label r d j) (a : Label r d k) :=
  witness r d (decode r d j i) (decode r d k a)

def Accept (s : Ready r d j) (i : Label r d j) (w : List (Letter r)) :=
  run (machine s).edge i w = (machine s).accept

theorem agreement (s : Ready r d j) (t : Ready r d k)
    (i : Label r d j) (a : Label r d k) :
    compareLabels r d j k i a = none ↔ send r d j k i=a := by
  apply Iff.trans (none_iff ..)
  apply Iff.trans _ (SuffixRelabel.unique s t i a)
  exact ⟨fun h w=>(reads s i w).trans ((h w (Nat.zero_le _)).trans (reads t a w).symm),
    fun h w _=>(reads s i w).symm.trans ((h w).trans (reads t a w))⟩

theorem identical (s : Ready r d j) (i a : Label r d j) :
    compareLabels r d j j i a = none ↔ i=a := by
  apply Iff.trans (agreement s s i a)
  rw [SuffixRelabel.identity s i]

theorem shortest (s : Ready r d j) (t : Ready r d k)
    (i : Label r d j) (a : Label r d k) {w : List (Letter r)}
    (h : compareLabels r d j k i a = some w) :
    ((Accept s i w ∧ ¬Accept t a w) ∨ (Accept t a w ∧ ¬Accept s i w)) ∧
    (∀ z : List (Letter r), z.length<w.length → ¬Accept s i z ∧ ¬Accept t a z) ∧
    (∀ z : List (Letter r), z.length=w.length → Accept s i z ∨ Accept t a z →
      PrefixLE (offset w) (offset z)) ∧ w.length ≤ SuffixHorizon.length r d := by
  obtain ⟨p,q,f,g⟩ := exact_word h
  have u := reads s i w
  have v := reads t a w
  refine ⟨p.elim (fun l=>.inl ⟨u.mpr l.1,fun b=>l.2 (v.mp b)⟩)
    (fun l=>.inr ⟨v.mpr l.1,fun b=>l.2 (u.mp b)⟩),?_,?_,g⟩
  · intro z b
    exact ⟨fun c=>(q z b).1 ((reads s i z).mp c),fun c=>(q z b).2 ((reads t a z).mp c)⟩
  intro z e l
  exact f z e (l.elim (fun c=>.inl ((reads s i z).mp c)) (fun c=>.inr ((reads t a z).mp c)))

theorem distinct (s : Ready r d j) {i a : Label r d j} (h : i≠a) :
    ∃ w, compareLabels r d j j i a=some w ∧
      ¬(Accept s i w ↔ Accept s a w) ∧
      ∀ z, ¬(Accept s i z ↔ Accept s a z) → w.length ≤ z.length := by
  cases e : compareLabels r d j j i a with
  | none => exact False.elim (h ((identical s i a).mp e))
  | some w =>
    obtain ⟨p,q,_⟩ := shortest s s i a e
    refine ⟨w,rfl,fun k=>p.elim (fun l=>l.2 (k.mp l.1)) (fun l=>l.2 (k.mpr l.1)),?_⟩
    intro z l
    rcases Nat.lt_or_ge z.length w.length with m|m
    · exact False.elim (l ⟨fun g=>False.elim ((q z m).1 g),fun g=>False.elim ((q z m).2 g)⟩)
    exact m

#print axioms compareLabels
#print axioms agreement
#print axioms identical
#print axioms shortest
#print axioms distinct

-- Decimal modulus sixteen. Show the result in the usual reading order.
def example16 (x y : Nat) :=
  (witness (PrimeOrbit.body 8) (PrimeOrbit.body 15) (PrimeOrbit.body x) (PrimeOrbit.body y)).map
    fun w=>w.reverse.map (fun a=>rank a.val)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem fixture : example16 1 9 = none ∧ example16 16 1 = some [] ∧
    example16 1 3 = some [2] ∧ example16 2 5 = some [0,8] := ⟨rfl,rfl,rfl,rfl⟩
#print axioms fixture
#eval (example16 1 9,example16 16 1,example16 1 3,example16 2 5)
end FreeProofAction.SuffixWitness
