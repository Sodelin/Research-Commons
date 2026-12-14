import SuffixCount
import RadixChain
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Executable exact quotient by all divisibility suffix tests.
   Body parameters r,d denote base r+2 and modulus d+1. Canonical
   positive input, MSB first. Suffix lists are stored in reverse.
   Even a reader required to be correct only after a prescribed
   prefix and beyond a prescribed value needs this many states.
   Proof search is finite; the unary prototype does not optimize time. -/
namespace FreeProofAction.SuffixMachine
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount
open RadixPhase (base digit Letter Lead value run append)
variable {r d q t u v x y : Body} {j n : Nat}

theorem right (h : Future r d 0 x y) (c : Letter r) : Future r d 0 (digit c x) (digit c y) := by
  intro w _
  have k := h (w ++ [c]) (Nat.zero_le _)
  rw [append,append] at k
  exact k

theorem periodic (h : state d x = state d y) : Future r d 0 x y := by
  intro w _
  rw [formula,formula]
  apply transfer
  have k (z b : Body) (l : state d (splice z b) = state d z) :
      state d (substituteArrow (width r w.length) (splice z b)) =
      state d (substituteArrow (width r w.length) z) := by
    rw [mul_splice_right_body]
    apply (BinaryPhase.difference ..).mpr
    rw [scale_comm]
    exact factor_scale_right_body ((BinaryPhase.difference ..).mp l) _
  rcases cut_compare x y with ⟨a,g⟩|⟨a,g⟩
  · rw [←(cut_iff_splice _ _ _).mp g] at h ⊢
    exact (k _ _ h.symm).symm
  rw [←(cut_iff_splice _ _ _).mp g] at h ⊢
  exact k _ _ h

-- An arbitrary deterministic suffix may be chosen after a fixed
-- positive prefix. Use one common length, even for a remote cutoff.
theorem reach (a : Lead r) (p : List (Letter r)) (b d x : Body) :
    ∃ w, PrefixLE b (value a (w ++ p)) ∧ Future r d 0 x (value a (w ++ p)) := by
  let j := rank (splice b d)
  let t := substituteArrow (width r j) (value a p)
  obtain ⟨s,g⟩ := slot d t
  let y := splice x s.val
  let c := state d y
  have e : state d (splice c.val t) = state d x := by
    have k : state d (splice t c.val) = state d (splice t y) := by
      unfold state
      rw [interpret_splice,interpret_splice tick (home d) t y]
      exact congrArg (fun z=>interpret tick z t) (reaches c)
    rw [splice_comm,k,splice_comm t y]
    unfold y
    rw [splice_assoc]
    exact (BinaryPhase.difference ..).mpr g
  have l := enough r (splice b d)
  have h : PrefixLE d (splice b d) := ⟨b,splice_comm ..⟩
  have m : Lt c.val (width r j) := by
    obtain ⟨v,k⟩ := prefix_trans_body c.property h
    exact prefix_trans_body ⟨v,congrArg Body.app k⟩ l
  obtain ⟨w,z,o⟩ := (interval r j _).mpr m
  refine ⟨w,?_⟩
  change PrefixLE b (run digit a.val.val (w ++ p)) ∧ Future r d 0 x (run digit a.val.val (w ++ p))
  rw [append,formula,o,z]
  refine ⟨?_,periodic e.symm⟩
  have b1 : PrefixLE b (width r j) := prefix_trans_body (prefix_app_right ⟨d,rfl⟩) l
  have b2 : PrefixLE (width r j) t := by
    have non := RadixPhase.positive a p
    unfold t
    rw [scale_comm]
    cases k : value a p with
    | x => exact False.elim (non k)
    | app s => exact ⟨_,rfl⟩
  exact prefix_trans_body (prefix_trans_body b1 b2) ⟨c.val,splice_comm ..⟩

private theorem choose {T : Type} (n : Nat) (P : Fin n → T → Prop)
    (all : ∀ i, ∃ t, P i t) : ∃ f : Fin n → T, ∀ i, P i (f i) := by
  induction n with
  | zero =>
    exact ⟨fun i => False.elim (Nat.not_lt_zero _ i.isLt),
      fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := all ⟨0,Nat.succ_pos _⟩
    obtain ⟨f,h⟩ := ih (fun i => P i.succ) (fun i => all _)
    let g : Fin (n+1) → T := fun
      | ⟨0,_⟩ => t
      | ⟨j+1,p⟩ => f ⟨j,Nat.lt_of_succ_lt_succ p⟩
    refine ⟨g,?_⟩
    rintro ⟨i,k⟩
    cases i with
    | zero => exact ht
    | succ i => exact h ⟨i,Nat.lt_of_succ_lt_succ k⟩


private theorem join {T : Type} (u v w : List T) : (u ++ v) ++ w = u ++ (v ++ w) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons a) ih


theorem minimum (h : Exact r d 0 (Fin n)) (a : Lead r) (p : List (Letter r)) (b : Body)
    {A : Type} (f : Letter r → A → A) (init : A) (P : A → Prop)
    (correct : ∀ w, PrefixLE b (value a (w ++ p)) →
      (P (run f init w) ↔ FactorsInto (.app d) (value a (w ++ p)))) :
    ∃ embed : Fin n → A, ∀ i k, embed i = embed k → i=k := by
  obtain ⟨L,dom,cod,iff⟩ := h
  have all (i : Fin n) : ∃ w, PrefixLE b (value a (w++p)) ∧ L (value a (w++p)) i := by
    obtain ⟨x,c⟩ := cod i
    obtain ⟨w,y,z⟩ := reach a p b d x
    obtain ⟨k,g⟩ := dom (value a (w++p))
    rw [(iff _ _ _ _ c g).mp z]
    exact ⟨w,y,g⟩
  obtain ⟨rep,G⟩ := choose n _ all
  refine ⟨fun i => run f init (rep i),?_⟩
  intro i k e
  dsimp only at e
  apply (iff _ _ _ _ (G i).2 (G k).2).mp
  intro w _
  have z (l) : P (run f (run f init (rep l)) w) ↔
      FactorsInto (.app d) (run digit (value a (rep l ++ p)) w) := by
    have bound : PrefixLE b (value a ((w ++ rep l) ++ p)) := by
      rw [join];exact RadixReader.later b _ _ (G l).1 w
    rw [←append]
    apply (correct _ bound).trans
    rw [join]
    unfold value
    rw [append]
  exact (z i).symm.trans (by rw [e];exact z k)

theorem finite (h : Exact r d 0 (Fin n)) (a : Lead r) (p : List (Letter r)) (b : Body)
    {m : Nat} (f : Letter r → Fin m → Fin m) (init : Fin m) (P : Fin m → Prop)
    (correct : ∀ w, PrefixLE b (value a (w ++ p)) →
      (P (run f init w) ↔ FactorsInto (.app d) (value a (w ++ p)))) : n ≤ m := by
  obtain ⟨e,inj⟩ := minimum h a p b f init P correct
  rcases Nat.lt_or_ge m n with l|l
  · let liftIndex : Nat → Fin n := fun i =>
      if h : i ≤ m then ⟨i,Nat.le_trans (Nat.succ_le_succ h) l⟩ else ⟨m,l⟩
    have idx (i : Nat) (hi : i ≤ m) : (liftIndex i).val = i := by
      unfold liftIndex;rw [dif_pos hi]
    obtain ⟨i,j,g,t,u⟩ := PrimeOrbit.pigeon m (fun i => (e (liftIndex i)).val)
      (fun _ _ => Fin.isLt _)
    have q := congrArg Fin.val (inj (liftIndex i) (liftIndex j) (Fin.ext u))
    rw [idx i (Nat.le_trans (Nat.le_of_lt g) t),idx j t] at q
    exact False.elim (Nat.ne_of_lt g q)
  exact l

#print axioms right
#print axioms periodic
#print axioms reach
#print axioms minimum
#print axioms finite

def need (q t x : Body) : {s : Slot q // Req q t x s.val} :=
  match scanPrefix (Req q t x) (fun _ => factorDecision _ _) q with
  | .hit z h k _ => ⟨⟨z,k⟩,h⟩
  | .miss no => False.elim ((slot q (substituteArrow t x)).elim fun z h=> no z.val z.property h)

def tag (q t u : Body) (f : Body → Fin n) (x : Body) : Fin (added q t u+n) :=
  let z := rank (need q t x).val.val
  if h : z < added q t u then Fin.castAdd n ⟨z,h⟩ else Fin.natAdd (added q t u) (f x)

private theorem shifted_index {a m : Nat} {i k : Fin m} :
    Fin.natAdd a i = Fin.natAdd a k ↔ i=k := by
  constructor
  · intro e
    have cancel (n : Nat) {x y : Nat} (h : n+x=n+y) : x=y := by
      induction n with
      | zero => rw [Nat.zero_add,Nat.zero_add] at h;exact h
      | succ n ih =>
        rw [Nat.succ_add,Nat.succ_add] at h
        exact ih (Nat.succ.inj h)
    exact Fin.ext (cancel a (congrArg Fin.val e))
  exact congrArg _

theorem tag_ok (p : Profile r d j q t) (p' : Profile r d (j+1) u v)
    {f : Body → Fin n} (ok : ∀ x y, Future r d (j+1) x y ↔ f x=f y) (x y : Body) :
    Future r d j x y ↔ tag q t u f x=tag q t u f y := by
  obtain ⟨a,e⟩ := gap p p'
  have force {x y : Body} (g : rank (need q t x).val.val < added q t u) (h : Future r d j x y) :
      rank (need q t x).val.val = rank (need q t y).val.val := by
    have k := (interval_test p _ (need q t x).property).mpr ((reserve_iff e).mp g).1
    rcases (peel p).mp h with z|z
    · exact congrArg (fun s:Slot q=>rank s.val)
        ((slot_eq p (need q t x).property (need q t y).property).mp z)
    exact False.elim (z.1 k)
  unfold tag
  dsimp only
  split <;> split
  · next g k =>
      constructor
      · exact fun h=> Fin.ext (force g h)
      intro eq
      have w : rank (need q t x).val.val = rank (need q t y).val.val := congrArg Fin.val eq
      have z : (need q t x).val = (need q t y).val :=
        ((size q).2 _).symm.trans ((congrArg (place q)
          (Fin.ext w)).trans ((size q).2 _))
      exact forward p ((slot_eq p (need q t x).property (need q t y).property).mpr z)
  · next g k =>
      constructor
      · intro h
        have z := force g h
        rw [z] at g
        exact False.elim (k g)
      intro eq
      have z : rank (need q t x).val.val = added q t u + (f y).val := congrArg Fin.val eq
      rw [z] at g
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) g)
  · next g k =>
      constructor
      · intro h
        have z := force k (y:=x) (fun w h' => (h w h').symm)
        rw [z] at k
        exact False.elim (g k)
      intro eq
      have z : rank (need q t y).val.val = added q t u + (f x).val := congrArg Fin.val eq.symm
      rw [z] at k
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) k)
  next g k =>
    exact (survivors p p' e (need q t x).property (need q t y).property g k).trans
      ((ok x y).trans shifted_index.symm)

def code (r d : Body) (j : Nat) : (k : Nat) → Body → Fin (count r d j k)
  | 0 => fun x=>index (state (core r d j) x)
  | k+1 => tag (core r d j) (span r d j) (core r d (j+1)) (code r d (j+1) k)

theorem code_ok (r d : Body) (j k : Nat) (h : PrefixLE (.app d) (width r (j+k))) :
    ∀ x y, Future r d j x y ↔ code r d j k x = code r d j k y := by
  induction k generalizing j with
  | zero =>
    intro x y
    have p := computed r d j
    have b := end_layer p h
    constructor
    · intro h
      rcases (peel p).mp h with e|e
      · exact congrArg index e
      obtain ⟨s,g⟩ := slot (core r d j) (substituteArrow (span r d j) x)
      obtain ⟨a,k⟩ := s.property
      exact False.elim (e.1 ((interval_test p s g).mpr (prefix_trans_body ⟨a,congrArg Body.app k⟩ b)))
    intro e
    exact forward p (((size _).2 _).symm.trans ((congrArg (place _) e).trans ((size _).2 _)))
  | succ k ih =>
    have e : j+1+k=j+k.succ := Nat.succ_add j k
    exact tag_ok (computed r d j) (computed r d (j+1)) (ih (j+1) (by rw [e];exact h))

#print axioms need
#print axioms tag_ok
#print axioms code_ok

def Valid (r d : Body) (k : Nat) := PrefixLE (.app d) (width r k)

theorem valid (r d : Body) : Valid r d (rank d) := enough r d

theorem exact_labels {k : Nat} (h : Valid r d k) : Exact r d 0 (Fin (count r d 0 k)) :=
  descend r d 0 k (by rw [Nat.zero_add];exact h)

theorem exact_code {k : Nat} (h : Valid r d k) (x y : Body) :
    Future r d 0 x y ↔ code r d 0 k x = code r d 0 k y :=
  code_ok r d 0 k (by rw [Nat.zero_add];exact h) _ _

theorem onto (h : Exact r d 0 (Fin n)) {f : Body → Fin n}
    (k : ∀ x y, Future r d 0 x y ↔ f x=f y) (s : Fin n) :
    ∃ z, PrefixLE z d ∧ f z=s := by
  obtain ⟨L,_,cod,m⟩ := h
  obtain ⟨w,g⟩ := choose n _ cod
  let T : Fin n → Fin n := fun i=>f (w i)
  have inj (a b : Fin n) (e : T a=T b) : a=b := (m _ _ _ _ (g a) (g b)).mp ((k _ _).mpr e)
  obtain ⟨i,_,u,_,_,_,e⟩ := PrimeOrbit.loops T s id (fun _ _ v=>v)
  rw [splice_comm,interpret_splice] at e
  have back (p : Body) (a c : Fin n) (j : interpret T a p=interpret T c p) : a=c := by
    induction p with
    | x => exact j
    | app p ih => exact ih (inj _ _ j)
  let z := w (interpret T s u)
  have eq : f z = s := back _ _ _ e
  exact ⟨(state d z).val,(state d z).property,((k _ _).mp (periodic (reaches _))).trans eq⟩

def representative {k : Nat} (h : Valid r d k) (s : Fin (count r d 0 k)) :
    {x : Body // PrefixLE x d ∧ code r d 0 k x=s} :=
  match scanPrefix (fun x=>code r d 0 k x=s) (fun _=>inferInstance) d with
  | .hit x a b _ => ⟨x,b,a⟩
  | .miss no => False.elim ((onto (exact_labels h) (exact_code h) s).elim fun x g => no x g.1 g.2)

def edge {k : Nat} (h : Valid r d k) (c : Letter r) (s : Fin (count r d 0 k)) :=
  code r d 0 k (digit c (representative h s).val)

theorem move {k : Nat} (h : Valid r d k) (c : Letter r) (x : Body) :
    edge h c (code r d 0 k x) = code r d 0 k (digit c x) :=
  (exact_code h _ _).mp (right ((exact_code h _ _).mpr (representative h _).property.2) c)

theorem walk {k : Nat} (h : Valid r d k) (x : Body) (w : List (Letter r)) :
    run (edge h) (code r d 0 k x) w = code r d 0 k (run digit x w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [run,ih,move]
    rfl

theorem accepts {k : Nat} (h : Valid r d k) (x : Body) :
    code r d 0 k x=code r d 0 k .x ↔ FactorsInto (.app d) x := by
  constructor
  · intro e
    exact (((exact_code h _ _).mpr e) [] (Nat.zero_le _)).mpr (factor_zero_body _)
  intro e
  exact (exact_code h _ _).mp (periodic (Subtype.ext ((observe _ _).mpr (propagate e))))

def machine {k : Nat} (h : Valid r d k) : RadixChain.Machine r (.app d) (count r d 0 k) :=
  ⟨edge h,code r d 0 k .x,by
    intro a w
    rw [move,walk]
    have e : digit a.val .x = a.val.val := by
      unfold digit
      rw [mul_zero_right,splice_zero_right]
    rw [e]
    exact accepts h _⟩

-- Drive the descent with the first adequate width. The rank bound
-- is a termination witness, not a request to expand that large width.
def seek (r d : Body) (j : Nat) : (fuel : Nat) → Valid r d (j+fuel) →
    {i : Nat // Valid r d i}
  | 0,h => ⟨j,h⟩
  | n+1,h =>
    if e : rank (.app d) ≤ rank (width r j) then ⟨j,(rank_iff _ _).mpr e⟩
    else seek r d (j+1) n (by rw [Nat.succ_add];exact h)

def depth (r d : Body) := seek r d 0 (rank d) (by rw [Nat.zero_add];exact valid r d)
def compile (r d : Body) := machine (depth r d).property

theorem recognizes (r d : Body) (a : Lead r) (w : List (Letter r)) :
    RadixChain.test (compile r d) a w = true ↔ FactorsInto (.app d) (value a w) :=
  RadixChain.test_iff _ _ _

theorem optimal {k : Nat} (h : Valid r d k) (a : Lead r) (p : List (Letter r)) (b : Body)
    {m : Nat} (f : Letter r → Fin m → Fin m) (init : Fin m) (P : Fin m → Prop)
    (correct : ∀ w, PrefixLE b (value a (w ++ p)) →
      (P (run f init w) ↔ FactorsInto (.app d) (value a (w ++ p)))) :
    count r d 0 k ≤ m := finite (exact_labels h) a p b f init P correct

#print axioms onto
#print axioms representative
#print axioms move
#print axioms walk
#print axioms accepts
#print axioms machine
#print axioms depth
#print axioms compile
#print axioms recognizes
#print axioms optimal

private def dec := PrimeOrbit.body 8
private def eleven := PrimeOrbit.body 11
private theorem cut2 : Valid dec eleven 2 := ⟨PrimeOrbit.body 88,rfl⟩
private def two : Letter dec := ⟨double,⟨PrimeOrbit.body 7,rfl⟩⟩
private def three : Letter dec := ⟨.app double,⟨PrimeOrbit.body 6,rfl⟩⟩
#eval let f := RadixChain.test (compile dec eleven) (RadixPhase.first _)
      ((depth dec eleven).val, count dec eleven 0 2, f [two], f [three], f [RadixReader.zero _,two],
       (List.finRange (count dec eleven 0 2)).map fun s=>rank (representative cut2 s).val)
#print axioms cut2
end FreeProofAction.SuffixMachine
