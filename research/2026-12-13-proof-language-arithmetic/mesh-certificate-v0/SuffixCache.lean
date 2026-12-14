import SuffixMachine
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
namespace FreeProofAction.SuffixCache
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount
open RadixPhase (digit Letter Lead value run)
open SuffixMachine (Valid depth code need)
variable {r d t q x : Body} {n j k : Nat}

-- Complement is zero at exact divisibility, otherwise one beyond
-- the remaining slack in the Euclidean split.
def complement (q y : Body) : {s : Slot q // FactorsInto (.app q) (splice s.val y)} :=
  let z := split q y
  match e : z.r with
  | .x => ⟨home q,by
      have l : splice (substituteArrow z.q (.app q)) z.r = y := (split_ok q y).2
      rw [e,splice_zero_right,scale_comm] at l
      exact ⟨z.q,l⟩⟩
  | .app u => by
      have l : splice (.app z.left) z.r = .app q := (split_ok q y).1
      rw [e] at l
      have p : PrefixLE (.app z.left) q := ⟨u,Body.app.inj ((splice_right_app _ _).symm.trans l)⟩
      refine ⟨⟨_,p⟩,?_⟩
      have m : splice (substituteArrow z.q (.app q)) z.r = y := (split_ok q y).2
      rw [e,scale_comm,splice_comm] at m
      change FactorsInto (.app q) (splice (.app z.left) y)
      rw [←m,←splice_assoc,l]
      exact factor_splice_body (factors_refl_body _) ⟨z.q,rfl⟩

theorem same_need (q t x : Body) :
    (complement q (substituteArrow t x)).val = (need q t x).val := by
  have k := (complement q (substituteArrow t x)).property
  have g := (need q t x).property
  unfold Req at g
  rw [splice_comm] at k g
  exact (reaches _).symm.trans ((shifted k g).trans (reaches _))

def classify (r d : Body) (j : Nat) : (k : Nat) → Body → Fin (count r d j k)
  | 0 => fun x=> index (state (core r d j) x)
  | k+1 => fun x =>
    let q := core r d j
    let u := core r d (j+1)
    let t := span r d j
    let z := rank (complement q (substituteArrow t x)).val.val
    if h : z < added q t u then Fin.castAdd (count r d (j+1) k) ⟨z,h⟩
    else Fin.natAdd (added q t u) (classify r d (j+1) k x)

theorem fast (r d : Body) (j k : Nat) (x : Body) :
    classify r d j k x = code r d j k x := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [classify,code,SuffixMachine.tag]
    dsimp only
    rw [same_need,ih]

#print axioms complement
#print axioms same_need
#print axioms fast

-- Array laws by constructor reduction. No extensionality or quotient.
structure Cache (n : Nat) where
  a : Array Body
  size : a.size = n

private theorem replica (n : Nat) : (List.replicate n Body.x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem resized (l : List Body) (i : Nat) (x : Body) : (l.set i x).length=l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons y l ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i)

private theorem access (l : List Body) (i j : Nat) (x : Body) (g : i<l.length) (h : j<l.length)
    (k : j<(l.set i x).length) :
    (l.set i x).get ⟨j,k⟩ = if i=j then x else l.get ⟨j,h⟩ := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ g)
  | cons y l ih =>
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    next i j =>
      have w := ih i j (Nat.lt_of_succ_lt_succ g) (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ k)
      split
      next e => rw [if_pos (Nat.succ.inj e)] at w;exact w
      next e => rw [if_neg (fun z=>e (congrArg Nat.succ z))] at w;exact w

def empty (n : Nat) : Cache n := ⟨Array.replicate n .x,replica n⟩

def fetch (c : Cache n) (i : Fin n) : Body := c.a[i.val]'(c.size.symm ▸ i.isLt)

def put (c : Cache n) (i : Fin n) (x : Body) : Cache n :=
  ⟨c.a.set i.val x (c.size.symm ▸ i.isLt),(resized c.a.toList i.val x).trans c.size⟩

theorem fetch_put (c : Cache n) (i j : Fin n) (x : Body) :
    fetch (put c i x) j = if i.val=j.val then x else fetch c j :=
  access c.a.toList i.val j.val x (show i.val < c.a.size from c.size.symm ▸ i.isLt)
    (show j.val < c.a.size from c.size.symm ▸ j.isLt)
    (show j.val < (put c i x).a.size from (put c i x).size.symm ▸ j.isLt)

-- One pass over the residues, scattering entries to their final state.
-- Multiple residues in a single class overwrite the same cell safely.
def scatter (f : Body → Fin n) : Body → Cache n
  | .x => put (empty n) (f .x) .x
  | .app b => put (scatter f b) (f (.app b)) (.app b)

theorem scattered (f : Body → Fin n) (b : Body) (z : Body) (h : PrefixLE z b) :
    f (fetch (scatter f b) (f z)) = f z := by
  induction b with
  | x =>
    rw [prefix_zero_only h,scatter,fetch_put,if_pos rfl]
  | app b ih =>
    rw [scatter,fetch_put]
    split
    next e => exact Fin.ext e
    next e =>
      rcases prefix_next_dichotomy z b with k|k
      · exact ih k
      have t := prefix_antisymm h k
      exact False.elim (e (congrArg (fun a=> (f a).val) t.symm))

#print axioms fetch_put
#print axioms scattered


theorem bounded (f : Body → Fin n) (b z : Body) (p : PrefixLE z b) :
    PrefixLE (fetch (scatter f b) (f z)) b := by
  induction b with
  | x =>
    rw [prefix_zero_only p,scatter,fetch_put,if_pos rfl]
    exact prefix_refl _
  | app b ih =>
    rw [scatter,fetch_put]
    split
    next => exact prefix_refl _
    next e =>
      rcases prefix_next_dichotomy z b with k|k
      · exact prefix_app_right (ih k)
      have t := prefix_antisymm p k
      exact False.elim (e (congrArg (fun a=> (f a).val) t.symm))

def Fits (r d : Body) (k : Nat) (c : Cache (count r d 0 k)) :=
  ∀ i, classify r d 0 k (fetch c i) = i

def each : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => f ⟨0,Nat.succ_pos _⟩ && each n (fun i=>f i.succ)

theorem each_iff (n : Nat) (f : Fin n → Bool) :
    each n f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i=>False.elim (Nat.not_lt_zero _ i.isLt),fun _=>rfl⟩
  | succ n ih =>
    rw [each]
    constructor
    · intro g
      have z : f ⟨0,Nat.succ_pos _⟩ = true ∧ each n (fun i=>f i.succ) = true := by
        cases p : f ⟨0,Nat.succ_pos _⟩ with
        | false => rw [p] at g;nomatch g
        | true => rw [p] at g;exact ⟨rfl,g⟩
      rintro ⟨i,k⟩
      cases i with
      | zero => exact z.1
      | succ i => exact (ih _).mp z.2 ⟨i,Nat.lt_of_succ_lt_succ k⟩
    intro h
    rw [h]
    exact (ih _).mpr (fun i=>h i.succ)

def check (r d : Body) (k : Nat) (c : Cache (count r d 0 k)) :=
  each _ (fun i=> decide (classify r d 0 k (fetch c i) = i))

theorem check_iff (c : Cache (count r d 0 k)) :
    check r d k c = true ↔ Fits r d k c := by
  apply (each_iff ..).trans
  exact ⟨fun h i=>of_decide_eq_true (h i),fun h i=>decide_eq_true (h i)⟩

def assemble (r d : Body) (k : Nat) := scatter (classify r d 0 k) d

theorem complete (h : Valid r d k) : Fits r d k (assemble r d k) := by
  intro i
  obtain ⟨x,p,e⟩ := SuffixMachine.onto (SuffixMachine.exact_labels h) (SuffixMachine.exact_code h) i
  have g : classify r d 0 k x = i := (fast ..).trans e
  rw [←g]
  exact scattered _ _ _ p


theorem compact (h : Valid r d k) (i : Fin (count r d 0 k)) :
    PrefixLE (fetch (assemble r d k) i) d := by
  obtain ⟨x,p,e⟩ := SuffixMachine.onto (SuffixMachine.exact_labels h) (SuffixMachine.exact_code h) i
  have g : classify r d 0 k x = i := (fast ..).trans e
  rw [←g]
  exact bounded _ _ _ p

def edge (r d : Body) (k : Nat) (c : Cache (count r d 0 k))
    (b : Letter r) (i : Fin (count r d 0 k)) := classify r d 0 k (digit b (fetch c i))

theorem equal_edge (h : Valid r d k) {c : Cache (count r d 0 k)} (v : Fits r d k c)
    (b : Letter r) (i : Fin (count r d 0 k)) :
    edge r d k c b i = SuffixMachine.edge h b i := by
  rw [edge,fast]
  have g := v i
  rw [fast] at g
  exact (SuffixMachine.move h b (fetch c i)).symm.trans (congrArg (SuffixMachine.edge h b) g)

theorem equal_run (h : Valid r d k) {c : Cache (count r d 0 k)} (v : Fits r d k c)
    (i : Fin (count r d 0 k)) (w : List (Letter r)) :
    run (edge r d k c) i w = run (SuffixMachine.edge h) i w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [run,run,ih,equal_edge h v]

def machine (h : Valid r d k) (c : Cache (count r d 0 k)) (v : Fits r d k c) :
    RadixChain.Machine r (.app d) (count r d 0 k) :=
  ⟨edge r d k c,classify r d 0 k .x,by
    intro a w
    rw [equal_run h v,equal_edge h v,fast]
    exact (SuffixMachine.machine h).spec _ _⟩

def checked (h : Valid r d k) (c : Cache (count r d 0 k)) :
    Option (RadixChain.Machine r (.app d) (count r d 0 k)) :=
  if e : check r d k c = true then some (machine h c ((check_iff c).mp e)) else none

def compile (r d : Body) :=
  machine (depth r d).property (assemble r d (depth r d).val) (complete (depth r d).property)

theorem recognizes (r d : Body) (a : Lead r) (w : List (Letter r)) :
    RadixChain.test (compile r d) a w = true ↔ FactorsInto (.app d) (value a w) :=
  RadixChain.test_iff _ _ _

#print axioms each_iff
#print axioms check_iff
#print axioms complete
#print axioms compact
#print axioms equal_edge
#print axioms equal_run
#print axioms machine
#print axioms checked
#print axioms compile
#print axioms recognizes
end FreeProofAction.SuffixCache
