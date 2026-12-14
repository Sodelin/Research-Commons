import SuffixEuclid
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Invert a state directly. A reserved label gives its own offset.
   Otherwise lift the next layer's required offset to the last Q'
   positions. Both branches then use the Euclidean decoder. No
   enumeration of potential representatives and no cache required. -/
namespace FreeProofAction.SuffixDecode
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount SuffixEuclid
open PrimeOrbit (body)
open SuffixCache (complement classify fast)
open SuffixMachine (Valid depth code need)
open RadixPhase (Letter Lead run digit value)
variable {r d q t u v x y a b s : Body} {n k j i : Nat}

theorem round (i : Nat) : rank (body i)=i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

theorem unrank (q : Body) : body (rank q)=q := by
  induction q with
  | x => rfl
  | app q ih => exact congrArg Body.app ih

theorem undo (p : Profile r d j q t) (l : PrefixLE s q) :
    (need q t (solve q t s).val).val.val=s := by
  have h := (slot_eq p (w:=⟨s,l⟩) (need q t (solve q t s).val).property (solve_ok p s)).mp rfl
  exact congrArg Subtype.val h

def lift (q t u x : Body) :=
  splice (body (rank q-rank u)) (complement u (substituteArrow t x)).val.val

theorem lift_ok (p : Profile r d j q t) (p' : Profile r d (j+1) u v) (x : Body) :
    PrefixLE (lift q t u x) q ∧ ¬ rank (lift q t u x) < added q t u ∧
      Future r d (j+1) x (solve q t (lift q t u x)).val := by
  obtain ⟨a,e⟩ := gap p p'
  have r1 : body (rank q-rank u)=a := by rw [count_gap e,unrank]
  unfold lift
  rw [r1]
  let c := complement u (substituteArrow t x)
  have m : FactorsInto (.app u) a := by
    apply factor_suffix_body (b:=.app q) _ (factors_refl_body _) (mod_iff p p').1
    rw [splice_comm,splice_right_app,e]
  have z : FactorsInto (.app u) (splice (splice a c.val.val) (substituteArrow t x)) := by
    rw [splice_assoc];exact factor_splice_body m c.property
  refine ⟨?_,fun h=>impossible ((reserve_iff e).mp h).2 ⟨c.val.val,rfl⟩,
    forward p' ((times (mod_iff p p').2).mp
      (shifted z (factors_trans (mod_iff p p').1 (solve_ok p _))))⟩
  obtain ⟨w,h⟩ := c.val.property
  exact ⟨w,by rw [splice_assoc,h,e]⟩

private theorem rest {a i n : Nat} (g : ¬ i < a) (h : i < a+n) :
    i-a<n ∧ a+(i-a)=i := by
  induction a generalizing i with
  | zero => rw [Nat.zero_add] at h;rw [Nat.zero_add];exact ⟨h,rfl⟩
  | succ a ih =>
    cases i with
    | zero => exact False.elim (g (Nat.succ_pos _))
    | succ i =>
      rw [Nat.succ_add] at h
      have z := ih (fun k=>g (Nat.succ_lt_succ k)) (Nat.lt_of_succ_lt_succ h)
      rw [Nat.succ_sub_succ,Nat.succ_add,z.2]
      exact ⟨z.1,rfl⟩

def raw (r d : Body) (j : Nat) : Nat → Nat → Body
  | 0, i => body i
  | k+1, i =>
    let q := core r d j
    let t := span r d j
    let u := core r d (j+1)
    let a := added q t u
    let s := if i<a then body i else lift q t u (raw r d (j+1) k (i-a))
    (solve q t s).val

theorem raw_ok (r d : Body) (j k : Nat) (h : Valid r d (j+k)) (i : Nat)
    (l : i < count r d j k) :
    PrefixLE (raw r d j k i) (core r d j) ∧ (code r d j k (raw r d j k i)).val=i := by
  induction k generalizing j i with
  | zero =>
    have g : PrefixLE (body i) (core r d j) := (rank_iff _ _).mpr (by
      rw [round];exact Nat.le_of_succ_le_succ l)
    refine ⟨g,?_⟩
    have v1 : state (core r d j) (body i) = ⟨_,g⟩ := reaches ⟨_,g⟩
    change (index (state (core r d j) (body i))).val=i
    rw [v1]
    exact round i
  | succ k ih =>
    let q := core r d j
    let t := span r d j
    let u := core r d (j+1)
    have p := computed r d j
    have p' := computed r d (j+1)
    rw [raw]
    refine ⟨(solve _ _ _).property,?_⟩
    rw [code,SuffixMachine.tag]
    by_cases e : i < added q t u
    · have g : PrefixLE (body i) q := by
        obtain ⟨a,w⟩ := gap p p'
        have v1 : rank (body i) < added q t u := by rw [round];exact e
        exact prefix_trans_body (prefix_trans_body (prefix_app_right (prefix_refl _))
            ((reserve_iff w).mp v1).2) ⟨u,w⟩
      rw [if_pos e,undo p g,round,dif_pos e]
      rfl
    have v1 := rest (a:=added q t u) (n:=count r d (j+1) k) e l
    have hk : Valid r d (j+1+k) := by rw [Nat.succ_add];exact h
    have g := ih (j+1) hk _ v1.1
    have z := lift_ok p p' (raw r d (j+1) k (i-added q t u))
    rw [if_neg e,undo p z.1,dif_neg z.2.1,←(SuffixMachine.code_ok _ _ _ _ hk _ _).mp z.2.2]
    change added q t u + _ = _
    rw [g.2,v1.2]

#print axioms round
#print axioms undo
#print axioms lift_ok
#print axioms raw
#print axioms raw_ok

def decode (r d : Body) (k : Nat) (i : Fin (count r d 0 k)) := raw r d 0 k i.val

theorem small (r d : Body) (k : Nat) (h : Valid r d k) (i : Fin (count r d 0 k)) :
    PrefixLE (decode r d k i) d := by
  have p := computed r d 0
  have g : PrefixLE (.app (core r d 0)) (.app d) :=
    factor_prefix_of_nonzero ⟨_,(scale_comm ..).trans p.modulus⟩ (fun z=>nomatch z)
  exact prefix_trans_body (raw_ok r d 0 k (by rw [Nat.zero_add];exact h) i.val i.isLt).1
    (prefix_strip_app_body g)

theorem section_ok (h : Valid r d k) (i : Fin (count r d 0 k)) :
    classify r d 0 k (decode r d k i)=i :=
  (fast ..).trans (Fin.ext (raw_ok r d 0 k (by rw [Nat.zero_add];exact h) i.val i.isLt).2)

def edge (r d : Body) (k : Nat) (b : Letter r) (i : Fin (count r d 0 k)) :=
  classify r d 0 k (digit b (decode r d k i))

theorem equal_edge (h : Valid r d k) (b : Letter r) (i : Fin (count r d 0 k)) :
    edge r d k b i = SuffixMachine.edge h b i := by
  rw [edge,fast]
  have g := section_ok h i
  rw [fast] at g
  exact (SuffixMachine.move h b (decode r d k i)).symm.trans (congrArg (SuffixMachine.edge h b) g)

theorem equal_run (h : Valid r d k) (i : Fin (count r d 0 k)) (w : List (Letter r)) :
    run (edge r d k) i w = run (SuffixMachine.edge h) i w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [run,run,ih,equal_edge h]

def machine (h : Valid r d k) : RadixChain.Machine r (.app d) (count r d 0 k) :=
  ⟨edge r d k,classify r d 0 k .x,by
    intro a w
    rw [equal_run h,equal_edge h,fast]
    exact (SuffixMachine.machine h).spec _ _⟩

def compile (r d : Body) := machine (depth r d).property

theorem recognizes (r d : Body) (a : Lead r) (w : List (Letter r)) :
    RadixChain.test (compile r d) a w = true ↔ FactorsInto (.app d) (value a w) :=
  RadixChain.test_iff _ _ _

#print axioms small
#print axioms section_ok
#print axioms equal_edge
#print axioms equal_run
#print axioms machine
#print axioms compile
#print axioms recognizes

#eval let r := body 8
      let d := body 11
      let f := fun i => rank (decode r d 2 i)
      ((depth r d).val,(List.finRange (count r d 0 2)).map f)
end FreeProofAction.SuffixDecode
