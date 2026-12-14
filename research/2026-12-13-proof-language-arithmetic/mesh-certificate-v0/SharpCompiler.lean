import SuffixSharp
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Transport of the direct SuffixDecode codec to the least semantic
   terminal depth from SuffixSharp. No search over residues, and no
   change to the classifier or decoder implementations. -/
namespace FreeProofAction.SuffixSharp
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount SuffixEuclid
open PrimeOrbit (body)
open SuffixDecode (raw edge round undo lift_ok decode)
open SuffixMachine (code)
open SuffixCache (fast classify)
open RadixPhase (Letter Lead run digit value)
variable {r d x y : Body} {j k n : Nat}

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

theorem raw_ok (r d : Body) (j k : Nat) (h : Ready r d (j+k)) (i : Nat)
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
    have hk : Ready r d (j+1+k) := by rw [Nat.succ_add];exact h
    have g := ih (j+1) hk _ v1.1
    have z := lift_ok p p' (raw r d (j+1) k (i-added q t u))
    rw [if_neg e,undo p z.1,dif_neg z.2.1,←(exact_code hk _ _).mp z.2.2]
    change added q t u + _ = _
    rw [g.2,v1.2]


theorem complete (h : Ready r d k) (x y : Body) :
    Future r d 0 x y ↔ classify r d 0 k x = classify r d 0 k y := by
  rw [fast,fast]
  exact exact_code (by rw [Nat.zero_add];exact h) _ _

theorem decode_ok (h : Ready r d k) (i : Fin (count r d 0 k)) :
    PrefixLE (decode r d k i) d ∧ classify r d 0 k (decode r d k i)=i := by
  have z := raw_ok r d 0 k (by rw [Nat.zero_add];exact h) i.val i.isLt
  rw [SuffixStop.zeroth] at z
  exact ⟨z.1,(fast ..).trans (Fin.ext z.2)⟩

theorem move (h : Ready r d k) (b : Letter r) (x : Body) :
    edge r d k b (classify r d 0 k x) = classify r d 0 k (digit b x) :=
  (complete h _ _).mp (SuffixMachine.right ((complete h _ _).mpr (decode_ok h _).2) b)

theorem walk (h : Ready r d k) (x : Body) (w : List (Letter r)) :
    run (edge r d k) (classify r d 0 k x) w = classify r d 0 k (run digit x w) := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [run,ih,move h];rfl

theorem accepts (h : Ready r d k) (x : Body) :
    classify r d 0 k x = classify r d 0 k .x ↔ FactorsInto (.app d) x :=
  (complete h _ _).symm.trans ((SuffixMachine.exact_code (SuffixStop.high r d k) _ _).trans
    (SuffixMachine.accepts (SuffixStop.high r d k) _))

def machine (h : Ready r d k) : RadixChain.Machine r (.app d) (count r d 0 k) :=
  ⟨edge r d k,classify r d 0 k .x,by
    intro a w
    rw [move h,walk h]
    have e : digit a.val .x = a.val.val := by
      unfold digit
      rw [mul_zero_right,splice_zero_right]
    rw [e]
    exact accepts h _⟩

theorem optimal (h : Ready r d k) (a : Lead r) (p : List (Letter r)) (b : Body)
    {m : Nat} (f : Letter r → Fin m → Fin m) (init : Fin m) (P : Fin m → Prop)
    (correct : ∀ w, PrefixLE b (value a (w ++ p)) →
      (P (run f init w) ↔ FactorsInto (.app d) (value a (w ++ p)))) :
    count r d 0 k ≤ m :=
  SuffixMachine.finite (exact_count (by rw [Nat.zero_add];exact h)) a p b f init P correct

def compile (r d : Body) := machine (necessary ((least r d _).mp (Nat.le_refl _)))

theorem recognizes (r d : Body) (a : Lead r) (w : List (Letter r)) :
    RadixChain.test (compile r d) a w = true ↔ FactorsInto (.app d) (value a w) :=
  RadixChain.test_iff _ _ _

#print axioms raw_ok
#print axioms complete
#print axioms decode_ok
#print axioms move
#print axioms walk
#print axioms accepts
#print axioms machine
#print axioms optimal
#print axioms compile
#print axioms recognizes
#eval let r := body 8
      let d := body 15
      let k := depth r d
      let f := RadixChain.test (compile r d) (RadixPhase.first _)
      let d6 : Letter r := ⟨body 6,⟨body 3,rfl⟩⟩
      let d7 : Letter r := ⟨body 7,⟨body 2,rfl⟩⟩
      (k,count r d 0 k,f [d6],f [d7],f [RadixReader.zero _,d6])
end FreeProofAction.SuffixSharp
