import SuffixDecode
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- An adjacent repeat is an exact test for a stationary modulus tail.
   Stopping there preserves state numbers and decoded representatives,
   not just the final answer. -/
namespace FreeProofAction.SuffixStop
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount
open SuffixMachine (Valid code need)
open SuffixCache (classify fast)
open SuffixDecode (raw decode edge)
open RadixPhase (base Letter Lead run digit value)
variable {r d q t x y : Body} {n j k i : Nat}

def Stable (r d : Body) (j : Nat) := core r d j = core r d (j+1)

theorem zeroth (r d : Body) : core r d 0 = d := by
  apply Body.app.inj
  apply factors_sources_ext_body
  intro x
  apply (reduce (computed r d 0) x).symm.trans
  rw [width,scale_comm,mul_unit_right]

theorem coprime (h : RadixReader.Coprime r d) : Stable r d 0 := by
  apply Body.app.inj
  apply factors_sources_ext_body
  intro x
  apply Iff.trans _ (adjacent (computed r d 0) (computed r d 1) x).symm
  rw [zeroth]
  exact ⟨fun g=>by rw [scale_comm];exact factor_scale_right_body g _,RadixReader.unscale h⟩

theorem next (h : Stable r d j) : Stable r d (j+1) := by
  apply Body.app.inj
  apply factors_sources_ext_body
  intro x
  apply (adjacent (computed r d j) (computed r d (j+1)) x).trans
  rw [show core r d j = core r d (j+1) from h]
  exact (adjacent (computed r d (j+1)) (computed r d (j+1+1)) x).symm

theorem stationary (h : Stable r d j) (l : j≤k) : core r d k = core r d j ∧ Stable r d k := by
  induction l with
  | refl => exact ⟨rfl,h⟩
  | step _ ih => exact ⟨Eq.trans (Eq.symm ih.2) ih.1,next ih.2⟩

theorem exact_stability (r d : Body) (j : Nat) :
    Stable r d j ↔ ∀ k, j≤k → core r d k = core r d j :=
  ⟨fun h _ l => (stationary h l).1,fun h => (h _ (Nat.le_succ j)).symm⟩

theorem constant_count (h : Stable r d j) (n : Nat) :
    count r d j n=rank (.app (core r d j)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [count,ih (next h),added,←show core r d j = core r d (j+1) from h]
    rw [count_gap (q:=core r d j) (a:=.x) (u:=core r d j) rfl]
    cases rank (span r d j) <;> exact Nat.zero_add _

theorem constant_code (h : Stable r d j) (n : Nat) (x : Body) :
    (code r d j n x).val = rank (state (core r d j) x).val := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have z : added (core r d j) (span r d j) (core r d (j+1))=0 := by
      rw [added,←show core r d j = core r d (j+1) from h,count_gap (q:=core r d j) (a:=.x) (u:=core r d j) rfl]
      cases rank (span r d j) <;> rfl
    rw [code,SuffixMachine.tag,dif_neg (fun l=>Nat.not_lt_zero _ (z ▸ l))]
    change added _ _ _ + (code _ _ _ _ _).val = _
    rw [z,Nat.zero_add,ih (next h),←show core r d j = core r d (j+1) from h]

theorem flat_lift (p : Profile r d j q t) (l : PrefixLE x q) :
    (SuffixEuclid.solve q t (SuffixDecode.lift q t q x)).val = x := by
  rw [SuffixDecode.lift,count_gap (q:=q) (a:=.x) (u:=q) rfl]
  let b := SuffixCache.complement q (substituteArrow t x)
  have g : Req q t x b.val.val := b.property
  have eq := (slot_eq p g (SuffixEuclid.solve_ok p b.val.val)).mpr rfl
  have e : state q x=⟨x,l⟩ := reaches ⟨x,l⟩
  rw [e,reaches] at eq
  exact congrArg Subtype.val eq.symm

theorem constant_raw (h : Stable r d j) (n : Nat) (i : Nat)
    (l : i<rank (.app (core r d j))) : raw r d j n i = PrimeOrbit.body i := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have z : added (core r d j) (span r d j) (core r d (j+1))=0 := by
      rw [added,←show core r d j = core r d (j+1) from h,count_gap (q:=core r d j) (a:=.x) (u:=core r d j) rfl]
      cases rank (span r d j) <;> rfl
    have h1 : core r d j = core r d (j+1) := h
    have l' : i<rank (.app (core r d (j+1))) := by rw [←h1];exact l
    rw [raw,z,if_neg (Nat.not_lt_zero i),Nat.sub_zero,ih (next h) l',←h1]
    exact flat_lift (computed ..) ((rank_iff _ _).mpr
      (by rw [SuffixDecode.round];exact Nat.le_of_succ_le_succ l))

#print axioms zeroth
#print axioms coprime
#print axioms next
#print axioms stationary
#print axioms exact_stability
#print axioms constant_count
#print axioms constant_code
#print axioms flat_lift
#print axioms constant_raw

theorem extend (h : Stable r d (j+k)) (n : Nat) :
    count r d j (k+n) = count r d j k ∧
    (∀ x, (code r d j (k+n) x).val = (code r d j k x).val) ∧
    ∀ i, i<count r d j k → raw r d j (k+n) i = raw r d j k i := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨constant_count h n,constant_code h n,constant_raw h n⟩
  | succ k ih =>
    have h' : Stable r d (j+1+k) := by rw [Nat.succ_add];exact h
    obtain ⟨n1,c1,r1⟩ := ih h'
    rw [Nat.succ_add]
    refine ⟨by rw [count,count,n1],?_,?_⟩
    · intro x
      rw [code,code,SuffixMachine.tag,SuffixMachine.tag]
      split
      · rfl
      change _ + (code r d (j+1) (k+n) x).val = _ + (code r d (j+1) k x).val
      rw [c1]
    · intro i l
      rw [raw,raw]
      split
      · rfl
      next e =>
        let a := added (core r d j) (span r d j) (core r d (j+1))
        have rest (m b i : Nat) (g : ¬i<m) (p : i<m+b) : i-m<b := by
          induction m generalizing i with
          | zero => rw [Nat.zero_add] at p;exact p
          | succ m ih =>
            cases i with
            | zero => exact False.elim (g (Nat.succ_pos _))
            | succ i =>
              rw [Nat.succ_add] at p
              rw [Nat.succ_sub_succ]
              exact ih i (fun z=>g (Nat.succ_lt_succ z)) (Nat.lt_of_succ_lt_succ p)
        rw [r1 _ (rest a (count r d (j+1) k) i e l)]

theorem late (h : Valid r d j) (l : j≤k) : Valid r d k := by
  induction l with
  | refl => exact h
  | @step n _ ih => exact prefix_trans_body ih ⟨substituteArrow (.app r) (width r n),rfl⟩

theorem future (h : Stable r d j) (x y : Body) :
    Future r d j x y ↔ state (core r d j) x = state (core r d j) y := by
  refine ⟨?_,forward (computed ..)⟩
  intro f
  have v := late (SuffixMachine.valid r d) (Nat.le_add_left (rank d) j)
  have z := congrArg Fin.val ((SuffixMachine.code_ok r d j (rank d) v x y).mp f)
  rw [constant_code h,constant_code h] at z
  exact Subtype.ext ((SuffixDecode.unrank _).symm.trans
    ((congrArg PrimeOrbit.body z).trans (SuffixDecode.unrank _)))

#print axioms extend
#print axioms late
#print axioms future
def Stop (r d : Body) (k : Nat) := Stable r d k ∨ Valid r d k

theorem high (r d : Body) (k : Nat) : Valid r d (k+rank d) :=
  late (SuffixMachine.valid r d) (Nat.le_add_left _ _)

theorem exact_code (h : Stop r d k) (x y : Body) :
    Future r d 0 x y ↔ classify r d 0 k x = classify r d 0 k y := by
  rw [fast,fast]
  rcases h with s|v
  · have l := (extend (j:=0) (k:=k) (r:=r) (d:=d) (by rw [Nat.zero_add];exact s) (rank d)).2.1
    apply (SuffixMachine.exact_code (high r d k) _ _).trans
    exact ⟨fun e=>Fin.ext ((l x).symm.trans ((congrArg Fin.val e).trans (l y))),
      fun e=>Fin.ext ((l x).trans ((congrArg Fin.val e).trans (l y).symm))⟩
  exact SuffixMachine.exact_code v _ _

theorem decode_ok (h : Stop r d k) (i : Fin (count r d 0 k)) :
    PrefixLE (decode r d k i) d ∧ classify r d 0 k (decode r d k i)=i := by
  rcases h with s|v
  · obtain ⟨n1,c1,r1⟩ := extend (j:=0) (k:=k) (r:=r) (d:=d)
      (by rw [Nat.zero_add];exact s) (rank d)
    let u : Fin (count r d 0 (k+rank d)) := ⟨i.val,by rw [n1];exact i.isLt⟩
    have e : decode r d (k+rank d) u = decode r d k i := r1 _ i.isLt
    have p := SuffixDecode.small _ _ _ (high r d k) u
    have q := SuffixDecode.section_ok (high r d k) u
    rw [e] at p q
    rw [fast] at q ⊢
    exact ⟨p,Fin.ext ((c1 _).symm.trans (congrArg Fin.val q))⟩
  exact ⟨SuffixDecode.small _ _ _ v i,SuffixDecode.section_ok v i⟩

theorem move (h : Stop r d k) (b : Letter r) (x : Body) :
    edge r d k b (classify r d 0 k x) = classify r d 0 k (digit b x) :=
  (exact_code h _ _).mp (SuffixMachine.right ((exact_code h _ _).mpr (decode_ok h _).2) b)

theorem walk (h : Stop r d k) (x : Body) (w : List (Letter r)) :
    run (edge r d k) (classify r d 0 k x) w = classify r d 0 k (run digit x w) := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [run,ih,move h];rfl

theorem accepts (h : Stop r d k) (x : Body) :
    classify r d 0 k x = classify r d 0 k .x ↔ FactorsInto (.app d) x :=
  (exact_code h _ _).symm.trans ((SuffixMachine.exact_code (high r d k) _ _).trans
    (SuffixMachine.accepts (high r d k) _))

def machine (h : Stop r d k) : RadixChain.Machine r (.app d) (count r d 0 k) :=
  ⟨edge r d k,classify r d 0 k .x,by
    intro a w
    rw [move h,walk h]
    have e : digit a.val .x = a.val.val := by
      unfold digit
      rw [mul_zero_right,splice_zero_right]
    rw [e]
    exact accepts h _⟩

theorem optimal (h : Stop r d k) (a : Lead r) (p : List (Letter r)) (b : Body)
    {m : Nat} (f : Letter r → Fin m → Fin m) (init : Fin m) (P : Fin m → Prop)
    (correct : ∀ w, PrefixLE b (value a (w ++ p)) →
      (P (run f init w) ↔ FactorsInto (.app d) (value a (w ++ p)))) :
    count r d 0 k ≤ m := by
  rcases h with s|v
  · have e := (extend (j:=0) (k:=k) (r:=r) (d:=d) (by rw [Nat.zero_add];exact s) (rank d)).1
    exact Nat.le_trans (Nat.le_of_eq e.symm) (SuffixMachine.optimal (high r d k) a p b f init P correct)
  exact SuffixMachine.optimal v a p b f init P correct

#print axioms exact_code
#print axioms decode_ok
#print axioms move
#print axioms walk
#print axioms accepts
#print axioms machine
#print axioms optimal

def seek (r d : Body) (j : Nat) : (fuel : Nat) → Valid r d (j+fuel) →
    {i : Nat // Stop r d i}
  | 0,h => ⟨j,.inr h⟩
  | n+1,h =>
    if v : rank (.app d) ≤ rank (width r j) then ⟨j,.inr ((rank_iff _ _).mpr v)⟩
    else if e : rank (core r d j) = rank (core r d (j+1)) then
      ⟨j,.inl ((SuffixDecode.unrank _).symm.trans
        ((congrArg PrimeOrbit.body e).trans (SuffixDecode.unrank _)))⟩
    else seek r d (j+1) n (by rw [Nat.succ_add];exact h)

theorem immediate (h : Stable r d j) (n : Nat) (v : Valid r d (j+n)) :
    (seek r d j n v).val = j := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [seek]
    split
    · rfl
    rw [dif_pos (congrArg rank h)]

def depth (r d : Body) := seek r d 0 (rank d) (high r d 0)

theorem depth_zero (h : RadixReader.Coprime r d) : (depth r d).val=0 :=
  immediate (coprime h) _ _

def compile (r d : Body) := machine (depth r d).property

theorem recognizes (r d : Body) (a : Lead r) (w : List (Letter r)) :
    RadixChain.test (compile r d) a w = true ↔ FactorsInto (.app d) (value a w) :=
  RadixChain.test_iff _ _ _

#print axioms seek
#print axioms immediate
#print axioms depth_zero
#print axioms compile
#print axioms recognizes

-- For each decimal divisor: previous width depth, new depth, exact states.
#eval let r := PrimeOrbit.body 8
      [1,11,12,14,16,28,49].map fun m =>
        let d := PrimeOrbit.body (m-1)
        (m,(SuffixMachine.depth r d).val,(depth r d).val,count r d 0 (depth r d).val)

end FreeProofAction.SuffixStop
