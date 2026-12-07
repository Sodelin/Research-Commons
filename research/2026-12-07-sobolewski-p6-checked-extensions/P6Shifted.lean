import P6Headline1200
namespace P6Shifted

def bump (M b n : Nat) : Nat := if n=0 then 0 else if n%M=b then 1 else 0

def mask (M b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,n => mask M b k n + bump M b (2^k*n)

theorem repeated (C : Nat → Nat) (M b : Nat)
    (hd : ∀ n, C (2*n) = bump M b n + C n) (k n : Nat) :
    C (2^k*n) = C n + mask M b k n := by
  induction k with
  | zero => simp [mask]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc, hd, ih, mask]
    omega

theorem bumpCongr (M b n v : Nat) (hn : 0<n) (hv : 0<v) (h : n%M=v%M) :
    bump M b n = bump M b v := by simp [bump,show n≠0 by omega,show v≠0 by omega,h]

theorem maskCongr (M b k n v : Nat) (hn : 0<n) (hv : 0<v) (h : n%M=v%M) :
    mask M b k n = mask M b k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh : (2^k*n)%M=(2^k*v)%M := by
      rw [Nat.mul_mod (2^k) n, Nat.mul_mod (2^k) v, h]
    rw [mask,mask,ih,bumpCongr M b _ _ (Nat.mul_pos (Nat.two_pow_pos _) hn)
      (Nat.mul_pos (Nat.two_pow_pos _) hv) hh]

def MaskChange (M b k a d i : Nat) : Prop :=
  mask M b k (a+i*d)%2 ≠ mask M b k a%2

theorem bounded (M b k a d : Nat) (hM : 0<M) (hd : 0<d) :
    (∃ j, 0<j ∧ MaskChange M b k a d j) →
    ∃ j, 0<j ∧ j≤M ∧ MaskChange M b k a d j := by
  rintro ⟨j,hj,h⟩
  obtain ⟨r,hr,hR,hrem⟩ :=
    P6Congruence.positiveHitRepresentative M ((j*d)%M) d j hM
      (show P6Congruence.Hit M ((j*d)%M) d j by rfl)
  -- The representative is selected by the existing product-residue theorem.
  refine ⟨r,hr,hR,?_⟩
  have hh : (a+r*d)%M=(a+j*d)%M := by
    rw [Nat.add_mod a (r*d), Nat.add_mod a (j*d)]
    rw [show (r*d)%M=(j*d)%M from hrem]
  have hx := maskCongr M b k _ _ (Nat.add_pos_right _ (Nat.mul_pos hr hd))
    (Nat.add_pos_right _ (Nat.mul_pos hj hd)) hh
  unfold MaskChange at *
  simpa only [hx] using h

def Same (C : Nat → Nat) (a d k : Nat) : Prop :=
  ∀ n, (∀ i, 0<i → i≤n → C (a+i*d)%2=C a%2) ↔
       (∀ i, 0<i → i≤n → C (2^k*(a+i*d))%2=C (2^k*a)%2)

def Criterion (C : Nat → Nat) (M b k a d : Nat) : Prop :=
  (¬ ∃ j, 0<j ∧ MaskChange M b k a d j) ∨
  ∃ r, 0<r ∧ r≤M ∧ MaskChange M b k a d r ∧
    (∀ j, 0<j → j<r → ¬MaskChange M b k a d j) ∧
    ∃ j, 0<j ∧ j<r ∧ C (a+j*d)%2≠C a%2

theorem exact (C : Nat → Nat) (M b k a d : Nat)
    (hM : 0<M) (hd : 0<d) (hb : ∀ n, C (2*n)=bump M b n+C n) :
    Same C a d k ↔ Criterion C M b k a d := by
  classical
  let left := fun i => decide (C (a+i*d)%2≠C a%2)
  let right := fun i => decide (C (2^k*(a+i*d))%2≠C (2^k*a)%2)
  have bridge : Same C a d k ↔ (∀ n, FirstFlip.ZeroPrefix left n ↔ FirstFlip.ZeroPrefix right n) := by
    simp [Same, FirstFlip.ZeroPrefix,left,right]
  have matchMask : ∀ i, (left i = right i) ↔ ¬MaskChange M b k a d i := by
    intro i
    have hI := repeated C M b hb k (a+i*d)
    have hA := repeated C M b hb k a
    unfold left right MaskChange
    rw [hI,hA]
    by_cases h1 : C (a+i*d)%2=C a%2 <;>
      by_cases h2 : mask M b k (a+i*d)%2=mask M b k a%2 <;>
      have h3 : ((C (a+i*d)+mask M b k (a+i*d))%2=
                  (C a+mask M b k a)%2) ↔
                  ((C (a+i*d)%2=C a%2) ↔
                   (mask M b k (a+i*d)%2=mask M b k a%2)) := by omega
    all_goals simp [h1,h2,h3]
  rw [bridge]
  unfold Criterion
  by_cases ex : ∃ i, 0<i ∧ MaskChange M b k a d i
  · obtain ⟨r,hr,hR,hhit,earlier⟩ := P6Congruence.leastBounded (bounded M b k a d hM hd ex)
    have neq : left r ≠ right r := fun h => (matchMask r).mp h hhit
    have h := FirstFlip.zeroPrefixEquality left right r hr
      (fun i hi hir => (matchMask i).mpr (earlier i hi hir)) neq
    rw [h]
    constructor
    · rintro ⟨i,hi,hir,hf⟩
      exact Or.inr ⟨r,hr,hR,hhit,earlier,i,hi,hir,by simpa [left] using hf⟩
    · rintro (none | ⟨R,hRp,_,hRH,hBefore,i,hi,hiR,hf⟩)
      · exact False.elim (none ex)
      · have eq : R=r := by
          by_cases hnear : R<r
          · exact False.elim ((earlier R hRp hnear) hRH)
          · by_cases hfar : r<R
            · exact False.elim ((hBefore r hr hfar) hhit)
            · omega
        subst R
        exact ⟨i,hi,hiR,by simpa [left] using hf⟩
  · constructor
    · intro _; exact Or.inl ex
    · intro _ n
      constructor
      · intro hn i hi hin
        rw [←(matchMask i).mpr (fun z => ex ⟨i,hi,z⟩)]
        exact hn i hi hin
      · intro hn i hi hin
        rw [(matchMask i).mpr (fun z => ex ⟨i,hi,z⟩)]
        exact hn i hi hin

theorem mixed (core : List Bool) (h a d k : Nat) (hd : 0<d) :
    let p := core ++ [true] ++ List.replicate h false
    let C := fun n => P6WordCount.count (p.reverse ++ [false]) (P6Canon.paddedBE h n)
    Same C a d k ↔ Criterion C (2^p.length) (P6Digits.valueLE p) k a d := by
  let p := core ++ [true] ++ List.replicate h false
  let C := fun n => P6WordCount.count (p.reverse ++ [false]) (P6Canon.paddedBE h n)
  change Same C a d k ↔ Criterion C (2^p.length) (P6Digits.valueLE p) k a d
  apply exact C _ _ k a d (Nat.two_pow_pos _) hd
  intro n
  by_cases hn : n=0
  · subst n; simp [bump]
  · simpa [C,p,bump,hn] using P6Canon.countDouble_mixed core h n (by omega)

theorem zeroPattern (m a d k : Nat) (hd : 0<d) :
    let p := List.replicate m false
    let C := fun n => P6WordCount.count (p ++ [false]) (P6Canon.paddedBE 0 n)
    Same C a d k ↔ Criterion C (2^m) 0 k a d := by
  let C := fun n => P6WordCount.count (List.replicate m false ++ [false]) (P6Canon.paddedBE 0 n)
  change Same C a d k ↔ Criterion C (2^m) 0 k a d
  apply exact C _ _ k a d (Nat.two_pow_pos _) hd
  intro n
  by_cases hn : n=0
  · subst n; simp [bump]
  · simpa [C,bump,hn] using P6Canon.countDouble_zeroPattern m n (by omega)

#print axioms mixed
#print axioms zeroPattern

theorem scaled_index (a d k i : Nat) :
    2^k*(a+i*d)=2^k*a+i*(2^k*d) := by
  rw [Nat.mul_add, ←Nat.mul_assoc, Nat.mul_comm (2^k) i, Nat.mul_assoc]

def count00 (n : Nat) := P6WordCount.count [false,false] (P6Canon.paddedBE 0 n)
theorem example_shift_ne : ¬ Same count00 1 9 1 := by
  intro H
  have c1 : P6Canon.canonLE 1 = [true] := by
    rw [P6Canon.canonLE]
    simp
  have c2 : P6Canon.canonLE 2 = [false,true] := by
    rw [show 2=2*1 by decide, P6Canon.canonLE_double 1 (by decide), c1]
  have c5 : P6Canon.canonLE 5 = [true,false,true] := by
    rw [P6Canon.canonLE]
    simp [c2]
  have c10 : P6Canon.canonLE 10 = [false,true,false,true] := by
    rw [show 10=2*5 by decide, P6Canon.canonLE_double 5 (by decide), c5]
  have c20 : P6Canon.canonLE 20 = [false,false,true,false,true] := by
    rw [show 20=2*10 by decide, P6Canon.canonLE_double 10 (by decide), c10]
  have orig : ∀ i, 0<i → i≤1 → count00 (1+i*9)%2=count00 1%2 := by
    intro i hi hI
    have eq : i=1 := by omega
    subst i
    change count00 10%2=count00 1%2
    simp [count00,P6Canon.paddedBE,c1,c10,P6WordCount.count,P6WordCount.scan]
  have q := (H 1).mp orig 1 (by decide) (by decide)
  change count00 20%2=count00 2%2 at q
  simp [count00,P6Canon.paddedBE,c20,c2,P6WordCount.count,P6WordCount.scan] at q

#print axioms example_shift_ne
end P6Shifted
