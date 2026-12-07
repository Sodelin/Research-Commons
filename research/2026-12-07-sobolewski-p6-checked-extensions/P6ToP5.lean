import P6Shifted
open P6Canon P6WordCount
namespace P6ToP5

theorem canonOdd (n : Nat) : canonLE (2*n+1)=true::canonLE n := by
  rw [canonLE]
  rw [dif_pos (show 0<2*n+1 by omega), show (2*n+1)/2=n by omega,
    show (2*n+1)%2=1 by omega]
  simp

theorem authorOdd (p : List Bool) (h n : Nat) :
    count (p++[false]) (paddedBE h (2*n+1))=count (p++[false]) (paddedBE h n) := by
  have hs : paddedBE h (2*n+1)=paddedBE h n++[true] := by
    simp [paddedBE,canonOdd,List.reverse_cons,List.append_assoc]
  rw [hs,appendOne_endZero]

def HasRun (C : Nat → Nat) (d l : Nat) : Prop :=
  ∃ a : Nat, ∃ c : Nat, ∀ i<l, C (a+i*d)%2=c

def SuffixRun (C : Nat→Nat) (M b d l : Nat) : Prop :=
  ∃ a : Nat, ∃ c : Nat, ∀ i<l,
    (C (a+i*d)+P6Shifted.bump M b (a+i*d))%2=c

theorem doubled_iff (C : Nat→Nat) (M b d l : Nat)
    (he : ∀ n, C (2*n)=P6Shifted.bump M b n+C n)
    (ho : ∀ n, C (2*n+1)=C n) :
    HasRun C (2*d) l ↔ HasRun C d l ∨ SuffixRun C M b d l := by
  have hm (i : Nat) : i*(2*d)=2*(i*d) := by
    rw [←Nat.mul_assoc i 2 d,Nat.mul_comm i 2,Nat.mul_assoc]
  constructor
  · rintro ⟨s,c,h⟩
    let a := s/2
    by_cases hz : s%2=0
    · right
      refine ⟨a,c,?_⟩
      intro i hi
      have hEq : s+i*(2*d)=2*(a+i*d) := by
        rw [hm,Nat.mul_add]
        dsimp [a]; omega
      have z := h i hi
      rw [hEq,he,Nat.add_comm] at z
      exact z
    · left
      refine ⟨a,c,?_⟩
      intro i hi
      have hEq : s+i*(2*d)=2*(a+i*d)+1 := by
        rw [hm,Nat.mul_add]
        dsimp [a]; omega
      simpa [hEq,ho] using h i hi
  · rintro (⟨a,c,h⟩|⟨a,c,h⟩)
    · refine ⟨2*a+1,c,?_⟩
      intro i hi
      have hEq : 2*a+1+i*(2*d)=2*(a+i*d)+1 := by
        rw [hm,Nat.mul_add]
        omega
      simpa [hEq,ho] using h i hi
    · refine ⟨2*a,c,?_⟩
      intro i hi
      have hEq : 2*a+i*(2*d)=2*(a+i*d) := by
        rw [hm,Nat.mul_add]
      rw [hEq,he,Nat.add_comm]
      exact h i hi

def Exact (C : Nat→Nat) (d l : Nat) : Prop := HasRun C d l ∧ ¬ HasRun C d (l+1)

theorem exact_doubled (C : Nat→Nat) (M b d l : Nat)
    (he : ∀ n, C (2*n)=P6Shifted.bump M b n+C n)
    (ho : ∀ n, C (2*n+1)=C n)
    (h : Exact C d l) :
    Exact C (2*d) l ↔ ¬SuffixRun C M b d (l+1) := by
  have lower : HasRun C (2*d) l := (doubled_iff C M b d l he ho).mpr (Or.inl h.1)
  unfold Exact
  rw [doubled_iff C M b d (l+1) he ho]
  constructor
  · intro hold x
    exact hold.2 (Or.inr x)
  · intro reject
    exact ⟨lower,fun fail => fail.elim h.2 reject⟩

theorem mixed (core : List Bool) (h d l : Nat) :
    let p := core++[true]++List.replicate h false
    let C := fun n => count (p.reverse++[false]) (paddedBE h n)
    Exact C d l → (Exact C (2*d) l ↔ ¬SuffixRun C (2^p.length) (P6Digits.valueLE p) d (l+1)) := by
  let p := core++[true]++List.replicate h false
  let C := fun n => count (p.reverse++[false]) (paddedBE h n)
  change Exact C d l → (Exact C (2*d) l ↔ ¬SuffixRun C (2^p.length) (P6Digits.valueLE p) d (l+1))
  apply exact_doubled
  · intro n
    by_cases hn : n=0
    · subst n; simp [P6Shifted.bump]
    · simpa [C,p,P6Shifted.bump,hn] using countDouble_mixed core h n (by omega)
  · exact authorOdd p.reverse h

theorem zeroPattern (m d l : Nat) :
    let p := List.replicate m false
    let C := fun n => count (p++[false]) (paddedBE 0 n)
    Exact C d l → (Exact C (2*d) l ↔ ¬SuffixRun C (2^m) 0 d (l+1)) := by
  let p := List.replicate m false
  let C := fun n => count (p++[false]) (paddedBE 0 n)
  change Exact C d l → (Exact C (2*d) l ↔ ¬SuffixRun C (2^m) 0 d (l+1))
  apply exact_doubled
  · intro n
    by_cases hn : n=0
    · subst n; simp [P6Shifted.bump]
    · simpa [C,p,P6Shifted.bump,hn] using countDouble_zeroPattern m n (by omega)
  · exact authorOdd p 0

#print axioms mixed
#print axioms zeroPattern
end P6ToP5
