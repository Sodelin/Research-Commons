import LedgerSweepFused
set_option autoImplicit false
namespace LedgerSweepMeter
open CoordinateStocks (Native)
open LedgerCrossLayoutCheck (rawMass sameExtent)
open LedgerOverlapSweepClean (next potential sweep overlaps)
open LedgerSweepFused (find fastOption)
open LedgerSweepCompatibility (equalRow)
open LedgerOverlapWitness (witness diagnose)
open ModulusZone (Value)
open ArbitraryTag (Table)

structure Run where
  found : Option (Nat×Nat)
  visits : Nat
  tests : Nat

def empty : Run := ⟨none,0,0⟩
def hit (i j : Nat) : Run := ⟨some (i,j),1,1⟩
def bump (c : Nat) (r : Run) : Run := ⟨r.found,r.visits+1,r.tests+c⟩

/-- Visits are active pair states. Tests are evaluations of the supplied
    ordinate predicate, only for positive overlaps. These are not
    machine-time or integer bit-operation counts. -/
def meter (f : Nat×Nat → Bool) (p q : Native) (fuel i j : Nat) : Run :=
  match fuel with
  | 0 => empty
  | n+1 =>
    if i<p.last ∧ j<q.last then
      if 0<rawMass p q i j then
        if f (i,j)=false then hit i j
        else bump 1 (meter f p q n (next p q i j).1 (next p q i j).2)
      else bump 0 (meter f p q n (next p q i j).1 (next p q i j).2)
    else empty
termination_by structural fuel

def Laws (f : Nat×Nat → Bool) (p q : Native) (fuel i j : Nat) (r : Run) :=
  r.found=find f p q fuel i j ∧ r.visits≤fuel ∧ r.tests≤r.visits ∧
    (r.found=none → r.tests=(sweep p q fuel i j).length) ∧
    (∀ a b, r.found=some (a,b) → i+j+r.visits=a+b+1)

private theorem advance_rank (p q : Native) (i j n : Nat) :
    (next p q i j).1+(next p q i j).2+n=i+j+(n+1) := by
  rw [potential,Nat.add_assoc,Nat.add_comm 1 n]

theorem meter_laws (f : Nat×Nat → Bool) (p q : Native) (fuel i j : Nat) :
    Laws f p q fuel i j (meter f p q fuel i j) := by
  induction fuel generalizing i j with
  | zero =>
    exact ⟨rfl,Nat.le_refl _,Nat.le_refl _,fun _=>rfl,fun _ _ h=>Option.noConfusion h⟩
  | succ n ih =>
    let a := (next p q i j).1
    let b := (next p q i j).2
    let r := meter f p q n a b
    have la := ih a b
    obtain ⟨found,bv,bt,pass,rank⟩ := la
    change Laws f p q (n+1) i j
      (if i<p.last ∧ j<q.last then if 0<rawMass p q i j then
        if f (i,j)=false then hit i j else bump 1 r
      else bump 0 r else empty)
    unfold Laws
    by_cases active : i<p.last ∧ j<q.last
    · rw [if_pos active]
      by_cases pos : 0<rawMass p q i j
      · rw [if_pos pos]
        by_cases bad : f (i,j)=false
        · rw [if_pos bad]
          refine ⟨(LedgerSweepFused.stops_here f p q active.1 active.2 pos bad).symm,
            Nat.succ_le_succ (Nat.zero_le _),Nat.le_refl _,?_,?_⟩
          · intro h
            exact Option.noConfusion h
          intro x y h
          have e : (i,j)=(x,y) := Option.some.inj h
          have xi : i=x := congrArg Prod.fst e
          have yj : j=y := congrArg Prod.snd e
          rw [←xi,←yj]
          rfl
        rw [if_neg bad]
        refine ⟨?_,Nat.succ_le_succ bv,Nat.succ_le_succ bt,?_,?_⟩
        · change r.found=(if i<p.last ∧ j<q.last then
            if 0<rawMass p q i j ∧ f (i,j)=false then some (i,j)
            else find f p q n a b else none)
          rw [if_pos active,if_neg (fun h=>bad h.2)]
          exact found
        · intro e
          change r.tests+1=(if i<p.last ∧ j<q.last then if 0<rawMass p q i j then
            (i,j)::sweep p q n a b else sweep p q n a b else []).length
          rw [if_pos active,if_pos pos,pass e]
          rfl
        intro x y h
        exact (advance_rank p q i j r.visits).symm.trans (rank x y h)
      rw [if_neg pos]
      refine ⟨?_,Nat.succ_le_succ bv,Nat.le_trans bt (Nat.le_succ _),?_,?_⟩
      · change r.found=(if i<p.last ∧ j<q.last then
          if 0<rawMass p q i j ∧ f (i,j)=false then some (i,j)
          else find f p q n a b else none)
        rw [if_pos active,if_neg (fun h=>pos h.1)]
        exact found
      · intro e
        change r.tests=(if i<p.last ∧ j<q.last then if 0<rawMass p q i j then
          (i,j)::sweep p q n a b else sweep p q n a b else []).length
        rw [if_pos active,if_neg pos]
        exact pass e
      intro x y h
      exact (advance_rank p q i j r.visits).symm.trans (rank x y h)
    rw [if_neg active]
    refine ⟨?_,Nat.zero_le _,Nat.le_refl _,?_,fun _ _ h=>Option.noConfusion h⟩
    · change none=(if i<p.last ∧ j<q.last then _ else none)
      rw [if_neg active]
    · intro _
      change 0=(if i<p.last ∧ j<q.last then _ else ([] : List (Nat×Nat))).length
      rw [if_neg active]
      rfl

variable {G H : Value → Value → Prop} {p q : Native}

def run (A : Table G p) (B : Table H q) : Run :=
  if sameExtent p q then meter (equalRow A B) p q (p.last+q.last) 0 0 else empty

theorem output_eq (A : Table G p) (B : Table H q) :
    (run A B).found=witness (diagnose A B) := by
  rw [←LedgerSweepFused.exact_option]
  unfold run fastOption
  split
  · exact (meter_laws _ _ _ _ _ _).1
  rfl

theorem hit_count (A : Table G p) (B : Table H q) {i j : Nat}
    (h : (run A B).found=some (i,j)) : (run A B).visits=i+j+1 := by
  unfold run at h ⊢
  by_cases s : sameExtent p q=true
  · rw [if_pos s] at h ⊢
    have e := (meter_laws _ _ _ _ _ _).2.2.2.2 _ _ h
    rw [Nat.zero_add] at e
    exact e
  rw [if_neg s] at h
  exact Option.noConfusion h

theorem pass_count (A : Table G p) (B : Table H q)
    (s : sameExtent p q=true) (h : (run A B).found=none) :
    (run A B).tests=(overlaps p q).length := by
  unfold run at h ⊢
  rw [if_pos s] at h ⊢
  exact (meter_laws _ _ _ _ _ _).2.2.2.1 h

namespace Fixture
open LedgerCheckerTagGap (L R)
theorem pulse_counts :
    (run L R).found=some (0,0) ∧ (run L R).tests=1 ∧ (run L R).visits=1 :=
  ⟨rfl,rfl,rfl⟩
#print axioms pulse_counts
end Fixture

#print axioms meter_laws
#print axioms output_eq
#print axioms hit_count
#print axioms pass_count
end LedgerSweepMeter
