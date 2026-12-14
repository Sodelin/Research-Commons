import PanelOptimal
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Replace long physical suffixes by distinct lengths, keeping each
   entire response column. Here K is the positive divisor itself. -/
namespace FreeProofAction.PanelDesign
open SuffixPanel (flag bits seek passes candidate sameBool last_core)
open SuffixRelabel (Label reads)
open SuffixSharp (Ready)
open RadixPhase (Letter base digit run)
open ActionPrimes (rank)
open SuffixWitness (digits_ok need)
open SuffixCount (computed core count)
open PowerPanel (distance Apart zeros lengths)
variable {n k j : Nat} {r d : Body}
variable (s : Ready r d j)
def K (d : Body) := rank d + 1

theorem long_hit (a : Label r d j) (w : List (Letter r)) (g : flag s w a=true)
    (l : K d≤w.length) (t : Nat) (u : K d≤t) :
    (candidate s a t).length=t ∧ ∀ b,flag s (candidate s a t) b=flag s w b := by
  let x := SuffixDecode.decode r d j a
  have e : core r d t=core r d w.length :=
    (SuffixStop.stationary (last_core r d) (Nat.le_of_succ_le u)).1.trans
      (SuffixStop.stationary (last_core r d) (Nat.le_of_succ_le l)).1.symm
  obtain ⟨y,z⟩ := SuffixWitness.narrow r d x t
  obtain ⟨h,b⟩ := digits_ok (prefix_trans_body ⟨y,congrArg Body.app z⟩
    (SuffixStop.late (SuffixMachine.valid r d) (Nat.le_of_succ_le u)))
  have ga := (reads s a _).mp ((passes ..).mp g)
  have ha := SuffixWitness.hit (x:=x) (d:=d) _ h b
  refine ⟨h,?_⟩
  intro c
  apply sameBool
  apply Iff.trans (passes ..)
  apply Iff.trans _ (passes ..).symm
  apply Iff.trans (reads ..)
  apply Iff.trans _ (reads ..).symm
  constructor
  · intro v
    have q := VisibleSuffix.reflect_hit (computed r d t) _ h ha v
    rw [e] at q
    exact (VisibleSuffix.forward (computed ..) q w (Nat.le_refl _)).mp ga
  intro v
  have q := VisibleSuffix.reflect_hit (computed ..) w rfl ga v
  rw [←e] at q
  exact (VisibleSuffix.forward (computed ..) q _ (Nat.le_of_eq h.symm)).mp ha


theorem coprime_of_final (a : Label r d j)
    (w : List (Letter r)) (g : flag s (RadixReader.one r :: w) a=true) : RadixReader.Coprime r d := by
  let x := run digit (SuffixDecode.decode r d j a) w
  have z : FactorsInto (.app d) (splice unit (substituteArrow (base r) x)) :=
    (reads ..).mp ((passes ..).mp g)
  have t := factors_trans (bodyGCD_dvd_left _ (base r)) z
  have f := factor_scale_right_body (bodyGCD_dvd_right (.app d) (base r)) x
  have h := factor_suffix_body (splice_comm _ unit) f t
  have b := bodyGCD_ne_zero_left (a:=Body.app d) (b:=base r) (fun e=>nomatch e)
  apply prefix_antisymm (factor_prefix_of_nonzero h (fun e=>nomatch e))
  cases e : bodyGCD (.app d) (base r) with
  | x => exact False.elim (b e)
  | app v => exact ⟨v,rfl⟩


def fresh (w : List (Letter r)) (i : Nat) : List (Letter r) :=
  if w.length<K d then w else
  match seek (fun a=>flag s w a=true) (fun _=>inferInstance) with
  | ⟨none,_⟩ => RadixReader.one r :: zeros r (rank d+i)
  | ⟨some a,_⟩ => candidate s a (K d+i)

theorem long (w : List (Letter r)) (i : Nat) (l : K d≤w.length) :
    (fresh s w i).length=K d+i ∧ ∀ a, flag s (fresh s w i) a=flag s w a := by
  unfold fresh
  rw [if_neg (Nat.not_lt_of_ge l)]
  split
  · next g _ =>
    refine ⟨?_,?_⟩
    · change (zeros r (rank d+i)).length+1=rank d+1+i
      rw [lengths,Nat.succ_add]
    intro a
    apply sameBool
    refine ⟨?_,fun h=>False.elim (g a a.isLt h)⟩
    intro h
    obtain ⟨b,t⟩ := all_hit s (coprime_of_final s a _ h) w
    exact False.elim (g b b.isLt t)
  · next a g _ => exact long_hit s a w g.1 l _ (Nat.le_add_right _ _)

def Distinct (p : Fin k → List (Letter r)) := ∀ i u,p i=p u → i=u
def renew (p : Fin k → List (Letter r)) (i : Fin k) := fresh s (p i) i.val
variable (p : Fin k → List (Letter r))
theorem bound (i : Fin k) : (renew s p i).length<K d+k := by
  unfold renew
  rcases Nat.lt_or_ge (p i).length (K d) with l|l
  · rw [fresh,if_pos l]
    exact Nat.lt_of_lt_of_le l (Nat.le_add_right _ _)
  rw [(long s _ _ l).1]
  exact Nat.add_lt_add_left i.isLt _

theorem renew_ok (i : Fin k) (a : Label r d j) : flag s (renew s p i) a=flag s (p i) a := by
  rcases Nat.lt_or_ge (p i).length (K d) with l|l
  · rw [renew,fresh,if_pos l]
  exact (long s _ _ l).2 a

theorem renew_distinct (g : Distinct p) : Distinct (renew s p) := by
  intro i u e
  unfold renew at e
  have l := congrArg List.length e
  rcases Nat.lt_or_ge (p i).length (K d) with a|a <;>
    rcases Nat.lt_or_ge (p u).length (K d) with b|b
  · rw [fresh,if_pos a,fresh,if_pos b] at e
    exact g _ _ e
  · rw [(long s _ _ b).1,fresh,if_pos a] at l
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq l.symm)) a)
  · rw [(long s _ _ a).1,fresh,if_pos b] at l
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq l)) b)
  rw [(long s _ _ a).1,(long s _ _ b).1] at l
  apply Fin.ext
  rcases Nat.lt_or_ge i.val u.val with t|t
  · exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left t _) l)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h=>Nat.ne_of_lt (Nat.add_lt_add_left h _) l.symm)) t

#print axioms long_hit
#print axioms coprime_of_final
#print axioms long
#print axioms bound
#print axioms renew_ok
#print axioms renew_distinct

def letters (r : Body) : Search (Letter r) := by
  intro P test
  match finite _ (fun a=>P (ActionPrimes.place (.app r) a)) (fun _=>test _) with
  | .found a g => exact .found _ g
  | .empty g =>
    exact .empty (fun z t=>g (ActionPrimes.index z) (by rw [(ActionPrimes.size _).2];exact t))

abbrev Short (r : Body) (n : Nat) := {w : List (Letter r) // w.length<n}

def words (r : Body) : (n : Nat) → Search (Short r n)
  | 0 => fun _ _=>.empty (fun w=>False.elim (Nat.not_lt_zero _ w.property))
  | n+1 => by
    intro P test
    let out : Option (Letter r × Short r n) → Short r (n+1)
      | none => ⟨[],Nat.succ_pos _⟩
      | some (a,w) => ⟨a::w.val,Nat.succ_lt_succ w.property⟩
    match optional (product (letters r) (words r n)) (fun z=>P (out z)) (fun _=>test _) with
    | .found z g => exact .found _ g
    | .empty g =>
      apply Result.empty
      rintro ⟨w,l⟩
      cases w with
      | nil => exact g none
      | cons a w => exact g (some (a,⟨w,Nat.lt_of_succ_lt_succ l⟩))

def distinctTest : Decidable (Distinct p) := by
  letI : DecidableEq Body := bodyEq
  letI : DecidableEq (Letter r) := by unfold Letter ActionPrimes.Slot;infer_instance
  exact SuffixPanel.allCheck _ (fun _=>SuffixPanel.allCheck _ (fun _=>by infer_instance))

def UniquePlan (h : Nat) := Distinct p ∧ Apart s p h

def choose (h k : Nat) : Result (fun q : Fin k → List (Letter r)=>UniquePlan s q h) := by
  let out (u : Fin k → Short r (K d+k)) (i : Fin k) := (u i).val
  let test (u : Fin k → Short r (K d+k)) : Decidable (UniquePlan s (out u) h) := by
    letI := distinctTest (out u)
    letI := check s h (out u)
    unfold UniquePlan
    infer_instance
  have ext (u v : Fin k → Short r (K d+k)) (e : ∀ i,u i=v i)
      (g : UniquePlan s (out u) h) : UniquePlan s (out v) h := by
    have f (i) : out u i=out v i := congrArg Subtype.val (e i)
    refine ⟨fun i j t=>g.1 i j ((f i).trans (t.trans (f j).symm)),?_⟩
    intro a b ne
    rw [congruent s (out u) (out v) (fun i z=>by rw [f i])]
    exact g.2 a b ne
  match vectors (words r (K d+k)) k (fun u=>UniquePlan s (out u) h) test ext with
  | .found u g => exact .found _ g
  | .empty g =>
    apply Result.empty
    intro q t
    apply g (fun i=>⟨renew s q i,bound s q i⟩)
    refine ⟨renew_distinct s q t.1,?_⟩
    intro a b e
    exact Nat.le_trans (t.2 a b e) (Nat.le_of_eq (congruent s q _ (renew_ok s q) a b).symm)

#print axioms letters
#print axioms words
#print axioms distinctTest
#print axioms choose
end FreeProofAction.PanelDesign
