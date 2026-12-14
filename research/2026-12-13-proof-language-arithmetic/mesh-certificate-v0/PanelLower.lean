import PanelBarrier
set_option autoImplicit false
namespace FreeProofAction.PanelDesign
open SuffixPanel (flag bits passes panel positive total seek skip)
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open RadixPhase (Letter)
open SuffixCount (count)
open PowerPanel (distance diff different Apart tally)
variable {r d : Body} {n j k : Nat}
variable (s : Ready r d j) (p : Fin k → List (Letter r))

theorem sum_distance (a b : Mask k) (dis : ∀ i,a i=true → b i=true → False) :
    distance a b=tally a+tally b := by
  have f (m) (l : m≤k) : total (diff a b) m l=total a m l+total b m l := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [total,total,total,diff,ih _]
      let i : Fin k := ⟨m,l⟩
      cases x : a ⟨m,l⟩ <;> cases y : b ⟨m,l⟩
      · rfl
      · rfl
      · exact (Nat.succ_add ..).symm
      exact False.elim (dis i x y)
  exact f _ _

theorem lower_sum (f : Fin (n+1) → Mask k) (a : Mask k)
    (z : ∀ i j,a j=true → f i j=true → False)
    (g : ∀ i t j,f i j=true → f t j=true → i=t)
    (u v : Nat) (e : ∀ i,u+v≤tally a+tally (f i))
    (l : ∀ i,v≤tally (f i)) :
    ∃ c : Mask k,u+v*(n+1)≤tally c ∧
      ∀ j,c j=true → a j=true ∨ ∃ i,f i j=true := by
  induction n with
  | zero =>
    let i : Fin 1 := ⟨0,Nat.zero_lt_one⟩
    refine ⟨diff a (f i),?_,?_⟩
    · rw [Nat.mul_one]
      exact Nat.le_trans (e i) (Nat.le_of_eq (sum_distance a (f i) (z i)).symm)
    intro j h
    cases q : a j with
    | true => exact .inl rfl
    | false =>
      apply Or.inr
      refine ⟨i,?_⟩
      cases b : f i j with
      | true => rfl
      | false => exact False.elim ((different ..).mp h (q.trans b.symm))
  | succ n ih =>
    let old (i : Fin (n+1)) : Fin (n+2) := ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
    let x : Fin (n+2) := ⟨n+1,Nat.lt_succ_self _⟩
    obtain ⟨c,h,t⟩ := ih (fun i=>f (old i)) (fun i=>z _) (fun i j m b a=>
      Fin.ext (congrArg (fun i : Fin (n+2)=>i.val) (g _ _ m b a))) (fun _=>e _) (fun _=>l _)
    have dis (j) (y : c j=true) (b : f x j=true) : False := by
      rcases t j y with q|⟨i,q⟩
      · exact z x j q b
      exact Nat.ne_of_lt i.isLt (congrArg (fun i : Fin (n+2)=>i.val) (g _ _ j q b))
    refine ⟨diff c (f x),?_,?_⟩
    · rw [Nat.mul_succ v (n+1),←Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add h (l x)) (Nat.le_of_eq (sum_distance c _ dis).symm)
    intro j m
    cases q : c j with
    | true =>
      rcases t j q with r|⟨i,r⟩
      · exact .inl r
      exact .inr ⟨old i,r⟩
    | false =>
      refine .inr ⟨x,?_⟩
      cases b : f x j with
      | true => rfl
      | false => exact False.elim ((different ..).mp m (q.trans b.symm))

theorem star_lower (f : Fin n → Mask k) (nontrivial : 1<n)
    (dis : ∀ a b i,f a i=true → f b i=true → a=b)
    (u v : Nat) (g : v≤u+1)
    (q : ∀ a b,a≠b → u+v≤distance (f a) (f b)) :
    u+v*(n-1)≤k := by
  have e (a b) (ne : a≠b) : u+v≤tally (f a)+tally (f b) := by
    have eq := sum_distance (f a) (f b) (fun i x y=>ne (dis _ _ i x y))
    exact Nat.le_trans (q a b ne) (Nat.le_of_eq eq)
  have pivot : ∃ a,∀ b,b≠a → v≤tally (f b) := by
    cases seek (fun i=>tally (f i)<v) (fun _=>inferInstance) with
    | mk o h =>
      cases o with
      | none => exact ⟨⟨0,Nat.lt_trans Nat.zero_lt_one nontrivial⟩,
          fun b _=>Nat.le_of_not_lt (h b b.isLt)⟩
      | some a =>
        refine ⟨a,?_⟩
        intro b ne
        have m : tally (f a)≤u := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h.1 g)
        exact Nat.le_of_not_lt (fun t=>Nat.not_lt_of_ge (e a b (Ne.symm ne))
          (Nat.add_lt_add_of_le_of_lt m t))
  obtain ⟨a,z⟩ := pivot
  cases n with
  | zero => exact nomatch a
  | succ n =>
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ nontrivial)
    | succ n =>
      obtain ⟨c,y,_⟩ := lower_sum (n:=n) (fun i=>f (skip a i)) (f a)
        (fun i j t p=>SuffixPanel.omitted _ _ (dis _ _ j p t))
        (fun i u j x y=>SuffixPanel.inject (dis _ _ j x y)) u v
        (fun i=>e _ _ (Ne.symm (SuffixPanel.omitted a i))) (fun i=>z _ (SuffixPanel.omitted a i))
      exact Nat.le_trans y (SuffixPanel.tally_le ..)

variable (cp : RadixReader.Coprime r d)
include cp in
theorem coprime_lower (nontrivial : 1<count r d 0 j)
    (u v : Nat) (g : v≤u+1) (q : Apart s p (u+v)) :
    u+v*(count r d 0 j-1)≤k :=
  star_lower (bits s p) nontrivial
    (fun a b _ x y=>SuffixPanel.singleton s cp _ a b ((positive ..).mp x)
      ((positive ..).mp y)) u v g q
#print axioms sum_distance
#print axioms lower_sum
#print axioms star_lower
#print axioms coprime_lower
end FreeProofAction.PanelDesign
