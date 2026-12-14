import PowerDistance
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Hamming-ball correction on any physical panel. The decoder scans
   the finite labels; its cost is not claimed optimal. It is sufficient
   at distance 2t+1 and no decoder can do better in worst case. -/
namespace FreeProofAction.PowerPanel
open SuffixPanel (bits total seek tally_eq)
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open RadixPhase (Letter)
open VisibleSuffix (width)
variable {r d : Body} {j k n : Nat}

theorem triangle (a b c : Fin k → Bool) :
    distance a b ≤ distance a c + distance b c := by
  have f (m) (l : m≤k) : total (diff a b) m l ≤ total (diff a c) m l + total (diff b c) m l := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      let i : Fin k := ⟨m,l⟩
      have step := ih (Nat.le_of_succ_le l)
      rw [total,total,total]
      have up (x y : Fin k → Bool) :
          total (diff x y) m (Nat.le_of_succ_le l) ≤
            if diff x y i then total (diff x y) m (Nat.le_of_succ_le l)+1
            else total (diff x y) m (Nat.le_of_succ_le l) := by
        split
        · exact Nat.le_succ _
        exact Nat.le_refl _
      by_cases e : diff a b i=true
      · rw [if_pos e]
        have q := (different ..).mp e
        by_cases z : a i=c i
        · have g : diff b c i=true := (different ..).mpr (fun t=>q (z.trans t.symm))
          rw [if_pos g,Nat.add_succ]
          exact Nat.succ_le_succ (Nat.le_trans step (Nat.add_le_add (up a c) (Nat.le_refl _)))
        rw [if_pos ((different ..).mpr z),Nat.succ_add]
        exact Nat.succ_le_succ (Nat.le_trans step (Nat.add_le_add (Nat.le_refl _) (up b c)))
      rw [if_neg e]
      exact Nat.le_trans step (Nat.add_le_add (up a c) (up b c))
  exact f _ _

def place (z : Fin k → Bool) (u : Fin k) (x : Bool) (i : Fin k) :=
  if i=u then x else z i

theorem place_step (a z : Fin k → Bool) (x : Bool) (m : Nat) (l : m+1≤k) :
    total (diff a (place z ⟨m,l⟩ x)) (m+1) l =
      if a ⟨m,l⟩=x then total (diff a z) m (Nat.le_of_succ_le l)
      else total (diff a z) m (Nat.le_of_succ_le l)+1 := by
  have e := tally_eq (diff a z) (diff a (place z ⟨m,l⟩ x)) m (Nat.le_of_succ_le l)
    (fun i h=>by
      have t : i≠⟨m,l⟩ := fun g=>Nat.ne_of_lt h (congrArg Fin.val g)
      rw [diff,diff,place,if_neg t])
  rw [total,e,diff,place,if_pos rfl]
  split <;> rfl

-- An actual common corrupted row, not just a counting obstruction.
theorem midpoint (a b : Fin k → Bool) (t u : Nat) (h : distance a b≤t+u) :
    ∃ z, distance a z≤t ∧ distance b z≤u := by
  have f (m) (l : m≤k) (x y : Nat) (e : total (diff a b) m l≤x+y) :
      ∃ z, total (diff a z) m l≤x ∧ total (diff b z) m l≤y := by
    induction m generalizing x y with
    | zero => exact ⟨a,Nat.zero_le _,Nat.zero_le _⟩
    | succ m ih =>
      let i : Fin k := ⟨m,l⟩
      rw [total,diff] at e
      by_cases g : a i=b i
      · rw [if_pos g] at e
        obtain ⟨z,hz,tz⟩ := ih _ x y e
        refine ⟨place z i (b i),?_,?_⟩
        · rw [place_step,if_pos g];exact hz
        rw [place_step,if_pos rfl];exact tz
      rw [if_neg g] at e
      cases x with
      | zero =>
        cases y with
        | zero => exact False.elim (Nat.not_lt_zero _ e)
        | succ y =>
          rw [Nat.add_succ] at e
          obtain ⟨z,hz,tz⟩ := ih _ 0 y (Nat.le_of_succ_le_succ e)
          refine ⟨place z i (a i),?_,?_⟩
          · rw [place_step,if_pos rfl];exact hz
          rw [place_step,if_neg (Ne.symm g)]
          exact Nat.succ_le_succ tz
      | succ x =>
        rw [Nat.succ_add] at e
        obtain ⟨z,hz,tz⟩ := ih _ x y (Nat.le_of_succ_le_succ e)
        refine ⟨place z i (b i),?_,?_⟩
        · rw [place_step,if_neg g];exact Nat.succ_le_succ hz
        rw [place_step,if_pos rfl];exact tz
  exact f _ _ t u h

#print axioms triangle
#print axioms place_step
#print axioms midpoint

variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (power : Body.app d = width r n)
variable (t : Nat)

def Correct (decode : (Fin k → Bool) → Option (Label r d j)) :=
  ∀ a z, distance (bits s p a) z≤t → decode z=some a

def recover (z : Fin k → Bool) : Option (Label r d j) :=
  (seek (fun a=>distance (bits s p a) z≤t) (fun _=>inferInstance)).val

theorem possible (z : Fin k → Bool) :
    recover s p t z=none ↔ ∀ a, t<distance (bits s p a) z := by
  unfold recover
  cases seek (fun a=>distance (bits s p a) z≤t) (fun _=>inferInstance) with
  | mk o g =>
    cases o with
    | none => exact ⟨fun _ a=>Nat.lt_of_not_ge (g a a.isLt),fun _=>rfl⟩
    | some b => exact ⟨fun h=>(nomatch h),fun h=>False.elim (Nat.not_lt_of_ge g.1 (h b))⟩

theorem correct (e : Apart s p (t+t+1)) : Correct s p t (recover s p t) := by
  intro a z h
  unfold recover
  cases seek (fun b=>distance (bits s p b) z≤t) (fun _=>inferInstance) with
  | mk o g =>
    cases o with
    | none => exact False.elim (g a a.isLt h)
    | some b =>
      by_cases q : b=a
      · exact congrArg some q
      exact False.elim (Nat.not_lt_of_ge
        (Nat.le_trans (triangle _ _ z) (Nat.add_le_add g.1 h)) (e b a q))

theorem necessary {f} (h : Correct s p t f) : Apart s p (t+t+1) := by
  intro a b ne
  apply Nat.lt_of_not_ge
  intro g
  obtain ⟨z,v,w⟩ := midpoint _ _ t t g
  exact ne (Option.some.inj ((h a z v).symm.trans (h b z w)))

include power in
theorem exact_correction :
    (∃ f, Correct s p t f) ↔ ∀ m, m<n → t+t+1≤copies p m := by
  apply Iff.trans _ (distance_iff s power p _)
  exact ⟨fun h=>h.elim (fun _ g=>necessary s p t g),fun e=>⟨_,correct s p t e⟩⟩

include s power in
theorem optimal :
    Correct s (blocks r (t+t+1) n) t (recover s (blocks r (t+t+1) n) t) ∧
    ∀ k, ∀ q : Fin k → List (Letter r), ∀ f, Correct s q t f → (t+t+1)*n≤k :=
  ⟨correct s _ t (sharp s power _).1,
    fun _ q _ h=>lower_distance s power q (necessary s q t h)⟩

#print axioms recover
#print axioms possible
#print axioms correct
#print axioms necessary
#print axioms exact_correction
#print axioms optimal

-- Example: radix two, modulus eight. Three copies of each of three
-- informative words. Any single flip is guaranteed; two are not.
#eval let s := SuffixPanel.compiled .x (PrimeOrbit.body 7)
      let p := blocks .x 3 3
      let a := (SuffixSharp.machine s).accept
      let row := bits s p a
      let go := recover s p 1
      (a, go row, go (SuffixPanel.toggle row ⟨0, Nat.succ_pos _⟩),
        go (fun i=>if i.val<2 then !(row i) else row i))
end FreeProofAction.PowerPanel
