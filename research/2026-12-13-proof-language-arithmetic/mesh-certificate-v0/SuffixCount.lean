import SuffixLayer
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
namespace FreeProofAction.SuffixCount
open ActionPrimes VisibleSuffix SuffixLayer
open RadixPhase (base)
variable {r d q t g x y : Body} {j : Nat}

def pred : Body → Body
  | .x => .x
  | .app u => u

def byFactor (g y : Body) := (split (pred g) y).q

theorem clear_factor (h : g ≠ .x) (e : substituteArrow g x=y) : byFactor g y=x := by
  cases g with
  | x => exact False.elim (h rfl)
  | app g =>
    have t : SplitOK g y ⟨x,.x,g⟩ := by
      constructor
      · exact splice_zero_right _
      · change splice (substituteArrow x (.app g)) .x=y
        rw [splice_zero_right,scale_comm,e]
    exact (split_unique t).1.symm

def common (r d : Body) (j : Nat) := bodyGCD (.app d) (width r j)
def core (r d : Body) (j : Nat) := pred (byFactor (common r d j) (.app d))
def span (r d : Body) (j : Nat) := byFactor (common r d j) (width r j)

theorem computed (r d : Body) (j : Nat) :
    Profile r d j (core r d j) (span r d j) := by
  obtain ⟨q,t,p⟩ := profile r d j
  have g : common r d j ≠ .x := bodyGCD_ne_zero_left (fun z=>nomatch z)
  unfold core span
  rw [clear_factor g p.modulus,clear_factor g p.stretch]
  exact p

def count (r d : Body) (j : Nat) : Nat → Nat
  | 0 => rank (.app (core r d j))
  | n+1 => added (core r d j) (span r d j) (core r d (j+1)) + count r d (j+1) n

theorem end_layer (p : Profile r d j q t) (h : PrefixLE (.app d) (width r j)) :
    PrefixLE (.app q) t := by
  rcases prefix_next_dichotomy (.app q) t with w|w
  · exact w
  have e := (stretch (g:=common r d j) (a:=t) (b:=.app q)
    (bodyGCD_ne_zero_left (fun z=>nomatch z))).mpr w
  unfold common at e
  rw [p.stretch,p.modulus] at e
  exact False.elim (impossible e h)

theorem descend (r d : Body) (j n : Nat) (h : PrefixLE (.app d) (width r (j+n))) :
    Exact r d j (Fin (count r d j n)) := by
  induction n generalizing j with
  | zero => exact terminal (computed r d j) (end_layer (computed r d j) h)
  | succ n ih =>
    have e : j+1+n=j+n.succ := Nat.succ_add j n
    exact layer (computed r d j) (computed r d (j+1)) (ih (j+1) (by rw [e];exact h))

theorem enough (r d : Body) : PrefixLE (.app d) (width r (rank d)) := by
  induction d with
  | x => exact prefix_refl _
  | app d ih =>
    have grow : PrefixLE (.app (width r (rank d))) (width r (rank (.app d))) := by
      let w := width r (rank d)
      have f : PrefixLE unit w := by
        rcases prefix_next_dichotomy w .x with z|z
        · exact False.elim (positive r (rank d) (prefix_zero_only z))
        exact z
      have b : PrefixLE unit (substituteArrow (.app r) w) :=
        prefix_trans_body f ⟨substituteArrow r w,rfl⟩
      obtain ⟨a,k⟩ := b
      exact ⟨a,(splice_right_app w a).symm.trans
        (congrArg (splice w) (show Body.app a = substituteArrow (.app r) w from k))⟩
    obtain ⟨v,e⟩ := ih
    exact prefix_trans_body ⟨v,congrArg Body.app e⟩ grow

theorem all_radices (r d : Body) : Exact r d 0 (Fin (count r d 0 (rank d))) :=
  descend r d 0 _ (by rw [Nat.zero_add];exact enough r d)

#print axioms clear_factor
#print axioms computed
#print axioms end_layer
#print axioms descend
#print axioms enough
#print axioms all_radices

-- Use any cutoff satisfying the width bound, not necessarily rank d.
#eval let f := fun b n k => count (PrimeOrbit.body (b-2)) (PrimeOrbit.body (n-1)) 0 k
      (f 10 12 2, f 10 60 2, f 10 16 2, f 2 12 4, f 6 12 2)
end FreeProofAction.SuffixCount
