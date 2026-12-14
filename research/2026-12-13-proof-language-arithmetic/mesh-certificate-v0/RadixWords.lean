import RadixPhase
set_option autoImplicit false
namespace FreeProofAction.RadixPhase
open ActionPrimes
open BinaryPhase (Strict strict_ne)
variable {r : Body}

def first (r : Body) : Lead r := ⟨⟨unit,⟨r,rfl⟩⟩,(fun q=>nomatch q)⟩
def top (r : Body) : Letter r := ⟨.app r,prefix_refl _⟩

theorem next (b : Letter r) : b.val = .app r ∨ PrefixLE (.app b.val) (.app r) := by
  rcases prefix_next_dichotomy (.app r) b.val with t | t
  · exact .inl (prefix_antisymm b.property t)
  · exact .inr t

theorem successor (a : Lead r) (w : List (Letter r)) :
    ∃ h s, value (r:=r) h s = .app (value a w) := by
  induction w with
  | nil =>
    rcases next a.val with e | t
    · refine ⟨first r,[home _],?_⟩
      change substituteArrow (base r) unit = .app a.val.val
      rw [mul_unit_right,e];rfl
    · exact ⟨⟨⟨.app a.val.val,t⟩,(fun q=>nomatch q)⟩,[],rfl⟩
  | cons b w ih =>
    rcases next b with e | t
    · obtain ⟨h,s,z⟩ := ih
      refine ⟨h,home _ :: s,?_⟩
      change substituteArrow (base r) (value h s) = .app (splice b.val (substituteArrow (base r) (value a w)))
      rw [z,e,scale_comm,substituteArrow,scale_comm (value a w) (base r)]
      rfl
    · exact ⟨a,⟨.app b.val,t⟩::w,rfl⟩

theorem represents (r d : Body) : ∃ a w, value (r:=r) a w = .app d := by
  induction d with
  | x => exact ⟨first r,[],rfl⟩
  | app d ih =>
    obtain ⟨a,w,e⟩ := ih
    obtain ⟨h,s,q⟩ := successor a w
    exact ⟨h,s,q.trans (congrArg Body.app e)⟩

def cap (r : Body) : Nat → Body
  | 0 => .app r
  | n+1 => digit (top r) (cap r n)

theorem small (a : Lead r) (w : List (Letter r)) (n : Nat) (h : w.length ≤ n) :
    PrefixLE (value a w) (cap r n) := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact a.val.property
    | cons b w => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    cases w with
    | nil => exact prefix_trans_body a.val.property ⟨substituteArrow (base r) (cap r n),rfl⟩
    | cons b w =>
      obtain ⟨t,k⟩ := ih w (Nat.le_of_succ_le_succ h)
      apply prefix_trans_body (b:=digit b (cap r n))
      · exact ⟨substituteArrow (base r) t,(shift b _ _).trans (congrArg (digit b) k)⟩
      obtain ⟨l,p⟩ := b.property
      refine ⟨l,?_⟩
      unfold digit
      rw [splice_assoc,splice_comm _ l,← splice_assoc,p]
      rfl

theorem large (r : Body) (n : Nat) (b : Body) :
    ∃ a : Lead r, ∃ w d, value a w = .app d ∧ Irreducible (.app d) ∧
      ¬ FactorsInto (.app d) (base r) ∧ PrefixLE b (value a w) ∧ n ≤ w.length := by
  let c := splice (base r) (splice b (cap r n))
  obtain ⟨p,s,hp,e⟩ := body_primes_unbounded c
  cases p with
  | x => exact False.elim (hp.1 rfl)
  | app d =>
    obtain ⟨a,w,k⟩ := represents r d
    have pc : PrefixLE c (.app d) := ⟨_,e⟩
    have back : ¬PrefixLE (.app d) c :=
      fun t => strict_ne (u:=c) (v:=.app d) ⟨_,e⟩ (prefix_antisymm pc t)
    have mid : PrefixLE (splice b (cap r n)) c := ⟨base r,splice_comm ..⟩
    refine ⟨a,w,d,k,hp,?_,?_,?_⟩
    · intro fac
      exact back (prefix_trans_body (factor_prefix_of_nonzero fac (fun t=>nomatch t))
        ⟨splice b (cap r n),rfl⟩)
    · rw [k]
      exact prefix_trans_body ⟨cap r n,rfl⟩ (prefix_trans_body mid pc)
    · rcases Nat.le_total n w.length with q | q
      · exact q
      have l := small a w n q
      rw [k] at l
      exact False.elim (back (prefix_trans_body l (prefix_trans_body ⟨b,splice_comm ..⟩ mid)))

#print axioms next
#print axioms successor
#print axioms represents
#print axioms small
#print axioms large
end FreeProofAction.RadixPhase
