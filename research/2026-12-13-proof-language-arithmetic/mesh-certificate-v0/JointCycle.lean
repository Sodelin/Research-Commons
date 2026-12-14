import SlotCount
set_option autoImplicit false
namespace FreeProofAction.ActionPrimes
variable {a b d m : Body}

private def pred : Body → Body
  | .x => .x
  | .app t => t

def joint (a b : Body) := pred (bodyLCM (.app a) (.app b))
theorem period_joint (a b : Body) : Body.app (joint a b) = bodyLCM (.app a) (.app b) := by
  have h := bodyLCM_positive (a:=.app a) (b:=.app b) (fun v => by cases v) (fun v => by cases v)
  unfold joint
  cases w : bodyLCM (.app a) (.app b) with
  | x => exact False.elim (h w)
  | app => rfl

def Both (a b n : Body) := Entails (.app a) n ∧ Entails (.app b) n

theorem conjunction (a b n : Body) : Entails (.app (joint a b)) n ↔ Both a b n := by
  rw [period_joint]
  exact join _ _ _

theorem joint_read (a b n : Body) : readBit (joint a b) n=true ↔ Both a b n :=
  (readBit_iff _ _).trans (conjunction _ _ _)

theorem joint_minimum {A : Type} (f : A → A) (x : A) (P : A → Prop)
    (exactly : ∀ n, P (interpret f x n) ↔ Both a b n) :
    ∃ embed : Fin (rank (bodyLCM (.app a) (.app b))) → A,
      ∀ i j, embed i=embed j → i=j := by
  rw [←period_joint]
  exact lower_bound f x P (fun n => (exactly n).trans (conjunction _ _ _).symm)

theorem joint_residual (a b u v : Body) : state (joint a b) u=state (joint a b) v ↔
    ∀ t, Both a b (splice t u) ↔ Both a b (splice t v) := by
  apply (residual _ _ _).trans
  exact ⟨fun h t => (conjunction _ _ _).symm.trans ((h t).trans (conjunction _ _ _)),
    fun h t => (conjunction _ _ _).trans ((h t).trans (conjunction _ _ _).symm)⟩

-- Project any cycle onto a divisor cycle. The discarded full laps act
-- identically on every smaller slot, not just at the initial position.
theorem project (h : FactorsInto (.app d) (.app m)) (n : Body) :
    state d (state m n).val = state d n := by
  have s := split_ok m n
  have e := s.2
  rw [scale_comm] at e
  have v := factors_trans h (show FactorsInto (.app m) (substituteArrow (.app m) (split m n).q)
    from ⟨_,rfl⟩)
  rw [position]
  let P := fun z : Slot d => z = state d (split m n).r
  have w : Preserves tick P (.app d) := fun z g => by rw [period];exact g
  have k := propagate v _ tick P w (state d (split m n).r) rfl
  unfold P state at k
  rw [←interpret_splice,e] at k
  exact k.symm

def pair (a b n : Body) := (state a n,state b n)
def decode (a b : Body) (s : Slot (joint a b)) := pair a b s.val

theorem recovers (a b n : Body) :
    decode a b (state (joint a b) n) = pair a b n := by
  have h := (conjunction a b _).mp (propagate (factors_refl_body _))
  exact Prod.ext (project ((entails_iff _ _).mp h.1) n)
    (project ((entails_iff _ _).mp h.2) n)

theorem pair_iff (a b u v : Body) :
    pair a b u=pair a b v ↔ state (joint a b) u=state (joint a b) v := by
  constructor
  · intro e
    apply (joint_residual _ _ _ _).mpr
    exact fun t => and_congr ((residual a u v).mp (congrArg Prod.fst e) t)
      ((residual b u v).mp (congrArg Prod.snd e) t)
  intro h
  rw [←recovers a b u,←recovers a b v,h]

theorem decode_injective (s t : Slot (joint a b)) (e : decode a b s=decode a b t) : s=t := by
  have h := (pair_iff a b s.val t.val).mp e
  rw [reaches,reaches] at h
  exact h

-- Finite image description of the entire reachable pair orbit. Every
-- reachable pair occurs at exactly one index during the first joint lap.
theorem orbit (p : Slot a × Slot b) :
    (∃ n, pair a b n=p) ↔ ∃ i : Fin (rank (.app (joint a b))),
      decode a b (place _ i)=p ∧ ∀ j, decode a b (place _ j)=p → j=i := by
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨index (state (joint a b) n),by rw [(size _).2,recovers],?_⟩
    intro j e
    have h := decode_injective _ _ (e.trans (recovers a b n).symm)
    exact ((size _).1 j).symm.trans (congrArg index h)
  rintro ⟨i,h,_⟩
  exact ⟨(place _ i).val,h⟩

#print axioms period_joint
#print axioms conjunction
#print axioms joint_read
#print axioms joint_minimum
#print axioms joint_residual
#print axioms project
#print axioms recovers
#print axioms pair_iff
#print axioms decode_injective
#print axioms orbit
end FreeProofAction.ActionPrimes
