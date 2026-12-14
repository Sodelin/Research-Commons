import GaugeReadings
set_option autoImplicit false
namespace LedgerAudit
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Sep Late lower_cutoff Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open GaugeLedger (Ledger readings bracket)
open GaugeWindow (increment)
open NamedGraph (constant Agree)
variable {a b x y l u : Value} {j k : Int} {X : Family}
variable {P : Value → Family} {D : (Value → Prop) → (Value → Prop) → Family → Prop}

-- A supplied family of certified arbitrarily narrow brackets forces
-- coherence of the quantity bracketed; it need not be assumed a name.
theorem squeeze (h : ∀ k : Int, 0<k → ∃ l u, ¬Sep k l u ∧
    Below (constant l) X ∧ Below X (constant u)) : Cauchy X := by
  intro k hk
  have p := mulPos (positive 1) hk
  have q := mulPos (positive 1) p
  obtain ⟨l,u,t,left,right⟩ := h _ q
  obtain ⟨n,f⟩ := left _ p
  obtain ⟨m,g⟩ := right _ q
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  have b := (RelationalTail.split bad l).resolve_left (f l y ⟨n,Nat.le_refl _,rfl⟩
    (lower_cutoff (Nat.le_add_right _ _) hy))
  exact t ((RelationalTail.split b u).resolve_right
    (g x u (lower_cutoff (Nat.le_add_left _ _) hx) ⟨m,Nat.le_refl _,rfl⟩))

private theorem castLe {i m : Nat} (h : i≤m) : Int.ofNat i≤Int.ofNat m := by
  have p : Int.ofNat i+Int.ofNat (m-i)=Int.ofNat m := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat m-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem ordered (d : Ledger P D a b j k x y l u) : le x y := by
  induction d with
  | leaf _ h => exact h
  | @join x y z _ _ _ _ _ _ left right =>
    have f := scale z.pos left
    have g := scale x.pos right
    apply unscale y.pos
    simp only [slide,timesComm,switch] at f g ⊢
    exact tri f g

theorem forced (s : EndpointTest.Supplied P a b) (r : Supply (readings P D a b)) :
    Cauchy (increment P a b) := by
  apply squeeze
  intro k hk
  obtain ⟨n,e⟩ := oneRep hk
  obtain ⟨_,i,ni,j,w,l,u,hj,_,d,t,_⟩ := r n
  have big : k≤Int.ofNat i+1 := e.symm ▸ castLe (Nat.succ_le_succ ni)
  obtain ⟨f,g,_⟩ := bracket d s hj
  exact ⟨l,u,fun bad => t (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) big)),f,g⟩

theorem verify (s : EndpointTest.Supplied P a b) (r : Supply (readings P D a b)) :
    le a b ∧ Supply (increment P a b) ∧ Cauchy (increment P a b) ∧ Cauchy (readings P D a b) ∧
    Agree (readings P D a b) (increment P a b) ∧
    ∀ p, (Lower (readings P D a b) p ↔ Lower (increment P a b) p) ∧
      (Upper (readings P D a b) p ↔ Upper (increment P a b) p) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,d,_⟩ := r 0
  have ab := ordered d
  have sf := PrimitiveIncrement.supply (s b ab (refl _)) (s a (refl _) ab)
  have c := forced s r
  have e := GaugeLedger.agree (D:=D) s sf c
  exact ⟨ab,sf,c,WeakAnchored.through sf e.1 e.2,e,FixedSorted.both r sf e⟩

#print axioms squeeze
#print axioms ordered
#print axioms forced
#print axioms verify
end LedgerAudit
