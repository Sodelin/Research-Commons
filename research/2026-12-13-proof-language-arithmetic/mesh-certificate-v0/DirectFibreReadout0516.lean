import CutHost
set_option autoImplicit false
namespace DirectFibreReadout0516
universe u v w
variable {Query : Type u} {Model : Type v} {Output : Type w}

def Invariant (Fits : Query → Model → Prop) (target : Model → Output) (q : Query) : Prop :=
  ∀ M N, Fits q M → Fits q N → target M=target N

/-- Inhabitation rules out a vacuous claim of a unique target value. -/
def Identified (Fits : Query → Model → Prop) (target : Model → Output) (q : Query) (v : Output) : Prop :=
  (∃ M, Fits q M) ∧ ∀ M, Fits q M → target M=v

theorem iffIdentified {Fits : Query → Model → Prop} {target : Model → Output} {q : Query} :
    ((∃ M, Fits q M) ∧ Invariant Fits target q) ↔ ∃ v, Identified Fits target q v := by
  constructor
  · rintro ⟨⟨M,H⟩,I⟩
    exact ⟨target M,⟨M,H⟩,fun N HN => I N M HN H⟩
  · rintro ⟨_,H,K⟩
    exact ⟨H,fun M N HM HN => (K M HM).trans (K N HN).symm⟩

theorem unique {Fits : Query → Model → Prop} {target : Model → Output} {q : Query} {v w : Output}
    (V : Identified Fits target q v) (W : Identified Fits target q w) : v=w := by
  obtain ⟨M,H⟩ := V.1
  exact (V.2 M H).symm.trans (W.2 M H)

/-- An explicitly supplied section turns semantic identification into
    no-search evaluation. Invariance alone is not an algorithm to find
    the section or decide whether the fibre is inhabited. -/
def evaluate (representative : Query → Model) (target : Model → Output) (q : Query) : Output :=
  target (representative q)

theorem evaluateSound {Fits : Query → Model → Prop} {target : Model → Output} {q : Query}
    (representative : Query → Model) (H : Fits q (representative q))
    (I : Invariant Fits target q) : Identified Fits target q (evaluate representative target q) :=
  ⟨⟨_,H⟩,fun M HM => I M (representative q) HM H⟩

theorem obstruction {Fits : Query → Model → Prop} {target : Model → Output} {q : Query}
    {M N : Model} (HM : Fits q M) (HN : Fits q N) (Different : target M≠target N) :
    ¬∃ v, Identified Fits target q v :=
  fun E => Different ((iffIdentified.mpr E).2 M N HM HN)

theorem absentObstruction {Fits : Query → Model → Prop} {target : Model → Output} {q : Query}
    (stable : ∀ v w : Output, (¬¬v=w) → v=w)
    (H : ¬∃ M N, Fits q M ∧ Fits q N ∧ target M≠target N) :
    Invariant Fits target q :=
  fun M N HM HN => stable _ _ (fun ne => H ⟨M,N,HM,HN,ne⟩)

/-- Completed point equality is stable because strict separation is
    impossible under double-negated equality, and equal cuts are
    extensionally equal. No general excluded middle is needed. -/
theorem cutStable (A B : CutHost.Point) (H : ¬¬A=B) : A=B := by
  have I : ¬CutHost.less A B := fun L =>
    H (fun e => by subst B; exact CutHost.asymm L L)
  have J : ¬CutHost.less B A := fun L =>
    H (fun e => by subst B; exact CutHost.asymm L L)
  exact CutHost.extensional _ _ (CutHost.tight I J)

#print axioms iffIdentified
#print axioms evaluateSound
#print axioms obstruction
#print axioms absentObstruction
#print axioms cutStable
end DirectFibreReadout0516
