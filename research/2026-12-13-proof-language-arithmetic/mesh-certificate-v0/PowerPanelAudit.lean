import PowerPanelLive
import PowerAudit
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}
variable (p : Fin m → Claim n) (a : Basis p m)

/-- Audit one reduced layer at a time. No projection of the tail after a
    bad cache or a first conflict. Leftover layers are explicitly untrusted. -/
def inspectProjected : List (Claim n) → Cursor → List Store → Option (Cursor × List Store)
  | _,.stopped j bs,cs => some (.stopped j bs,cs)
  | [],s,cs => some (s,cs)
  | x::xs,.live k c,cs =>
    (audit [projectClaim p a x] (.live k c) cs).bind
      (fun q=>inspectProjected xs q.1 q.2)

theorem inspect_agrees (xs : List (Claim n)) (s : Cursor) (cs : List Store) :
    inspectProjected p a xs s cs=audit (xs.map (projectClaim p a)) s cs := by
  induction xs generalizing s cs with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | stopped j bs => rfl
    | live k c =>
      rw [inspectProjected,←show [projectClaim p a x] ++ xs.map (projectClaim p a)=
        (x::xs).map (projectClaim p a) from rfl,audit_stitch]
      cases audit [projectClaim p a x] (.live k c) cs with
      | none => rfl
      | some q => exact ih _ _

def layers (xs : List (Claim n)) := demand (xs.map (projectClaim p a)) (startLive a.rank)

theorem inspect_exact (xs : List (Claim n)) (cs : List Store) (s : Cursor) (unused : List Store) :
    inspectProjected p a xs (startLive a.rank) cs=some (s,unused) ↔
      s=runProjected p a xs ∧ cs=layers p a xs ++ unused := by
  rw [inspect_agrees,runProjected,on_demand]
  exact audit_exact ..

private theorem mappedAppend (xs ys : List (Claim n)) :
    (xs++ys).map (projectClaim p a)=xs.map (projectClaim p a) ++ ys.map (projectClaim p a) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem inspect_batches (xs ys : List (Claim n)) (s : Cursor) (cs : List Store) :
    inspectProjected p a (xs++ys) s cs=(inspectProjected p a xs s cs).bind
      (fun q=>inspectProjected p a ys q.1 q.2) := by
  rw [inspect_agrees,mappedAppend,audit_stitch,inspect_agrees]
  cases audit (xs.map (projectClaim p a)) s cs with
  | none => rfl
  | some q => exact (inspect_agrees p a ys _ _).symm

private theorem projectedBinary (xs : List (Claim n)) : Binary (xs.map (projectClaim p a)).reverse := by
  have h (ys : List (Claim n)) (rs : List (Claim a.rank)) (b : Binary rs) :
      Binary ((ys.map (projectClaim p a)).reverseAux rs) := by
    induction ys generalizing rs with
    | nil => exact b
    | cons y ys ih =>
      apply ih (projectClaim p a y::rs)
      intro _ u
      cases u with
      | head => rfl
      | tail _ t => exact b _ t
  exact h xs [] (fun _ u=>nomatch u)

private theorem hold (xs ys : List (Claim n)) (s : Cursor) (j bs)
    (q : (feed xs s).result=.failed j bs) :
    feed (xs++ys) s=.stopped j bs := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | live _ _ => contradiction
    | stopped _ _ => cases q;exact halt_early ys _ _
  | cons _ _ ih =>
    cases s with
    | live k c => exact ih _ q
    | stopped _ _ => cases q;rfl

/-- All semantic hypotheses concern the prefix only. Extra input rows
    need not be binary, projected, or valid. In particular, a later
    shorter clash does not change the certificate. -/
theorem certified_stop (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs.reverse) (reads : Reads p xs.reverse)
    (cs unused : List Store) (j : Nat) (bs : List Bool)
    (ok : inspectProjected p a xs (startLive a.rank) cs=some (.stopped j bs,unused)) :
    FirstAt xs.reverse j bs ∧ weight bs≤a.rank+1 ∧
    (layers p a xs).length=j+1 ∧ cs=layers p a xs ++ unused ∧
    ∀ ys : List (Claim n),runLive (xs++ys)=.stopped j bs ∧
      inspectProjected p a (xs++ys) (startLive a.rank) cs=some (.stopped j bs,unused) := by
  obtain ⟨e,u⟩ := (inspect_exact ..).mp ok
  have t : (runProjected p a xs).result=.failed j bs := by rw [←e];rfl
  obtain ⟨v,w⟩ := stream_exact p a b xs bin reads
  rw [inspect_agrees] at ok
  obtain ⟨first,l,_⟩ := audit_witness _ _ _ _ ok (projectedBinary p a xs) j bs rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,q,_⟩ := first
  refine ⟨(w _ _ t).1,Nat.succ_le_succ q,l,u,?_⟩
  intro ys
  refine ⟨hold xs ys (startLive n) _ _ (v.symm.trans t),?_⟩
  rw [inspect_batches,inspect_agrees p a xs,ok]
  cases ys <;> rfl

#print axioms inspect_agrees
#print axioms inspect_exact
#print axioms inspect_batches
#print axioms certified_stop
private def sample := basis examplePanel (by intro i;unfold examplePanel;split <;> rfl) 2 (Nat.le_refl _)
private def demo (cs : List Store) :=
  (inspectProjected examplePanel sample [ab,bc,ac,clash 3] (startLive sample.rank) cs).map
    (fun q=>(q.1.result,q.2.length))
#eval demo (layers examplePanel sample [ab,bc,ac] ++ [[]])
#eval demo (layers examplePanel sample [ab,bc])
#eval demo (layers examplePanel sample [ab,bc] ++ [[]])
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

