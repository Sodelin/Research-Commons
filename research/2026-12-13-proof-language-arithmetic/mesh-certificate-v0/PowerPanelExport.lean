import PowerPanelAudit
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}
variable (p : Fin m → Claim n) (a : Basis p m)

private def nextCache (x : Claim a.rank) (old : Store) :=
  stamp (grow (pack x) (old.map Prod.fst)) (updateS (fetch old) x)

/-- Produce reduced layers in arrival order; none after first failure. -/
def emit : List (Claim n) → Cursor → List Store
  | _,.stopped _ _ => []
  | [],_ => []
  | x::xs,.live k old =>
    let y := projectClaim p a x
    nextCache p a y old :: emit xs (advance y (.live k old))

theorem emit_agrees (xs : List (Claim n)) (s : Cursor) :
    emit p a xs s=demand (xs.map (projectClaim p a)) s := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | stopped _ _ => rfl
    | live k old =>
      change nextCache p a (projectClaim p a x) old ::
        emit p a xs (advance (projectClaim p a x) (.live k old))=
        nextCache p a (projectClaim p a x) old ::
        demand (xs.map (projectClaim p a)) (advance (projectClaim p a x) (.live k old))
      exact congrArg (List.cons _) (ih _)

def exportLayers (xs : List (Claim n)) := emit p a xs (startLive a.rank)

theorem export_accepted (xs : List (Claim n)) (tail : List Store) :
    inspectProjected p a xs (startLive a.rank) (exportLayers p a xs ++ tail)=
      some (runProjected p a xs,tail) := by
  apply (inspect_exact ..).mpr
  exact ⟨rfl,congrArg (fun v=>v++tail) (emit_agrees p a xs _)⟩

theorem export_inverse (xs : List (Claim n)) (cs rest : List Store) (s : Cursor) :
    inspectProjected p a xs (startLive a.rank) cs=some (s,rest) ↔
      s=runProjected p a xs ∧ cs=exportLayers p a xs ++ rest := by
  rw [exportLayers,emit_agrees]
  exact inspect_exact ..

theorem export_count (xs : List (Claim n)) :
    (exportLayers p a xs).length=(runProjected p a xs).processed := by
  rw [exportLayers,emit_agrees,runProjected,on_demand,audit_size]
  exact (Nat.zero_add _).symm

private theorem appLen {α : Type} (xs ys : List α) : (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add ..).symm

private theorem cancelZero (x y : Nat) (h : x+y=x) : y=0 := by
  induction x with
  | zero => exact (Nat.zero_add _).symm.trans h
  | succ x ih =>
    rw [Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem appNil {α : Type} (xs : List α) : xs++[]=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem export_minimal (xs : List (Claim n)) (cs rest : List Store) (s : Cursor)
    (h : inspectProjected p a xs (startLive a.rank) cs=some (s,rest)) :
    cs.length=s.processed+rest.length ∧ ((cs.length=s.processed) ↔ cs=exportLayers p a xs) := by
  obtain ⟨v,w⟩ := (export_inverse ..).mp h
  have e : (exportLayers p a xs).length=s.processed := (export_count p a xs).trans (congrArg Cursor.processed v.symm)
  have l := (congrArg List.length w).trans ((appLen ..).trans (congrArg (fun x=>x+rest.length) e))
  constructor
  · exact l
  constructor
  · intro d
    have z : rest.length=0 := cancelZero _ _ (l.symm.trans d)
    cases rest with
    | nil => exact w.trans (appNil _)
    | cons _ _ => exact False.elim (Nat.noConfusion z)
  intro u
  exact (congrArg List.length u).trans e

theorem export_original (b : BinaryPanel p) (xs : List (Claim n))
    (bin : Binary xs.reverse) (reads : Reads p xs.reverse) (tail : List Store) :
    ∃ s,inspectProjected p a xs (startLive a.rank) (exportLayers p a xs ++ tail)=some (s,tail) ∧
      s.result=(runLive xs).result ∧ (exportLayers p a xs).length=s.processed ∧
      ∀ j bs,s.result=.failed j bs → FirstAt xs.reverse j bs ∧ (exportLayers p a xs).length=j+1 := by
  obtain ⟨e,w⟩ := stream_exact p a b xs bin reads
  have l := export_count p a xs
  exact ⟨_,export_accepted p a xs tail,e,l,fun j bs h=>⟨(w j bs h).1,l.trans (w j bs h).2⟩⟩

#print axioms emit_agrees
#print axioms export_accepted
#print axioms export_inverse
#print axioms export_count
#print axioms export_minimal
#print axioms export_original
private def sample := basis examplePanel (by intro i;unfold examplePanel;split <;> rfl) 2 (Nat.le_refl _)
private def demo (xs : List (Claim 3)) :=
  let cs := exportLayers examplePanel sample xs
  (cs.length,(inspectProjected examplePanel sample xs (startLive sample.rank) (cs++[[],[]])).map
    (fun p=>(p.1.result,p.2.length)))
#eval demo []
#eval demo [ab,ab,bc,ac,clash 3]
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

