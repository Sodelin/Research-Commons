import PowerProbeAtlas
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
namespace ProbePanel
variable {n m : Nat} (p : Fin m → Claim n)

def view (f : Row n) : Row m := fun i=>answer (p i) f

/-- Dependence is tested separately per claim: the cover test can
    examine arbitrary sublists. Equality of joint verdicts alone is weaker. -/
def Reads (ts : List (Claim n)) :=
  ∀ t,t∈ts → ∀ f g,(∀ i,view p f i=view p g i) → Holds t f → Holds t g

def Adequate (fs : List (Row n)) :=
  ∀ ts : List (Claim n),Binary ts → Reads p ts →
    ∀ k,¬ OriginalBudget ts k → probeCover ts fs k=true

def Represents (fs : List (Row n)) :=
  ∀ f : Row n,∃ g,g∈fs ∧ ∀ i,view p f i=view p g i

def BinaryPanel := ∀ i,(p i).row.d=2

private def demandBit (a : Row m) (i : Fin m) :=
  if a i then p i else opposite (p i)
private def demandBits (a : Row m) : (k : Nat) → k≤m → List (Claim n)
  | 0,_ => []
  | k+1,h => demandBit p a ⟨k,h⟩ :: demandBits a k (Nat.le_of_lt h)

private theorem forced (b : BinaryPanel p) (a : Row m) (g : Row n) (i : Fin m) :
    Holds (demandBit p a i) g ↔ a i=view p g i := by
  unfold demandBit view
  cases a i with
  | true => exact ⟨fun h=>((answer_ok ..).mpr h).symm,fun h=>(answer_ok ..).mp h.symm⟩
  | false =>
    apply (opposite_ok _ (b i) _).trans
    constructor
    · intro h
      cases e : answer (p i) g with
      | false => rfl
      | true => exact False.elim (h ((answer_ok ..).mp e))
    intro h z
    exact Bool.false_ne_true (h.trans ((answer_ok ..).mpr z))

private theorem pinFacts (b : BinaryPanel p) (f : Row n) (k) (l : k≤m) :
    Binary (demandBits p (view p f) k l) ∧ Reads p (demandBits p (view p f) k l) ∧
    Fits (demandBits p (view p f) k l) f ∧
    ∀ g,Fits (demandBits p (view p f) k l) g → ∀ i : Fin m,i.val<k → view p f i=view p g i := by
  induction k with
  | zero => exact ⟨fun _ u=>(nomatch u),fun _ u=>(nomatch u),fun _ u=>(nomatch u),
      fun _ _ _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨v,z,u,r⟩ := ih (Nat.le_of_lt l)
    rw [demandBits]
    refine ⟨?_,?_,?_,?_⟩
    · intro _ y
      cases y with
      | head => unfold demandBit;split <;> exact b _
      | tail _ h => exact v _ h
    · intro _ y
      cases y with
      | head =>
        intro x g e h
        exact (forced p b _ _ _).mpr (((forced p b _ _ _).mp h).trans (e _))
      | tail _ h => exact z _ h
    · intro _ y
      cases y with
      | head => exact (forced p b _ _ _).mpr rfl
      | tail _ h => exact u _ h
    intro g a i t
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with
    | inl q => exact r g (fun _ h=>a _ (.tail _ h)) i q
    | inr q =>
      obtain ⟨i,w⟩ := i
      change i=k at q
      subst i
      exact (forced p b _ _ _).mp (a _ (.head _))

/-- No independence assumed. The exact criterion is coverage of the
    reachable observation vectors, not of all ambient assignments. -/
theorem panel_exact (b : BinaryPanel p) (fs : List (Row n)) :
    Adequate p fs ↔ Represents p fs := by
  constructor
  · intro q f
    let xs := demandBits p (view p f) m (Nat.le_refl _)
    obtain ⟨v,z,h,r⟩ := pinFacts p b f m (Nat.le_refl _)
    have no : ¬ OriginalBudget xs xs.length := by
      rintro ⟨rs,s,_,bad⟩
      exact bad f (fun t u=>h t (s.subset u))
    obtain ⟨g,j,u⟩ := (probe_exact ..).mp (q xs v z xs.length no) xs (List.Sublist.refl _) (Nat.le_refl _)
    exact ⟨g,j,fun i=>r g u i i.isLt⟩
  intro full xs bin reads k no
  obtain ⟨gs,q⟩ := (probe_complete bin k).mpr no
  apply (probe_exact ..).mpr
  intro rs s l
  obtain ⟨f,_,h⟩ := (probe_exact ..).mp q rs s l
  obtain ⟨g,j,e⟩ := full f
  exact ⟨g,j,fun t u=>reads t (s.subset u) f g e (h t u)⟩

private theorem mapped {α β : Type} (f : α → β) {x : α} {xs : List α}
    (h : x∈xs) : f x∈xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem size {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

def liftAtlas (lift : Row m → Row n) := (atlas m).map lift

theorem panel_atlas (b : BinaryPanel p) (lift : Row m → Row n)
    (r : ∀ a i,view p (lift a) i=a i) :
    Adequate p (liftAtlas lift) ∧ (liftAtlas lift).length=2^m := by
  refine ⟨(panel_exact p b _).mpr ?_,(size lift _).trans (atlas_exact m).2⟩
  intro f
  obtain ⟨a,h,e⟩ := (atlas_exact m).1 (view p f)
  exact ⟨lift a,mapped lift h,fun i=>(e i).trans (r a i).symm⟩

theorem panel_min (b : BinaryPanel p) (r : ∀ a : Row m,∃ f,∀ i,view p f i=a i)
    (fs : List (Row n)) (h : Adequate p fs) : 2^m≤fs.length := by
  rw [←size (view p) fs]
  apply atlas_min
  intro a
  obtain ⟨f,t⟩ := r a
  obtain ⟨g,j,e⟩ := (panel_exact p b fs).mp h f
  exact ⟨view p g,mapped _ j,fun i=>(t i).symm.trans (e i)⟩

theorem panel_price (b : BinaryPanel p) (lift : Row m → Row n)
    (r : ∀ a i,view p (lift a) i=a i) (k : Nat) :
    (∃ fs,Adequate p fs ∧ fs.length≤k) ↔ 2^m≤k := by
  constructor
  · rintro ⟨fs,h,l⟩
    exact Nat.le_trans (panel_min p b (fun a=>⟨lift a,r a⟩) fs h) l
  intro h
  obtain ⟨q,l⟩ := panel_atlas p b lift r
  exact ⟨_,q,l.symm ▸ h⟩

/-- Two overlapping parity comparisons on three coordinates. Fix the
    middle bit to false to realize every joint answer. -/
def examplePanel : Fin 2 → Claim 3 := fun i=>if i.val=0 then ab else bc
def exampleLift (a : Row 2) := Gap.vec (!(a ⟨0,by decide⟩)) false (!(a ⟨1,by decide⟩))

theorem example_price (k : Nat) :
    (∃ fs,Adequate examplePanel fs ∧ fs.length≤k) ↔ 4≤k := by
  apply panel_price examplePanel _ exampleLift _ k
  · intro i; unfold examplePanel;split <;> rfl
  intro a i
  unfold exampleLift
  obtain ⟨i,h⟩ := i
  cases i with
  | zero =>
    change view examplePanel (Gap.vec (!(a ⟨0,by decide⟩)) false (!(a ⟨1,by decide⟩))) ⟨0,h⟩=a ⟨0,h⟩
    cases a ⟨0,h⟩ <;> cases a ⟨1,by decide⟩ <;> rfl
  | succ i =>
    cases i with
    | zero => cases a ⟨0,by decide⟩ <;> cases a ⟨1,h⟩ <;> rfl
    | succ i => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

#print axioms example_price
#eval (liftAtlas exampleLift).length
#eval probeCover [ab,bc,opposite ab] (liftAtlas exampleLift) 1
#eval probeCover [ab,bc,opposite ab] (liftAtlas exampleLift) 2
#print axioms panel_exact
#print axioms panel_min
#print axioms panel_atlas
#print axioms panel_price
end ProbePanel
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

