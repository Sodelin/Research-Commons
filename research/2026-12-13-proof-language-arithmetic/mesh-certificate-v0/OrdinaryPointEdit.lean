import FinitePuncturedPlan
set_option autoImplicit false
namespace OrdinaryPointEdit
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open OrdinaryTag (Sum ordinary)
open RelationalTail (Supply Late Lower Upper)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open SignedOrderCore PairArithmetic

private theorem map_sum {G H : Graph} {k : Int} {a b v : Value}
    (m : ∀ x y, G x y → H x y) (s : Sum G k a b v) : Sum H k a b v := by
  induction s with
  | leaf xy f l r g => exact .leaf xy f l r (m _ _ g)
  | join _ _ l r => exact .join l r

private theorem map_late {G H : Graph} {a b v : Value} {n : Nat}
    (m : ∀ x y, G x y → H x y) (s : Late (ordinary G a b) n v) :
    Late (ordinary H a b) n v := by
  obtain ⟨i,hi,q⟩ := s
  exact ⟨i,hi,map_sum m q⟩

theorem pointwise {G H : Graph} {a b : Value} (e : ∀ x y, G x y ↔ H x y) :
    SameTests G H a b := by
  have gh x y : G x y → H x y := (e x y).mp
  have hg x y : H x y → G x y := (e x y).mpr
  intro p
  exact ⟨⟨fun ⟨k,h,n,f⟩=>⟨k,h,n,fun x t=>f x (map_late hg t)⟩,
      fun ⟨k,h,n,f⟩=>⟨k,h,n,fun x t=>f x (map_late gh t)⟩⟩,
    ⟨fun ⟨k,h,n,f⟩=>⟨k,h,n,fun x t=>f x (map_late hg t)⟩,
      fun ⟨k,h,n,f⟩=>⟨k,h,n,fun x t=>f x (map_late gh t)⟩⟩⟩

theorem congr {G H : Graph} {a b : Value} (e : ∀ x y, G x y ↔ H x y) :
    Integrates G a b ↔ Integrates H a b := by
  constructor
  · intro h
    exact OrdinaryCutReplacement.transfer (pointwise e) h
      (fun n=>let ⟨x,q⟩:=h.1 n; ⟨x,map_late (fun x y=>(e x y).mp) q⟩)
  · intro h
    exact OrdinaryCutReplacement.transfer (pointwise (fun x y=>(e x y).symm)) h
      (fun n=>let ⟨x,q⟩:=h.1 n; ⟨x,map_late (fun x y=>(e x y).mpr) q⟩)

private theorem glue_self (m : Value) (G : Graph) (x y : Value) :
    FreeSeam.glue m G G x y ↔ G x y := by
  constructor
  · rintro (h|h) <;> exact h.2
  intro g
  by_cases h : x.v*m.d < m.v*x.d
  · exact .inl ⟨weak h,g⟩
  · exact .inr ⟨order h,g⟩

def edit (m : Value) (G : Graph) (B : Value → Prop) : Graph :=
  fun x y => (¬Same x m ∧ G x y) ∨ (Same x m ∧ B y)

theorem edit_split (m : Value) (G : Graph) (B : Value → Prop) (x y : Value) :
    PuncturedSeam.altered m G G B x y ↔ edit m G B x y := by
  constructor
  · rintro (h|h)
    · exact .inl ⟨fun e=>noLt (show le m x by change x.v*m.d=m.v*x.d at e; change m.v*x.d≤x.v*m.d; rw [←e]; exact refl _) h.1,h.2⟩
    · rcases h with h|h
      · exact .inl ⟨fun e=>noLt (show le x m by change x.v*m.d=m.v*x.d at e; change x.v*m.d≤m.v*x.d; rw [e]; exact refl _) h.1,h.2⟩
      · exact .inr h
  rintro (⟨n,g⟩|h)
  · by_cases e : x.v*m.d < m.v*x.d
    · exact .inl ⟨e,g⟩
    have o : le m x := order e
    have e' : m.v*x.d < x.v*m.d := by
      by_cases s : m.v*x.d < x.v*m.d
      · exact s
      exact False.elim (n (anti (order s) o))
    exact .inr (.inl ⟨e',g⟩)
  exact .inr (.inr h)

theorem interior {a m b : Value} {G : Graph} {B : Value → Prop}
    (am : lt a m) (mb : lt m b) (g : Integrates G a b) :
    (Integrates (edit m G B) a b ↔ SeamSpike.Bounded B) ∧
    (SeamSpike.Bounded B → SameTests G (edit m G B) a b) := by
  have u : Integrates (FreeSeam.glue m G G) a b := (congr (glue_self m G)).mpr g
  obtain ⟨l,r⟩ := (OrdinaryFreeSeam.criterion am mb).mp u
  refine ⟨(congr (edit_split m G B)).symm.trans (PuncturedSeam.iff_bounded am mb l r),?_⟩
  intro w p
  have s := PuncturedSeam.replacement (B:=B) am mb l r w
  have g' := pointwise (a:=a) (b:=b) (glue_self m G) p
  have h' := pointwise (a:=a) (b:=b) (edit_split m G B) p
  exact ⟨g'.1.symm.trans ((s.2 p).1.symm.trans h'.1),
    g'.2.symm.trans ((s.2 p).2.symm.trans h'.2)⟩

structure Site (a b : Value) where
  atPoint : Value
  choices : Value → Prop
  left : lt a atPoint
  right : lt atPoint b
  bounded : SeamSpike.Bounded choices

def editRoster {a b : Value} (G : Graph) : List (Site a b) → Graph
  | [] => G
  | s :: tail => editRoster (edit s.atPoint G s.choices) tail

theorem roster {a b : Value} (sites : List (Site a b)) {G : Graph}
    (g : Integrates G a b) :
    Integrates (editRoster G sites) a b ∧ SameTests G (editRoster G sites) a b := by
  induction sites generalizing G with
  | nil => exact ⟨g,fun _=>⟨Iff.rfl,Iff.rfl⟩⟩
  | cons s tail ih =>
    have step := interior (B:=s.choices) s.left s.right g
    obtain ⟨out,e⟩ := ih (step.1.mpr s.bounded)
    exact ⟨out,fun p=>⟨((step.2 s.bounded) p).1.trans (e p).1,
      ((step.2 s.bounded) p).2.trans (e p).2⟩⟩

#print axioms roster
#print axioms pointwise
#print axioms congr
#print axioms edit_split
#print axioms interior
end OrdinaryPointEdit
