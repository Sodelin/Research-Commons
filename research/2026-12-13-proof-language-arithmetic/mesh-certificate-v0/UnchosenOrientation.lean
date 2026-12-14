import CleanIntegral
import NamedOrientation
import ZeroCollapse
set_option autoImplicit false
namespace UnchosenOrientation
open ModulusZone RelationalTail
open NamedGraph (Agree)
open OrderedNames (Available)
open MovingWindow (Regular atom)
open SortedMovingCut (name)

def oriented (D : Value → Prop) (G : Value → Value → Prop) (A B : Family) : Family :=
  fun n x => (Below A B ∧ name D G A B n x) ∨
             (Below B A ∧ NamedOrientation.backward D G A B n x)

theorem tail {D : Value → Prop} {G : Value → Value → Prop} {A B : Family}
    {n : Nat} {x : Value} : Late (oriented D G A B) n x ↔
    (Below A B ∧ Late (name D G A B) n x) ∨
    (Below B A ∧ Late (NamedOrientation.backward D G A B) n x) := by
  constructor
  · rintro ⟨m,h,a|b⟩
    · exact .inl ⟨a.1,m,h,a.2⟩
    · exact .inr ⟨b.1,m,h,b.2⟩
  · rintro (⟨p,m,h,q⟩|⟨p,m,h,q⟩)
    · exact ⟨m,h,.inl ⟨p,q⟩⟩
    · exact ⟨m,h,.inr ⟨p,q⟩⟩

theorem reflectBelow {A B : Family} (h : Below A B) :
    Below (OrientedCut.reverse B) (OrientedCut.reverse A) := by
  intro k hk
  obtain ⟨n,t⟩ := h k hk
  refine ⟨n,?_⟩
  intro x y a b sep
  obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp a
  obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp b
  exact t _ _ hu hv (OrientedCut.reflected.mp sep)

theorem unionCauchy {F A B : Family} (c : ∀ {n : Nat} {x : Value}, Late F n x → Late A n x ∨ Late B n x)
    (h : Agree A B) (a : Cauchy A) (b : Cauchy B) : Cauchy F := by
  intro k hk
  obtain ⟨i,f⟩ := a k hk
  obtain ⟨j,g⟩ := b k hk
  obtain ⟨l,p⟩ := h.1 k hk
  obtain ⟨m,q⟩ := h.2 k hk
  refine ⟨(i+j)+(l+m),?_⟩
  intro x y hx hy s
  have hi := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_right (i+j) (l+m))
  have hj := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_right (i+j) (l+m))
  have hl := Nat.le_trans (Nat.le_add_right l m) (Nat.le_add_left (l+m) (i+j))
  have hm := Nat.le_trans (Nat.le_add_left m l) (Nat.le_add_left (l+m) (i+j))
  rcases c hx with ax|bx <;> rcases c hy with ay|byy
  · exact f _ _ (lower_cutoff hi ax) (lower_cutoff hi ay) s
  · exact p _ _ (lower_cutoff hl ax) (lower_cutoff hl byy) s
  · exact q _ _ (lower_cutoff hm bx) (lower_cutoff hm ay) s
  · exact g _ _ (lower_cutoff hj bx) (lower_cutoff hj byy) s

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int} {A B : Family}

private theorem available {F : Family} (s : Available D F) : Supply F :=
  fun n => let ⟨x,h,_⟩ := s n; ⟨x,h⟩

theorem overlap (r : Regular D G M) (a : Available D A) (b : Available D B)
    (h : Agree A B) : Agree (name D G A B) (NamedOrientation.backward D G A B) := by
  have bound : ZeroCollapse.Bounded D G M := fun _ _ p q t => (r _ _ p q t).2.2
  have x := ZeroCollapse.agrees_zero bound (ZeroCollapse.actual_witness G) (available a) (available b) h
  have y := ZeroCollapse.agrees_zero bound (ZeroCollapse.actual_witness G) (available b) (available a)
    (show Agree B A from ⟨h.2,h.1⟩)
  let Z := NamedGraph.constant (atom 0)
  have z : Agree Z (OrientedCut.reverse Z) := by
    have same {n : Nat} {v : Value} : Late (OrientedCut.reverse Z) n v ↔ Late Z n v := by
      constructor
      · rintro hh
        obtain ⟨_,⟨m,nm,t⟩,rfl⟩ := OrientedCut.late.mp hh
        change _ = atom 0 at t
        subst_vars
        exact ⟨m,nm,rfl⟩
      · rintro ⟨m,nm,t⟩
        change _ = atom 0 at t
        subst_vars
        exact OrientedCut.late.mpr ⟨_,⟨m,nm,rfl⟩,rfl⟩
    have cz : Cauchy Z := by
      intro k hk
      refine ⟨0,?_⟩
      rintro x y ⟨_,_,px⟩ ⟨_,_,py⟩ sep
      change x = atom 0 at px
      change y = atom 0 at py
      subst_vars
      exact SignedOrderCore.noLt (SignedOrderCore.refl _) (RelationalTail.pos hk sep)
    exact ⟨fun k hk => let ⟨n,g⟩ := cz k hk; ⟨n,fun _ _ a b => g _ _ a (same.mp b)⟩,
      fun k hk => let ⟨n,g⟩ := cz k hk; ⟨n,fun _ _ a b => g _ _ (same.mp a) b⟩⟩
  have s : Supply Z := fun n => ⟨_,n,Nat.le_refl _,rfl⟩
  exact NamedGraph.trans s x (NamedGraph.trans (OrientedCut.supply s) z
    ⟨reflectBelow y.1,reflectBelow y.2⟩)

theorem cut_cases (r : Regular D G M) (hm : 0<M) (a : Available D A) (b : Available D B)
    (ca : Cauchy A) (cb : Cauchy B) (order : (Below A B ∧ ¬ Below B A) ∨ (Below B A ∧ ¬ Below A B) ∨ Agree A B) :
    CutShape.IsCut (oriented D G A B) := by
  have f := SortedMovingCut.supply r a b
  have g := OrientedCut.supply (SortedMovingCut.supply r b a)
  have cf := fun h => OrderedNames.cauchy (MovingWindow.envelope r hm) ca cb h (available a) (available b)
  have cg := fun h => OrientedCut.cauchy (OrderedNames.cauchy (MovingWindow.envelope r hm) cb ca h (available b) (available a))
  rcases order with ⟨ab,nba⟩|⟨ba,nab⟩|h
  · refine CleanCut.cut (fun n => let ⟨x,rx⟩ := f n; ⟨x,tail.mpr (.inl ⟨ab,rx⟩)⟩) ?_
    intro k hk
    obtain ⟨n,t⟩ := cf ab k hk
    have only {x : Value} (h : Late (oriented D G A B) n x) : Late (name D G A B) n x :=
      ((tail.mp h).resolve_right (fun j => nba j.1)).2
    exact ⟨n,fun _ _ hx hy => t _ _ (only hx) (only hy)⟩
  · refine CleanCut.cut (fun n => let ⟨x,rx⟩ := g n; ⟨x,tail.mpr (.inr ⟨ba,rx⟩)⟩) ?_
    intro k hk
    obtain ⟨n,t⟩ := cg ba k hk
    have only {x : Value} (h : Late (oriented D G A B) n x) :
        Late (NamedOrientation.backward D G A B) n x :=
      ((tail.mp h).resolve_left (fun j => nab j.1)).2
    exact ⟨n,fun _ _ hx hy => t _ _ (only hx) (only hy)⟩
  · exact CleanCut.cut (fun n => let ⟨x,rx⟩ := f n; ⟨x,tail.mpr (.inl ⟨h.1,rx⟩)⟩)
      (unionCauchy (fun t => (tail.mp t).imp And.right And.right) (overlap r a b h) (cf h.1) (cg h.2))

theorem cut (r : Regular D G M) (hm : 0<M) (a : Available D A) (b : Available D B)
    (ca : Cauchy A) (cb : Cauchy B) (order : Below A B ∨ Below B A) :
    CutShape.IsCut (oriented D G A B) := by
  apply cut_cases r hm a b ca cb
  by_cases ab : Below A B
  · by_cases ba : Below B A
    · exact .inr (.inr ⟨ab,ba⟩)
    · exact .inl ⟨ab,ba⟩
  · exact .inr (.inl ⟨order.resolve_left ab,ab⟩)

theorem swap {n : Nat} {x : Value} :
    oriented D G A B n x ↔ OrientedCut.reverse (oriented D G B A) n x := by
  constructor
  · rintro (⟨ab,t⟩|⟨ba,y,hy,rfl⟩)
    · exact ⟨OrientedCut.neg x,.inr ⟨ab,x,t,rfl⟩,(OrientedCut.involution x).symm⟩
    · exact ⟨y,.inl ⟨ba,hy⟩,rfl⟩
  · rintro ⟨y,(⟨ba,t⟩|⟨ab,z,t,rfl⟩),rfl⟩
    · exact .inr ⟨ba,y,t,rfl⟩
    · rw [OrientedCut.involution]
      exact .inl ⟨ab,t⟩

#print axioms swap
#print axioms overlap
#print axioms cut_cases
#print axioms cut
end UnchosenOrientation
