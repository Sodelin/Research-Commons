import SlotCount
set_option autoImplicit false
namespace FreeProofAction.MarkedCycle
open ActionPrimes

-- No decidability of the output type is required for this module.
variable {V : Type} {L : Body → V} {d p u v : Body}

def Rotation (L : Body → V) (w : Body) :=
  ∀ t, L (splice w t)=L t

def Shortest (L : Body → V) (p : Body) :=
  Rotation L (.app p) ∧ ∀ k, Rotation L (.app k) → PrefixLE p k

def SameFuture (L : Body → V) (u v : Body) :=
  ∀ t, L (splice t u)=L (splice t v)

def output (L : Body → V) (d : Body) (s : Slot d) := L s.val

private theorem laps (h : Rotation L (.app d)) (q t : Body) :
    L (splice (substituteArrow q (.app d)) t) = L t := by
  induction q with
  | x => rfl
  | app q ih =>
    rw [substituteArrow,splice_assoc,h,ih]

-- Exact upper construction: emit the label of the current slot.
theorem realizes (h : Rotation L (.app d)) (n : Body) :
    output L d (state d n)=L n := by
  unfold output
  rw [position]
  have e := laps h (split d n).q (split d n).r
  rw [(split_ok d n).2] at e
  exact e.symm

theorem future (h : Rotation L (.app d)) (e : state d u=state d v) :
    SameFuture L u v := by
  intro t
  rw [←realizes h (splice t u),←realizes h (splice t v)]
  unfold state at e ⊢
  rw [interpret_splice,interpret_splice,e]

-- Suffices to inspect one full lap: all other suffixes reduce to its slots.
theorem one_lap (h : Rotation L (.app d)) (u v : Body) :
    SameFuture L u v ↔ ∀ t, PrefixLE t d → L (splice t u)=L (splice t v) := by
  constructor
  · exact fun e t _ => e t
  intro e t
  have s : state d (state d t).val=state d t := reaches _
  rw [splice_comm t u,splice_comm t v,←future h s u,←future h s v,
    splice_comm u,splice_comm v]
  exact e _ (state d t).property

theorem rotate_test (h : Rotation L (.app d)) (w : Body) :
    Rotation L w ↔ ∀ t, PrefixLE t d → L (splice w t)=L t := by
  constructor
  · exact fun e t _ => e t
  intro e t
  have s : state d (state d t).val=state d t := reaches _
  rw [←future h s w,e _ (state d t).property]
  exact realizes h t

-- If an earlier start has the same future as a later one, complete
-- the earlier to a full lap to expose a rotation by their gap.
private theorem distinguish (h : Shortest L p) (uv : PrefixLE u v) (vp : PrefixLE v p)
    (e : SameFuture L u v) : u=v := by
  obtain ⟨l,g⟩ := prefix_trans_body uv vp
  have a : splice (.app l) u = .app p :=
    congrArg Body.app ((splice_comm l u).trans g)
  obtain ⟨r,f⟩ := uv
  cases r with
  | x => exact (splice_zero_right u).symm.trans f
  | app r =>
    have t : Rotation L (.app r) := by
      intro j
      have b := e (splice j (.app l))
      rw [←f,splice_assoc,a,splice_assoc,←splice_assoc (.app l) u,a,←splice_assoc j (.app p),
        splice_comm j (.app p),splice_assoc (.app p) j,h.1,h.1,splice_comm j (.app r)] at b
      exact b.symm
    obtain ⟨m,q⟩ := h.2 r t
    have y : PrefixLE (.app r) v := ⟨u,(splice_comm _ _).trans f⟩
    obtain ⟨i,w⟩ := prefix_trans_body y vp
    have z : splice r (.app (splice i m))=r := by
      rw [splice_right_app,←splice_assoc]
      change splice (splice (.app r) i) m = r
      rw [w,q]
    exact False.elim (no_proper_append r _ z)

theorem slots (h : Shortest L p) (s t : Slot p)
    (e : SameFuture L s.val t.val) : s=t := by
  apply Subtype.ext
  rcases cut_compare s.val t.val with ⟨l,f⟩ | ⟨l,f⟩
  · exact distinguish h ⟨l,(cut_iff_splice _ _ _).mp f⟩ t.property e
  exact (distinguish h ⟨l,(cut_iff_splice _ _ _).mp f⟩ s.property (fun k => (e k).symm)).symm

theorem quotient (h : Shortest L p) (u v : Body) :
    SameFuture L u v ↔ state p u=state p v := by
  constructor
  · intro e
    exact slots h _ _ (fun t => (future h.1 (reaches (state p u)) t).trans
      ((e t).trans (future h.1 (reaches (state p v)) t).symm))
  exact future h.1

theorem minimum (h : Shortest L p) {A : Type} (f : A → A) (x : A) (read : A → V)
    (exactly : ∀ n, read (interpret f x n)=L n) :
    ∃ embed : Fin (rank (.app p)) → A, ∀ i j, embed i=embed j → i=j := by
  refine ⟨fun i => interpret f x (place p i).val,?_⟩
  intro i j e
  dsimp only at e
  have a : SameFuture L (place p i).val (place p j).val := by
    intro t
    rw [←exactly,←exactly,interpret_splice,interpret_splice,e]
  have c := congrArg index (slots h _ _ a)
  rw [(size _).1,(size _).1] at c
  exact c

#print axioms realizes
#print axioms future
#print axioms one_lap
#print axioms rotate_test
#print axioms slots
#print axioms quotient
#print axioms minimum
end FreeProofAction.MarkedCycle
