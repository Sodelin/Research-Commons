import VectorRelationalLimit1025
set_option autoImplicit false
namespace FinitePanelReadout1040
open ModulusZone (Value)
open MovingWindow (Near atom)
open RelationalTail (Family Late Supply Lower Upper)
open SignedOrderCore PairArithmetic
open NamedGraph (Agree)

universe u
variable {I : Type u}
def Bank (I : Type u) := Nat → (I → Value) → Prop
def LateBank (F : Bank I) (n : Nat) (x : I → Value) := ∃ j,n≤j ∧ F j x
def Supplied (F : Bank I) := ∀ n,∃ x,LateBank F n x
def Coord (F : Bank I) (i : I) : Family := fun n r=>∃ x,F n x ∧ r=x i
def NearOn (S : List I) (k : Int) (x y : I → Value) := ∀ i, i ∈ S → Near k (x i) (y i)
def CloseOn (S : List I) (F G : Bank I) :=
  ∀ k : Int, 0<k → ∃ n,∀ x y,LateBank F n x → LateBank G n y → NearOn S k x y
def WitnessOn (S : List I) (F G : Bank I) :=
  ∀ k : Int, 0<k → ∀ n,∃ x y,LateBank F n x ∧ LateBank G n y ∧ NearOn S k x y

private theorem drop {F : Bank I} {x : I → Value} {n m : Nat} (e : n≤m) (h : LateBank F m x) :
    LateBank F n x := by
  obtain ⟨j,jm,p⟩ := h
  exact ⟨j,Nat.le_trans e jm,p⟩

variable {F G : Bank I} {S : List I}

/-- Separate coordinate cut proofs suffice for any supplied finite panel.
    A common cutoff is obtained by merging finitely many local ones. -/
theorem panel_iff : CloseOn S F G ↔ ∀ i, i∈S → Agree (Coord F i) (Coord G i) := by
  constructor
  · intro c i hi
    constructor <;> intro k hk <;> obtain ⟨n,h⟩ := c k hk
    · refine ⟨n,?_⟩
      rintro _ _ ⟨j,nj,x,ex,rfl⟩ ⟨l,nl,y,ey,rfl⟩
      exact (h x y ⟨j,nj,ex⟩ ⟨l,nl,ey⟩ i hi).2
    · refine ⟨n,?_⟩
      rintro _ _ ⟨l,nl,y,ey,rfl⟩ ⟨j,nj,x,ex,rfl⟩
      exact (h x y ⟨j,nj,ex⟩ ⟨l,nl,ey⟩ i hi).1
  · intro c k hk
    induction S with
    | nil => exact ⟨0,fun _ _ _ _ _ h=>False.elim (List.not_mem_nil h)⟩
    | cons i tail ih =>
      obtain ⟨l,hl⟩ := NamedContinuity.close_of_agree (c i (List.mem_cons_self ..)) hk
      obtain ⟨r,hr⟩ := ih (fun j hj=>c j (List.mem_cons_of_mem i hj))
      refine ⟨l+r,fun x y hx hy j hj=>?_⟩
      cases hj with
      | head =>
        obtain ⟨n,nl,ex⟩ := drop (Nat.le_add_right l r) hx
        obtain ⟨m,ml,ey⟩ := drop (Nat.le_add_right l r) hy
        exact hl _ _ ⟨n,nl,x,ex,rfl⟩ ⟨m,ml,y,ey,rfl⟩
      | tail _ e => exact hr x y (drop (Nat.le_add_left r l) hx) (drop (Nat.le_add_left r l) hy) j e

theorem cofinal_iff (p : CloseOn S F F) (q : CloseOn S G G)
    (sf : Supplied F) (sg : Supplied G) : WitnessOn S F G ↔ CloseOn S F G := by
  constructor
  · intro w k hk
    have h2 := mulPos (positive 1) hk
    have h4 := mulPos (positive 1) h2
    obtain ⟨i,a⟩ := p _ h2
    obtain ⟨j,b⟩ := q _ h4
    obtain ⟨u,v,U,V,X⟩ := w _ h4 (i+j)
    refine ⟨i+j,fun x y x' y' r rr=>?_⟩
    have ie := Nat.le_add_right i j
    have je := Nat.le_add_left j i
    exact TubeAtlas.near_join (a x u (drop ie x') (drop ie U) r rr)
      (TubeAtlas.near_join (X r rr) (b v y (drop je V) (drop je y') r rr))
  · intro w k hk m
    obtain ⟨n,q⟩ := w k hk
    obtain ⟨u,U⟩ := sf (n+m)
    obtain ⟨v,V⟩ := sg (n+m)
    exact ⟨u,v,drop (Nat.le_add_left m n) U,drop (Nat.le_add_left m n) V,
      q _ _ (drop (Nat.le_add_right n m) U) (drop (Nat.le_add_right n m) V)⟩

private theorem map_supply {F : Bank I} (s : Supplied F) (i : I) : Supply (Coord F i) := by
  intro n
  obtain ⟨x,j,p,e⟩ := s n
  exact ⟨x i,j,p,x,e,rfl⟩

theorem witnessed_tests (p : CloseOn S F F) (q : CloseOn S G G)
    (ss : Supplied F) (tt : Supplied G) (w : WitnessOn S F G)
    {i : I} (hi : i∈S) (r : Value) :
    (Lower (Coord F i) r ↔ Lower (Coord G i) r) ∧
    (Upper (Coord F i) r ↔ Upper (Coord G i) r) :=
  FixedSorted.both (map_supply ss i) (map_supply tt i)
    (panel_iff.mp ((cofinal_iff p q ss tt).mp w) i hi) r

def Global (F G : Bank I) :=
  ∀ k : Int, 0<k → ∃ n,∀ x y,LateBank F n x → LateBank G n y → ∀ i, Near k (x i) (y i)

theorem census (c : ∀ i : I, i∈S) :
    Global F G ↔ ∀ i, Agree (Coord F i) (Coord G i) := by
  constructor
  · intro h i
    have h' : CloseOn S F G := by
      intro k hk
      obtain ⟨n,g⟩ := h k hk
      exact ⟨n,fun x y p q i _=>g x y p q i⟩
    exact panel_iff.mp h' i (c i)
  · intro h k hk
    have u : CloseOn S F G := panel_iff.mpr (fun i _=>h i)
    obtain ⟨n,g⟩ := u k hk
    exact ⟨n,fun x y p q i=>g x y p q i (c i)⟩

/-- A finite panel can handle the coordinates that are not yet automatically
    controlled. The panel may depend on accuracy, not on a chosen reading. -/
def TailTight (F G : Bank I) :=
  ∀ k : Int, 0<k → ∃ (S : List I) (n : Nat),
    ∀ x y,LateBank F n x → LateBank G n y → ∀ i, i∉S → Near k (x i) (y i)

private def listed [DecidableEq I] (i : I) : (S : List I) → Decidable (i∈S)
  | [] => .isFalse List.not_mem_nil
  | x::xs =>
    match inferInstanceAs (Decidable (i=x)) with
    | .isTrue e => .isTrue (e.symm ▸ (show x∈x::xs from List.mem_cons_self))
    | .isFalse e =>
      match listed i xs with
      | .isTrue h => .isTrue (List.Mem.tail x h)
      | .isFalse h => .isFalse (fun k=>by
          cases k with
          | head => exact e rfl
          | tail _ r => exact h r)

theorem global_iff_tight [DecidableEq I] :
    Global F G ↔ TailTight F G ∧ (∀ i, Agree (Coord F i) (Coord G i)) := by
  constructor
  · intro h
    constructor
    · intro k hk
      obtain ⟨n,g⟩ := h k hk
      exact ⟨[],n,fun x y p q i _=>g x y p q i⟩
    intro i
    have r : CloseOn [i] F G := by
      intro k hk
      obtain ⟨n,g⟩ := h k hk
      exact ⟨n,fun x y p q j _=>g x y p q j⟩
    exact panel_iff.mp r i (List.mem_cons_self ..)
  · rintro ⟨t,h⟩ k hk
    obtain ⟨S,n,g⟩ := t k hk
    have c : CloseOn S F G := panel_iff.mpr (fun i _=>h i)
    obtain ⟨m,r⟩ := c k hk
    refine ⟨n+m,fun x y p q i=>?_⟩
    cases listed i S with
    | isTrue iS => exact r x y (drop (Nat.le_add_left m n) p) (drop (Nat.le_add_left m n) q) i iS
    | isFalse iS => exact g x y (drop (Nat.le_add_right n m) p) (drop (Nat.le_add_right n m) q) i iS

def lamp : Bank Nat := fun n x=>x=(fun i=>if i=n then atom 1 else atom 0)
def dark : Bank Nat := fun _ x=>x=(fun _=>atom 0)

private theorem no_self {k : Int} (hk : 0<k) (x : Value) :
    ¬RelationalTail.Sep k x x :=
  fun h=>noLt (refl _) (RelationalTail.pos hk h)

theorem lamps_coordinate (i : Nat) : Agree (Coord lamp i) (Coord dark i) := by
  constructor <;> intro k hk
  · refine ⟨i+1,?_⟩
    rintro _ _ ⟨n,h,x,ex,rfl⟩ ⟨m,q,y,ey,rfl⟩ bad
    change x=(fun j=>if j=n then atom 1 else atom 0) at ex
    change y=(fun _=>atom 0) at ey
    have p : x i=atom 0 := (congrArg (fun k : Nat→Value=>k i) ex).trans (if_neg (Nat.ne_of_lt h))
    have r : y i=atom 0 := congrArg (fun k : Nat→Value=>k i) ey
    rw [p,r] at bad
    exact no_self hk _ bad
  · refine ⟨i+1,?_⟩
    rintro _ _ ⟨m,q,y,ey,rfl⟩ ⟨n,h,x,ex,rfl⟩ bad
    change x=(fun j=>if j=n then atom 1 else atom 0) at ex
    change y=(fun _=>atom 0) at ey
    have p : x i=atom 0 := (congrArg (fun k : Nat→Value=>k i) ex).trans (if_neg (Nat.ne_of_lt h))
    have r : y i=atom 0 := congrArg (fun k : Nat→Value=>k i) ey
    rw [p,r] at bad
    exact no_self hk _ bad

theorem finite_lamps (S : List Nat) : CloseOn S lamp dark :=
  panel_iff.mpr (fun i _=>lamps_coordinate i)

/-- A moving lit coordinate defeats every common global cutoff, although
    every individual coordinate and every finite panel becomes dark. -/
theorem no_global_lamps : ¬Global lamp dark := by
  intro h
  obtain ⟨n,d⟩ := h 1 (positive 0)
  let u : Nat→Value := fun j=>if j=n then atom 1 else atom 0
  let v : Nat→Value := fun _=>atom 0
  have t := d u v ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ n
  have a : u n=atom 1 := if_pos rfl
  have b : v n=atom 0 := rfl
  have pos : RelationalTail.Sep 1 (atom 0) (atom 1) := by
    change (1:Int)≤1
    exact refl _
  exact t.2 (a.symm ▸ b.symm ▸ pos)

#print axioms panel_iff
#print axioms cofinal_iff
#print axioms witnessed_tests
#print axioms census
#print axioms finite_lamps
#print axioms no_global_lamps
#print axioms global_iff_tight
end FinitePanelReadout1040
