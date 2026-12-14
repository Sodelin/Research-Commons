import TurnCap
set_option autoImplicit false
namespace TurnFlux.NoLoss
open SignedOrderCore PairArithmetic
open CircleChart (Vertex UnitVertex)
open Sharp (HardPath)
open RealTurn (Circle)
variable {n i j l d r m t : Nat} {F : Nat → Vertex} {k : Int} {X : Vertices}

private theorem stepEq (f : HardPath n k F m i j) (v : m=Nat.succ r) :
    ∃ l, i≤n ∧ hit k (F i) (F l) ∧ HardPath n k F r l j := by
  cases f with
  | nil _ => contradiction
  | cons u a g =>
    cases Nat.succ.inj v
    exact ⟨_,u,a,g⟩

private theorem step (f : HardPath n k F (Nat.succ r) i j) :
    ∃ l, i≤n ∧ hit k (F i) (F l) ∧ HardPath n k F r l j := stepEq f rfl

private theorem start (f : HardPath n k F r i j) : i≤n := by cases f <;> assumption

private theorem snoc (f : HardPath n k F r i j) (e : hit k (F j) (F l)) (u : l≤n) :
    HardPath n k F (r+1) i l := by
  induction f with
  | nil v => exact .cons v e (.nil u)
  | cons b h _ ih => exact .cons b h (ih e)

private theorem panel3 (u : i≤n) (v : j≤n) (w : l≤n)
    (p : hit k (F i) (F j)) (q : hit k (F j) (F l)) (r : hit k (F l) (F i)) :
    (panel n k F).isSome=true := by
  apply hunt_all u v w u
  apply covers_iff.mpr
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,r⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩

private theorem panel4 (u : i≤n) (v : j≤n) (w : l≤n) (z : d≤n)
    (p : hit k (F i) (F j)) (q : hit k (F j) (F l)) (r : hit k (F l) (F d))
    (s : hit k (F d) (F i)) : (panel n k F).isSome=true := by
  apply hunt_all u v w z
  apply covers_iff.mpr
  intro m e
  rcases up_to_3 e with rfl|rfl|rfl|rfl
  · exact ⟨3,by decide,s⟩
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,q⟩
  exact ⟨2,by decide,r⟩


private theorem long (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 2≤k)
    (a : i≤n) (b : j≤n) (p : l≤n) (q : d≤n)
    (e : hit k (F i) (F j)) (f : hit k (F j) (F l))
    (g : hit k (F l) (F d)) (h : hit k (F d) (F t))
    (w : HardPath n k F (r+1) t i)
    (ih : ∀ s, s<r+4 → ∀ z, HardPath n k F (s+1) z z → (panel n k F).isSome=true) :
    (panel n k F).isSome=true := by
  have y := start w
  cases u : (panel n k F).isSome with
  | true => rfl
  | false =>
    have no {s z : Nat} (v : s<r+4) (x : HardPath n k F (s+1) z z) : False := by
      have t := ih s v z x
      rw [u] at t
      contradiction
    have high : r+3<r+4 := Nat.lt_succ_self _
    have low : r+2<r+4 := Nat.lt_succ_of_le (Nat.le_succ _)
    have two : 2<r+4 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
    have three : 3<r+4 := Nat.le_add_left 4 r
    have x := snoc w e b
    have z := snoc x f p
    have ac : ¬good k (F i) (F l) := by
      rintro (s|s)
      · exact no high (.cons a s (.cons p g (.cons q h w)))
      exact no two (.cons p s (.cons a e (.cons b f (.nil p))))
    have bd : ¬good k (F j) (F d) := by
      rintro (s|s)
      · exact no high (.cons b s (.cons q h x))
      exact no two (.cons q s (.cons b f (.cons p g (.nil q))))
    have ce : ¬good k (F l) (F t) := by
      rintro (s|s)
      · exact no high (.cons p s z)
      exact no two (.cons y s (.cons p g (.cons q h (.nil y))))
    have da : ¬good k (F d) (F i) := by
      rintro (s|s)
      · exact no three (.cons q s (.cons a e (.cons b f (.cons p g (.nil q)))))
      exact no low (.cons a s (.cons q h w))
    have eb : ¬good k (F t) (F j) := by
      rintro (s|s)
      · exact no three (.cons y s (.cons b f (.cons p g (.cons q h (.nil y)))))
      exact no low (.cons b s x)
    apply False.elim
    cases r with
    | zero =>
      obtain ⟨_,_,last,v⟩ := step w
      cases v
      exact Cap.noPentagon (c _ a) (c _ b) (c _ p) (c _ q) (c _ y) hk
        (.inl e) (.inl f) (.inl g) (.inl h) (.inl last) ac bd ce da eb
    | succ r =>
      have ae : ¬good k (F i) (F t) := by
        rintro (s|s)
        · exact no (s:=r+2) (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ _))) (.cons a s w)
        have four : 4<r+1+4 := Nat.le_add_left 5 r
        exact no four (.cons y s (.cons a e (.cons b f (.cons p g (.cons q h (.nil y))))))
      exact Cap.noSquare (c _ a) (c _ b) (c _ q) (c _ y) hk (.inl e) (.inl h)
        (fun v => da (v.elim Or.inr Or.inl)) ae bd (fun v => eb (v.elim Or.inr Or.inl))

theorem compress (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 2≤k)
    (m : Nat) (i : Nat) (w : HardPath n k F (m+1) i i) : (panel n k F).isSome=true := by
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    obtain ⟨j,a,e,t⟩ := step w
    cases m with
    | zero =>
      cases t
      exact panel3 a a a e e e
    | succ m =>
      obtain ⟨l,b,f,t⟩ := step t
      cases m with
      | zero =>
        cases t
        exact panel4 a b a b e f e f
      | succ m =>
        obtain ⟨d,p,g,t⟩ := step t
        cases m with
        | zero =>
          cases t
          exact panel3 a b p e f g
        | succ m =>
          obtain ⟨z,q,h,t⟩ := step t
          cases m with
          | zero =>
            cases t
            exact panel4 a b p q e f g h
          | succ r => exact long c hk a b p q e f g h t ih

theorem panel_same (c : ∀ i, i≤n → UnitVertex (F i)) (hk : 2≤k)
    (h : covers n k F=true) : (panel n k F).isSome=true := by
  obtain ⟨d,i,e⟩ := Sharp.tightLoop (covers_iff.mp h)
  exact compress c hk d i e

theorem framed_same (c : ∀ i, i≤n → Circle (X i)) (hk : 2≤k)
    (f : Frame n X k F) (h : covers n k F=true) :
    ∃ p, panel n k F=some p ∧ Cert n X p := by
  have t := panel_same (fun i b => (f i b).1) hk h
  cases g : panel n k F with
  | none => rw [g] at t; contradiction
  | some p => exact ⟨p,rfl,panel_ok c (tri (positive 1) hk) f g⟩

#print axioms step
#print axioms start
#print axioms long
#print axioms snoc
#print axioms compress
#print axioms panel_same
#print axioms framed_same
end TurnFlux.NoLoss
