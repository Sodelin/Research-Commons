import PowerSaturation
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
variable {n m d b : Nat}

def seen (i : Fin n) : List (Fin n) → Bool
  | [] => false
  | j::xs => if i=j then true else seen i xs

def retain : List (Fin n) → List (Fin n)
  | [] => []
  | j::xs => if seen j xs then retain xs else j::retain xs

def repeats : List (Fin n) → Nat
  | [] => 0
  | j::xs => if seen j xs then repeats xs + 1 else repeats xs

theorem seen_ok (i : Fin n) (q : List (Fin n)) : seen i q=true ↔ i∈q := by
  induction q with
  | nil => exact ⟨(fun t=>nomatch t),(fun t=>nomatch t)⟩
  | cons a q ih =>
    rw [seen]
    split
    next e => subst i;exact ⟨fun _=>.head _,fun _=>rfl⟩
    next e =>
      apply ih.trans
      constructor
      · exact fun t=>.tail _ t
      intro t
      cases t with
      | head => contradiction
      | tail _ h => exact h

theorem inventory (q : List (Fin n)) :
    (retain q).Nodup ∧ (∀ i,i∈retain q ↔ i∈q) ∧
    (retain q).length + repeats q = q.length ∧ (repeats q=0 → q.Nodup) := by
  induction q with
  | nil => exact ⟨.nil,fun _=>Iff.rfl,rfl,fun _=>.nil⟩
  | cons a q ih =>
    obtain ⟨u,v,t,y⟩ := ih
    rw [retain,repeats,List.length_cons]
    by_cases e : seen a q=true
    · rw [if_pos e,if_pos e]
      refine ⟨u,?_,congrArg Nat.succ t,fun h=>nomatch h⟩
      intro i
      apply (v i).trans
      constructor
      · exact fun h=>.tail _ h
      intro h
      cases h with
      | head => exact (seen_ok ..).mp e
      | tail _ h => exact h
    · rw [if_neg e,if_neg e]
      have l : ¬a∈q := fun h=>e ((seen_ok ..).mpr h)
      refine ⟨.cons ?_ u,?_,?_,fun z=>.cons ?_ (y z)⟩
      · intro i h eq;subst i;exact l ((v _).mp h)
      · intro i
        constructor
        · intro h
          cases h with
          | head => exact .head _
          | tail _ g => exact .tail _ ((v _).mp g)
        intro h
        cases h with
        | head => exact .head _
        | tail _ g => exact .tail _ ((v _).mpr g)
      · rw [List.length_cons,Nat.succ_add,t]
      intro i h eq;subst i;exact l h

/-- Missing internal nodes, summed independently over early terminal branches. -/
def holes : Nat → Policy n → Nat
  | d,.stop _ => cap d
  | 0,.ask _ _ _ => 0
  | d+1,.ask _ a b => holes d a + holes d b

private theorem regroup (x y a b : Nat) : (x+y+1)+(a+b)=(x+a)+(y+b)+1 := by
  rw [Nat.succ_add,Nat.add_assoc x y,Nat.add_comm y (a+b),Nat.add_assoc a b y,
    Nat.add_comm b y,Nat.add_assoc x a]

theorem occupancy (p : Policy n) (h : height p≤d) :
    (span p).length + holes d p=cap d := by
  induction p generalizing d with
  | stop x => cases d <;> exact Nat.zero_add _
  | ask i a b x y =>
    cases d with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ d =>
      rw [height] at h
      have l := Nat.le_of_succ_le_succ h
      rw [span,List.length_cons,appended,holes,regroup,x (Nat.le_trans (both ..).1 l),
        y (Nat.le_trans (both ..).2 l),cap,Nat.succ_add]
#print axioms inventory
#print axioms occupancy


def surplus (b : Nat) (p : Policy n) := (retain (span p)).length-b

theorem deficit {xs : List (Row n)} (p : Policy n) (h : height p≤d)
    (ok : FitsList m xs p) (low : Floor m xs b) :
    b≤(retain (span p)).length ∧
    b + surplus b p + repeats (span p) + holes d p = cap d ∧
    (surplus b p=0 → ∀ i,i∈span p → LocalPair m xs (span p) i) := by
  obtain ⟨_,same,e,_⟩ := inventory (span p)
  have l : b≤(retain (span p)).length := by
    apply low
    apply (fixed_iff ..).mpr
    refine ⟨_,Nat.le_refl _,?_⟩
    intro f x g y opp
    obtain ⟨i,a,s⟩ := (flatten p).2 f g (by rw [ok _ x,ok _ y];exact opp)
    exact ⟨i,(same i).mpr a,s⟩
  have t : b+surplus b p=(retain (span p)).length := by
    unfold surplus
    rw [Nat.add_comm,diff_plus l]
  refine ⟨l,by rw [t,e,occupancy _ h],?_⟩
  intro z i r
  rw [z,Nat.add_zero] at t
  rw [t] at low
  obtain ⟨f,x,g,y,o,v⟩ := essential _ low i ((same i).mpr r)
  exact ⟨f,x,g,y,o,fun j s=>v j ((same j).mpr s)⟩

theorem noHoles (p : Policy n) (h : height p≤d) (eq : holes d p=0) : Perfect d p := by
  have t := occupancy p h
  rw [eq,Nat.add_zero] at t
  exact full_shape p h (Nat.le_of_eq t.symm)

inductive Pruned : Nat → Policy n → Prop where
  | bottom (b) : Pruned 1 (.stop b)
  | left {k i a b} : Pruned k a → Perfect k b → Pruned (k+1) (.ask i a b)
  | right {k i a b} : Perfect k a → Pruned k b → Pruned (k+1) (.ask i a b)

private theorem oneSplit {x y : Nat} (h : x+y=1) : x=1 ∧ y=0 ∨ x=0 ∧ y=1 := by
  cases y with
  | zero => exact Or.inl ⟨h,rfl⟩
  | succ y =>
    have t : x+y=0 := Nat.succ.inj h
    exact Or.inr ⟨Nat.le_zero.mp (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq t)),
      congrArg Nat.succ (Nat.le_zero.mp (Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq t)))⟩

theorem oneHole (p : Policy n) (h : height p≤d) (eq : holes d p=1) : Pruned d p := by
  induction p generalizing d with
  | stop x =>
    cases d with
    | zero => contradiction
    | succ d =>
      cases d with
      | zero => exact .bottom _
      | succ d =>
        change cap (d+1)+(1:Nat)+cap (d+1)=1 at eq
        have g : 0<cap (d+1) := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right ..)
        exact (Nat.not_succ_le_self _ (Nat.le_trans (Nat.succ_le_succ g)
          (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq eq)))).elim
  | ask i a b x y =>
    cases d with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ d =>
      rw [height] at h
      have l := Nat.le_trans (both ..).1 (Nat.le_of_succ_le_succ h)
      have r := Nat.le_trans (both ..).2 (Nat.le_of_succ_le_succ h)
      rw [holes] at eq
      rcases oneSplit eq with ⟨u,v⟩|⟨u,v⟩
      · exact .left (x l u) (noHoles _ r v)
      exact .right (noHoles _ l u) (y r v)
#print axioms deficit
#print axioms noHoles
#print axioms oneHole

private theorem dropCommon (u v w : Nat) (eq : u+v=u+w) : v=w := by
  induction u with
  | zero => rw [Nat.zero_add,Nat.zero_add] at eq; exact eq
  | succ u ih =>
    rw [Nat.succ_add,Nat.succ_add] at eq
    exact ih (Nat.succ.inj eq)

/-- If b is the exact fixed optimum, the third branch is an excess *cardinality*,
not a claim that some individually removable address is in the span. -/
theorem oneBelow {xs : List (Row n)} (p : Policy n) (h : height p≤d)
    (ok : FitsList m xs p) (low : Floor m xs b) (near : b+1=cap d) :
    (Pruned d p ∧ (span p).Nodup ∧ surplus b p=0) ∨
    (Perfect d p ∧ repeats (span p)=1 ∧ surplus b p=0) ∨
    (Perfect d p ∧ (span p).Nodup ∧ surplus b p=1) := by
  have t := (deficit p h ok low).2.1
  rw [←near,Nat.add_assoc b,Nat.add_assoc b] at t
  have e := dropCommon b _ _ t
  have clean := (inventory (span p)).2.2.2
  rcases oneSplit e with ⟨s,z⟩|⟨s,z⟩
  · have full := noHoles p h z
    rcases oneSplit s with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inr (Or.inr ⟨full,clean y,x⟩)
    exact Or.inr (Or.inl ⟨full,y,x⟩)
  have a := Nat.le_zero.mp (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq s))
  have c := Nat.le_zero.mp (Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq s))
  exact Or.inl ⟨oneHole p h z,clean c,a⟩
#print axioms oneBelow
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
