import PowerLive
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat} {ts rs : List (Claim n)}

/-- One prior assignment and one new contradiction, no supplied cache. -/
def ticket (x : Claim n) (ts : List (Claim n)) (f : Row n) (bs : List Bool) :=
  all ts f && checkMask n ((x::ts).map pack) bs

private theorem both (i j : Bool) : (i && j)=true ↔ i=true ∧ j=true := by
  cases i <;> cases j <;> constructor <;> intro h <;>
    first | exact ⟨rfl,rfl⟩ | rfl | contradiction | cases h; contradiction

theorem ticket_exact (x : Claim n) (b : Binary (x::ts)) (k : Nat) :
    (∃ f bs,ticket x ts f bs=true ∧ weight bs≤k) ↔
      (∃ f,Fits ts f) ∧ OriginalBudget (x::ts) k := by
  constructor
  · rintro ⟨f,bs,p,h⟩
    obtain ⟨a,c⟩ := (both ..).mp p
    exact ⟨⟨f,(all_ok ..).mp a⟩,(support_exact _ b _).mpr ⟨bs,c,h⟩⟩
  rintro ⟨⟨f,r⟩,u⟩
  obtain ⟨bs,c,h⟩ := (support_exact _ b _).mp u
  exact ⟨f,bs,(both ..).mpr ⟨(all_ok ..).mpr r,c⟩,h⟩

/-- No original row may refute two listed assignments. -/
def spare (t : Claim n) : List (Row n) → Bool
  | [] => true
  | f::fs => if answer t f then spare t fs else fs.all (answer t)

def disjointTests (ts : List (Claim n)) (fs : List (Row n)) :=
  ts.all (fun t=>spare t fs)

private theorem each {α : Type} (xs : List α) (p : α → Bool) (e : xs.all p=true) :
    ∀ x,x∈xs → p x=true := by
  induction xs with
  | nil => intro _ h;contradiction
  | cons x xs ih =>
    rw [List.all_cons] at e
    intro z m
    cases m with
    | head => exact ((both ..).mp e).1
    | tail _ h => exact ih ((both ..).mp e).2 _ h

private theorem dropOne (rs : List (Claim n)) (f : Row n) (a : ¬ Fits rs f) :
    ∃ u v t,rs=u++t::v ∧ ¬answer t f=true := by
  induction rs with
  | nil => exact False.elim (a (fun _ h=>nomatch h))
  | cons t rs ih =>
    by_cases e : answer t f=true
    · have q : ¬ Fits rs f := by
        intro z
        apply a
        intro y m
        cases m with
        | head => exact (answer_ok ..).mp e
        | tail _ p => exact z _ p
      obtain ⟨u,v,w,h,d⟩ := ih q
      exact ⟨t::u,v,w,congrArg (List.cons t) h,d⟩
    exact ⟨[],rs,t,rfl,e⟩

private theorem erase (u v : List (Claim n)) (t : Claim n) :
    (u++v).Sublist (u++t::v) ∧ (u++v).length+1=(u++t::v).length ∧
    ∀ f,Holds t f → Fits (u++v) f → Fits (u++t::v) f := by
  induction u with
  | nil =>
    refine ⟨.cons _ (List.Sublist.refl _),rfl,?_⟩
    intro f h p a m
    cases m with
    | head => exact h
    | tail _ q => exact p _ q
  | cons x u ih =>
    refine ⟨.cons₂ _ ih.1,congrArg Nat.succ ih.2.1,?_⟩
    intro f h p a m
    cases m with
    | head => exact p _ (.head _)
    | tail _ q => exact ih.2.2 f h (fun y e=>p y (.tail _ e)) a q

private theorem count (fs : List (Row n))
    (d : ∀ t,t∈rs → spare t fs=true) (h : ∀ f,f∈fs → ¬ Fits rs f) :
    fs.length≤rs.length := by
  induction fs generalizing rs with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    obtain ⟨u,v,t,e,a⟩ := dropOne rs f (h f (.head _))
    subst rs
    obtain ⟨p,l,q⟩ := erase u v t
    have w := d t (List.mem_append_right u (.head v))
    rw [spare,if_neg a] at w
    rw [←l]
    apply Nat.succ_le_succ
    apply ih
    · intro z m
      have r := d z (p.subset m)
      rw [spare] at r
      split at r
      · exact r
      clear ih h d w
      induction fs with
      | nil => rfl
      | cons g gs step =>
        rw [List.all_cons] at r
        obtain ⟨r,s⟩ := (both ..).mp r
        rw [spare,if_pos r]
        exact step s
    intro g m y
    exact h g (.tail _ m) (q g ((answer_ok ..).mp (each _ _ w g m)) y)

theorem dual_lower (fs : List (Row n)) (d : disjointTests ts fs=true)
    (k : Nat) (budget : OriginalBudget ts k) : fs.length≤k := by
  obtain ⟨rs,p,l,h⟩ := budget
  exact Nat.le_trans (count fs (fun t m=>each _ _ d t (p.subset m)) (fun f _=>h f)) l

theorem dual_shortest (x : Claim n) (b : Binary (x::ts))
    (f : Row n) (bs : List Bool) (ok : ticket x ts f bs=true)
    (fs : List (Row n)) (d : disjointTests (x::ts) fs=true) (w : weight bs≤fs.length) :
    Fits ts f ∧ (∀ g,¬Fits (x::ts) g) ∧ Shortest (x::ts) bs ∧ weight bs=fs.length := by
  obtain ⟨a,c⟩ := (both ..).mp ok
  have lower (vs) (h : checkMask n ((x::ts).map pack) vs=true) : fs.length≤weight vs :=
    dual_lower fs d _ ((support_exact _ b _).mpr ⟨vs,h,Nat.le_refl _⟩)
  exact ⟨(all_ok ..).mp a,check_sound _ b _ c,⟨c,fun vs h=>Nat.le_trans w (lower vs h)⟩,
    Nat.le_antisymm w (lower bs c)⟩

#print axioms ticket_exact
#print axioms dual_lower
#print axioms dual_shortest
#eval ticket ac [ab,bc] (fun _=>false) [true,true,true]
#eval ticket (clash 3) [ac,ab,bc] (fun _=>false) [true,false,false,false]
#eval disjointTests [ac,ab,bc] [fun _=>false,fun i=>decide (i.val=0),fun i=>decide (i.val=2)]
#eval disjointTests [ac,ab,bc] [fun _=>false,fun _=>false]
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

