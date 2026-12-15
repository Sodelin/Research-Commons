import PowerAugRank
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse
variable {n : Nat}

/-- A canonical-order trace has a cache for each nonempty suffix. The
    empty suffix is fixed, not transmitted. -/
def receipt : List (Claim n) → List Store
  | [] => []
  | x::ts => build (x::ts)::receipt ts

def baseOrHead (n : Nat) : List Store → Store
  | [] => [(blank n,some [])]
  | a::_ => a

/-- Stream-check a submitted layer against its expected keys; no second
    table of computed answers is built. -/
def scan (old : Store) (x : Claim n) : List Line → Store → Bool
  | [],[] => true
  | t::ts,(u,v)::rest =>
    sameLine t u && decide (v=bestBranch (fetch old t) (fetch old (plus (pack x) t))) &&
      scan old x ts rest
  | _,_ => false

def replay : List (Claim n) → List Store → Bool
  | [],[] => true
  | x::ts,c::cs =>
    let old := baseOrHead n cs
    replay ts cs && scan old x (grow (pack x) (old.map Prod.fst)) c
  | _,_ => false

private theorem both (i j : Bool) : (i && j)=true ↔ i=true ∧ j=true := by
  cases i <;> cases j <;> constructor <;> intro h <;>
    first | exact ⟨rfl,rfl⟩ | rfl | contradiction | cases h; contradiction

private theorem same (x y : Line) : sameLine x y=true ↔ x=y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      apply (both ..).trans
      constructor
      · rintro ⟨p,q⟩
        have e := of_decide_eq_true p
        have u := of_decide_eq_true q
        dsimp only at e u
        rw [e,u]
      intro e
      cases e
      exact ⟨decide_eq_true rfl,decide_eq_true rfl⟩

theorem scan_exact (old : Store) (x : Claim n) (ks : List Line) (c : Store) :
    scan old x ks c=true ↔ c=stamp ks (updateS (fetch old) x) := by
  induction ks generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨fun _=>rfl,fun _=>rfl⟩
    | cons _ _ => exact ⟨fun h=>(nomatch h),fun h=>nomatch h⟩
  | cons t ks ih =>
    cases c with
    | nil => exact ⟨fun h=>(nomatch h),fun h=>nomatch h⟩
    | cons e rest =>
      obtain ⟨u,v⟩ := e
      rw [scan]
      apply (both ..).trans
      constructor
      · rintro ⟨p,q⟩
        obtain ⟨a,b⟩ := (both ..).mp p
        rw [←(same ..).mp a,of_decide_eq_true b,(ih rest).mp q]
        rfl
      intro h
      obtain ⟨a,b⟩ := List.cons.inj h
      obtain ⟨l,r⟩ := Prod.mk.inj a
      exact ⟨(both ..).mpr ⟨(same ..).mpr l.symm,decide_eq_true r⟩,(ih rest).mpr b⟩

private theorem head_ok (ts : List (Claim n)) : baseOrHead n (receipt ts)=build ts := by
  cases ts <;> rfl

theorem replay_exact (ts : List (Claim n)) (cs : List Store) :
    replay ts cs=true ↔ cs=receipt ts := by
  induction ts generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨fun _=>rfl,fun _=>rfl⟩
    | cons _ _ => exact ⟨fun h=>(nomatch h),fun h=>nomatch h⟩
  | cons x xs ih =>
    cases cs with
    | nil => exact ⟨fun h=>(nomatch h),fun h=>nomatch h⟩
    | cons c cs =>
      rw [replay]
      apply (both ..).trans
      constructor
      · rintro ⟨p,q⟩
        have l := (ih cs).mp p
        subst cs
        rw [head_ok] at q
        rw [(scan_exact ..).mp q]
        rfl
      intro h
      obtain ⟨a,b⟩ := List.cons.inj h
      refine ⟨(ih cs).mpr b,?_⟩
      rw [b,head_ok]
      exact (scan_exact ..).mpr a

theorem replay_result (ts : List (Claim n)) (cs : List Store) (h : replay ts cs=true) (t : Line) :
    fetch (baseOrHead n cs) t=lookupS ts t := by
  rw [(replay_exact ..).mp h,head_ok,build_exact]

def entries : List Store → Nat
  | [] => 0
  | c::cs => c.length+entries cs

def price : List (Claim n) → Nat
  | [] => 0
  | x::xs => 2^augRank (x::xs)+price xs

theorem replay_entries (ts : List (Claim n)) (cs : List Store) (h : replay ts cs=true) :
    entries cs=price ts := by
  rw [(replay_exact ..).mp h]
  clear h cs
  induction ts with
  | nil => rfl
  | cons x xs ih => rw [receipt,entries,rank_size,price,ih]

private theorem growRank (x : Claim n) (ts : List (Claim n)) : augRank ts≤augRank (x::ts) := by
  rw [augRank]
  split
  · exact Nat.le_succ _
  exact Nat.le_refl _

/-- Bound on transmitted table entries, not bits, search time, or lookup cost. -/
theorem replay_cap (ts : List (Claim n)) (cs : List Store) (h : replay ts cs=true) :
    entries cs≤ts.length*2^augRank ts := by
  rw [replay_entries ts cs h]
  clear h cs
  induction ts with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [price,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add_right (Nat.le_trans ih (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<2) (growRank x xs)))) _

#print axioms scan_exact
#print axioms replay_exact
#print axioms replay_result
#print axioms replay_entries
#print axioms replay_cap
#eval replay [ab,ac,bc] (receipt [ab,ac,bc])
#eval entries (receipt [ab,ac,bc])
#eval entries (receipt [ab,ab,ab,ab,ab])
#eval replay [ab,ac,bc] (receipt [ab,ac,ab])
#eval replay [ab,ac,bc] ([]::receipt [ac,bc])
#eval replay [ab] (receipt [ab,ab])
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse

