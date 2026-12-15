import PowerSyndrome
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)}

/-- Exhaustive reference search, not a polynomial running-time claim. -/
inductive Cheapest (P : List Bool → Prop) : Type where
  | absent (no : ∀ bs,¬P bs)
  | found (bs : List Bool) (ok : P bs) (low : ∀ cs,P cs → weight bs≤weight cs)

private def chooseMin {P Q : List Bool → Prop} (a : Cheapest P) (b : Cheapest Q) :
    Cheapest (fun bs=>P bs ∨ Q bs) :=
  match a,b with
  | .absent x,.absent y => .absent (fun u h=>h.elim (x u) (y u))
  | .found u v l,.absent y =>
    .found u (.inl v) (fun t h=>h.elim (l t) (fun e=>False.elim (y t e)))
  | .absent x,.found u v l =>
    .found u (.inr v) (fun t h=>h.elim (fun e=>False.elim (x t e)) (l t))
  | .found u v l,.found w z m =>
    if e : weight u≤weight w then
      .found u (.inl v) (fun t h=>h.elim (l t) (fun p=>Nat.le_trans e (m t p)))
    else
      .found w (.inr z) (fun t h=>h.elim
        (fun p=>Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge e)) (l t p)) (m t))

private def prepend {P : List Bool → Prop} (x : Bool) (a : Cheapest P) :
    Cheapest (fun bs=>∃ cs,bs=x::cs ∧ P cs) :=
  match a with
  | .absent no => .absent (by rintro _ ⟨cs,_,h⟩;exact no cs h)
  | .found u v l =>
    .found (x::u) ⟨u,rfl,v⟩ (by
      rintro _ ⟨cs,rfl,h⟩
      cases x with
      | false => exact l cs h
      | true => exact Nat.succ_le_succ (l cs h))

private def transport {P Q : List Bool → Prop} (eq : ∀ bs,P bs ↔ Q bs) (a : Cheapest P) :
    Cheapest Q :=
  match a with
  | .absent no => .absent (fun u h=>no u ((eq u).mpr h))
  | .found u v l => .found u ((eq u).mp v) (fun t h=>l t ((eq t).mpr h))

def Accepted (ts : List (Claim n)) (test : Line → Bool) (bs : List Bool) :=
  bs.length=ts.length ∧ test (syndrome ts bs)=true

def cheapestMask : (ts : List (Claim n)) → (test : Line → Bool) → Cheapest (Accepted ts test)
  | [],test =>
    if e : test (blank n)=true then
      .found [] ⟨rfl,e⟩ (fun _ _=>Nat.zero_le _)
    else .absent (by
      intro bs h
      cases bs with
      | nil => exact e h.2
      | cons _ _ => exact Nat.noConfusion h.1)
  | x::xs,test =>
    let a := prepend false (cheapestMask xs test)
    let b := prepend true (cheapestMask xs (fun y=>test (plus (pack x) y)))
    transport (Q:=Accepted (x::xs) test) (by
      intro bs
      constructor
      · rintro (⟨cs,rfl,h⟩|⟨cs,rfl,h⟩) <;> exact ⟨congrArg Nat.succ h.1,h.2⟩
      intro h
      cases bs with
      | nil => exact Nat.noConfusion h.1
      | cons c cs =>
        cases c with
        | false => exact .inl ⟨cs,rfl,Nat.succ.inj h.1,h.2⟩
        | true => exact .inr ⟨cs,rfl,Nat.succ.inj h.1,h.2⟩) (chooseMin a b)

def Cheapest.result {P : List Bool → Prop} : Cheapest P → Option (List Bool)
  | .absent _ => none
  | .found bs _ _ => some bs

theorem Cheapest.spec {P : List Bool → Prop} (r : Cheapest P) :
    (r.result=none ↔ ∀ bs,¬P bs) ∧
    (∀ bs,r.result=some bs → P bs ∧ ∀ cs,P cs → weight bs≤weight cs) := by
  cases r with
  | absent no => exact ⟨⟨fun _=>no,fun _=>rfl⟩,fun _ e=>nomatch e⟩
  | found bs v l =>
    refine ⟨⟨fun e=>(nomatch e),fun h=>False.elim (h bs v)⟩,?_⟩
    intro cs e
    cases Option.some.inj e
    exact ⟨v,l⟩

private theorem same (x y : Line) : sameLine x y=true ↔ x=y := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      change (decide (a=c) && decide (b=d))=true ↔ _
      constructor
      · intro h
        have both (i j : Bool) (t : (i && j)=true) : i=true ∧ j=true := by
          cases i <;> cases j <;> first | exact ⟨rfl,rfl⟩ | contradiction
        obtain ⟨p,q⟩ := both _ _ h
        rw [of_decide_eq_true p,of_decide_eq_true q]
      intro e
      cases e
      rw [decide_eq_true rfl,decide_eq_true rfl]
      rfl

def lookupS (ts : List (Claim n)) (t : Line) :=
  (cheapestMask ts (fun x=>sameLine x t)).result

theorem lookup_spec (ts : List (Claim n)) (t : Line) :
    (lookupS ts t=none ↔ ∀ bs,bs.length=ts.length → syndrome ts bs≠t) ∧
    (∀ bs,lookupS ts t=some bs → bs.length=ts.length ∧ syndrome ts bs=t ∧
      ∀ cs,cs.length=ts.length → syndrome ts cs=t → weight bs≤weight cs) := by
  have s := (cheapestMask ts (fun x=>sameLine x t)).spec
  refine ⟨⟨fun e bs l h=>s.1.mp e bs ⟨l,(same ..).mpr h⟩,
    fun no=>s.1.mpr (fun bs h=>no bs h.1 ((same ..).mp h.2))⟩,?_⟩
  intro bs e
  obtain ⟨p,l⟩ := s.2 bs e
  exact ⟨p.1,(same ..).mp p.2,fun cs h q=>l cs ⟨h,(same ..).mpr q⟩⟩

private theorem cheaper (bs : List Bool) (l : bs.length=ts.length) :
    ∃ cs,lookupS ts (syndrome ts bs)=some cs ∧ weight cs≤weight bs := by
  have s := lookup_spec ts (syndrome ts bs)
  cases e : lookupS ts (syndrome ts bs) with
  | none => exact False.elim (s.1.mp e bs l rfl)
  | some cs => exact ⟨cs,rfl,(s.2 cs e).2.2 bs l rfl⟩

/-- One cheapest representative per local syndrome suffices at all budgets. -/
theorem lookup_budget (ts rs : List (Claim n)) (k : Nat) :
    MaskBudget (ts++rs) k ↔ ∃ x y bs cs,Conflict x y ∧ lookupS ts x=some bs ∧
      lookupS rs y=some cs ∧ weight bs+weight cs≤k := by
  apply (syndrome_budget ts rs k).trans
  constructor
  · rintro ⟨bs,cs,l,r,w,h⟩
    obtain ⟨as',p,u⟩ := cheaper bs l
    obtain ⟨ds,q,v⟩ := cheaper cs r
    exact ⟨_,_,as',ds,h,p,q,Nat.le_trans (Nat.add_le_add u v) w⟩
  rintro ⟨x,y,bs,cs,h,p,q,w⟩
  obtain ⟨l,e,_⟩ := (lookup_spec ts x).2 bs p
  obtain ⟨r,t,_⟩ := (lookup_spec rs y).2 cs q
  refine ⟨bs,cs,l,r,w,?_⟩
  rw [e,t]
  exact h

#print axioms cheapestMask
#print axioms Cheapest.spec
#print axioms lookup_spec
#print axioms lookup_budget
#eval lookupS [ab,ac,ab,ac] (syndrome [bc] [true])
#eval lookupS [ab,ac,ab,ac] (syndrome [ab,ac] [true,true])
#eval lookupS [ab,ac,ab,ac] (blank 3)
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

