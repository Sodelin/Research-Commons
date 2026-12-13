import Init
namespace MeshReplay

-- The token order of Wire's five scalar fields is N E-num E-den Rect2 Def.
-- widths is the remaining list.  No claimed decision is transmitted.
structure Wire where
  denominator : Nat
  toleranceNum : Nat
  toleranceDen : Nat
  leftArea2 : Nat
  totalDefect : Nat
  widths : List Nat
  deriving Repr

structure Cursor where
  x : Nat
  rect2 : Nat
  defect : Nat
  deriving Repr

def step (s : Cursor) (w : Nat) : Cursor :=
  ⟨s.x+w, s.rect2+2*s.x*w, s.defect+w*w⟩

def start : Cursor := ⟨0,0,0⟩

def run (ws : List Nat) : Cursor := ws.foldl step start

-- Non-streaming mathematics, independent of the validator's state.
def lengthOf : List Nat → Nat
  | [] => 0
  | w::ws => w+lengthOf ws

def rectangle : Nat → List Nat → Nat
  | _, [] => 0
  | x, w::ws => 2*x*w+rectangle (x+w) ws

def squareSum : List Nat → Nat
  | [] => 0
  | w::ws => w*w+squareSum ws

theorem fold_inv (s : Cursor) (ws : List Nat) :
    ws.foldl step s =
      ⟨s.x+lengthOf ws,s.rect2+rectangle s.x ws,s.defect+squareSum ws⟩ := by
  induction ws generalizing s with
  | nil => simp [lengthOf,rectangle,squareSum]
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    simp [step,lengthOf,rectangle,squareSum,Nat.add_assoc]

theorem run_spec (ws : List Nat) :
    run ws = ⟨lengthOf ws,rectangle 0 ws,squareSum ws⟩ := by
  unfold run
  rw [fold_inv]
  simp [start]

theorem square_inv (x : Nat) (ws : List Nat) :
    (x+lengthOf ws)*(x+lengthOf ws) =
      x*x + rectangle x ws + squareSum ws := by
  induction ws generalizing x with
  | nil => simp [lengthOf,rectangle,squareSum]
  | cons w ws ih =>
    simp only [lengthOf,rectangle,squareSum]
    rw [←Nat.add_assoc, ih]
    rw [Nat.add_mul, Nat.mul_add x, Nat.mul_add w, Nat.two_mul, Nat.add_mul]
    rw [Nat.mul_comm w x]
    omega

def positiveWidths (ws : List Nat) : Bool :=
  ws.all (fun w => decide (0<w))

theorem positive_widths_iff (ws : List Nat) :
    positiveWidths ws=true ↔ ∀ w∈ws, 0<w := by
  simp [positiveWidths,List.all_eq_true]

def authenticate (w : Wire) (s : Cursor) : Bool :=
  decide (0<w.denominator) &&
  decide (0<w.toleranceDen) &&
  positiveWidths w.widths &&
  decide (s.x=w.denominator) &&
  decide (s.rect2=w.leftArea2) &&
  decide (s.defect=w.totalDefect)

def Valid (w : Wire) : Prop :=
  0<w.denominator ∧ 0<w.toleranceDen ∧
  (∀ a∈w.widths, 0<a) ∧
  lengthOf w.widths=w.denominator ∧
  rectangle 0 w.widths=w.leftArea2 ∧ squareSum w.widths=w.totalDefect

def Pass (w : Wire) : Prop :=
  squareSum w.widths*w.toleranceDen ≤ w.toleranceNum*w.denominator*w.denominator

def replay (w : Wire) : Option Bool :=
  let s:=run w.widths
  if authenticate w s then
    some (decide (s.defect*w.toleranceDen ≤ w.toleranceNum*w.denominator*w.denominator))
  else none

theorem authenticate_iff (w : Wire) :
    authenticate w (run w.widths)=true ↔ Valid w := by
  unfold authenticate Valid
  rw [run_spec]
  simp [Bool.and_eq_true,decide_eq_true_eq,positive_widths_iff,and_assoc]

theorem replay_none_iff (w : Wire) : replay w=none ↔ ¬Valid w := by
  unfold replay
  dsimp only
  by_cases h : authenticate w (run w.widths)=true
  · have hv := (authenticate_iff w).mp h
    simp [h,hv]
  · have hv := mt (authenticate_iff w).mpr h
    simp [h,hv]

theorem replay_positive_iff (w : Wire) :
    replay w=some true ↔ Valid w ∧ Pass w := by
  unfold replay Pass
  dsimp only
  by_cases h : authenticate w (run w.widths)=true
  · have hv := (authenticate_iff w).mp h
    simp only [h,if_true,Option.some.injEq,decide_eq_true_eq]
    rw [run_spec]
    simp [hv]
  · have hv := mt (authenticate_iff w).mpr h
    simp [h,hv]

theorem replay_negative_iff (w : Wire) :
    replay w=some false ↔ Valid w ∧ ¬Pass w := by
  unfold replay Pass
  dsimp only
  by_cases h : authenticate w (run w.widths)=true
  · have hv := (authenticate_iff w).mp h
    simp only [h,if_true,Option.some.injEq,decide_eq_false_iff_not]
    rw [run_spec]
    simp [hv]
  · have hv := mt (authenticate_iff w).mpr h
    simp [h,hv]

theorem wire_area2_exact (w : Wire) (hw : Valid w) :
    w.leftArea2 + w.totalDefect=w.denominator*w.denominator := by
  have t := square_inv 0 w.widths
  rcases hw with ⟨_,_,_,hn,hr,hd⟩
  simpa [hn,hr,hd] using t.symm

theorem valid_area2_le_and_gap (w : Wire) (h : Valid w) :
    w.leftArea2≤w.denominator*w.denominator ∧
      w.denominator*w.denominator-w.leftArea2=w.totalDefect := by
  have he := wire_area2_exact w h
  constructor <;> omega

theorem replay_cleared_gap_iff (w : Wire) :
    replay w=some true ↔
      Valid w ∧
      (w.denominator*w.denominator-w.leftArea2)*w.toleranceDen ≤
        w.toleranceNum*w.denominator*w.denominator := by
  rw [replay_positive_iff]
  constructor <;> rintro ⟨v,p⟩
  · refine ⟨v,?_⟩
    rw [(valid_area2_le_and_gap w v).2,←v.2.2.2.2.2]
    exact p
  · refine ⟨v,?_⟩
    unfold Pass
    rw [v.2.2.2.2.2,←(valid_area2_le_and_gap w v).2]
    exact p

def emit (n enum eden : Nat) (ws : List Nat) : Wire :=
  let s := run ws
  ⟨n,enum,eden,s.rect2,s.defect,ws⟩

theorem emit_replays (n en ed : Nat) (ws : List Nat)
    (hn : 0<n) (he : 0<ed) (hw : ∀ a∈ws, 0<a) (hl : lengthOf ws=n) :
    replay (emit n en ed ws) =
      some (decide (squareSum ws*ed ≤ en*n*n)) := by
  have hv : Valid (emit n en ed ws) := by
    unfold Valid emit
    rw [run_spec]
    exact ⟨hn,he,hw,hl,rfl,rfl⟩
  have ht := (authenticate_iff (emit n en ed ws)).mpr hv
  unfold replay
  simp only
  rw [if_pos ht]
  unfold emit
  rw [run_spec]

def requirePass (w : Wire) : Bool :=
  match replay w with
  | some true => true
  | _ => false

def encodeTokens (w : Wire) : List Nat :=
  w.denominator :: w.toleranceNum :: w.toleranceDen ::
    w.leftArea2 :: w.totalDefect :: w.widths

def decodeTokens : List Nat → Option Wire
  | n :: en :: ed :: r :: d :: ws => some ⟨n,en,ed,r,d,ws⟩
  | _ => none

theorem decode_encode (w : Wire) : decodeTokens (encodeTokens w)=some w := by
  cases w
  rfl

theorem encode_of_decode (xs : List Nat) (w : Wire) (h : decodeTokens xs=some w) :
    encodeTokens w=xs := by
  cases xs with
  | nil => contradiction
  | cons n t =>
    cases t with
    | nil => contradiction
    | cons en t =>
      cases t with
      | nil => contradiction
      | cons ed t =>
        cases t with
        | nil => contradiction
        | cons r t =>
          cases t with
          | nil => contradiction
          | cons d ws =>
            have hw : (⟨n,en,ed,r,d,ws⟩ : Wire)=w := Option.some.inj h
            rw [←hw]
            rfl

def replayTokens (xs : List Nat) : Option Bool := (decodeTokens xs).bind replay

theorem replay_token_roundtrip (w : Wire) : replayTokens (encodeTokens w)=replay w := by
  simp [replayTokens,decode_encode]

theorem replay_tokens_positive_iff (xs : List Nat) :
    replayTokens xs=some true ↔ ∃ w : Wire, encodeTokens w=xs ∧ Valid w ∧ Pass w := by
  constructor
  · intro h
    unfold replayTokens at h
    cases hd : decodeTokens xs with
    | none => simp [hd] at h
    | some w =>
      rw [hd] at h
      exact ⟨w,encode_of_decode xs w hd,(replay_positive_iff w).mp h⟩
  · rintro ⟨w,hm,hv,hp⟩
    rw [←hm,replay_token_roundtrip]
    exact (replay_positive_iff w).mpr ⟨hv,hp⟩

def examplePass : Wire := ⟨6,7,18,22,14,[1,2,3]⟩
def exampleMiss : Wire := ⟨6,1,3,22,14,[1,2,3]⟩
def forgery : Wire := ⟨6,1,3,24,12,[1,2,3]⟩
def zeroWidth : Wire := ⟨6,7,18,22,14,[1,0,2,3]⟩
def zeroTolDen : Wire := ⟨6,7,0,22,14,[1,2,3]⟩

example : replay examplePass=some true := by decide
example : replay exampleMiss=some false := by decide
example : requirePass exampleMiss=false := by decide
example : replay forgery=none := by decide
example : forgery.leftArea2+forgery.totalDefect=forgery.denominator*forgery.denominator := by decide
example : replay zeroWidth=none := by decide
example : replay zeroTolDen=none := by decide

#eval (replay examplePass,replay exampleMiss,replay forgery,replay zeroWidth,replay zeroTolDen)
#print axioms fold_inv
#print axioms run_spec
#print axioms square_inv
#print axioms authenticate_iff
#print axioms replay_none_iff
#print axioms replay_positive_iff
#print axioms replay_negative_iff
#print axioms wire_area2_exact
#print axioms valid_area2_le_and_gap
#print axioms replay_cleared_gap_iff
#print axioms emit_replays
#print axioms decode_encode
#print axioms encode_of_decode
#print axioms replay_token_roundtrip
#print axioms replay_tokens_positive_iff
end MeshReplay
