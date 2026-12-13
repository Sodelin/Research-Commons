import Init
namespace DyadicRootReplay

def sq (a : Nat) : Nat := a*a
def cube (a : Nat) : Nat := a*a*a
def den (depth : Nat) : Nat := 2^depth
def target (d : Nat) : Nat := 2*sq d

def GoodAt (d a : Nat) : Prop :=
  sq a ≤ target d ∧ target d < sq (a+1)

def Authentic (depth a : Nat) : Prop := GoodAt (den depth) a

instance (d a : Nat) : Decidable (GoodAt d a) := by unfold GoodAt; infer_instance
instance (depth a : Nat) : Decidable (Authentic depth a) := by unfold Authentic; infer_instance

theorem sq_mono {a b : Nat} (h : a≤b) : sq a≤sq b := Nat.mul_le_mul h h
theorem cube_mono {a b : Nat} (h : a≤b) : cube a≤cube b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

theorem sq_double (a : Nat) : sq (2*a)=4*sq a := by
  unfold sq
  change (2*a)*(2*a)=(2*2)*(a*a)
  ac_rfl

theorem cube_double (a : Nat) : cube (2*a)=8*cube a := by
  unfold cube
  change (2*a)*(2*a)*(2*a)=(2*2*2)*(a*a*a)
  ac_rfl

theorem target_double (d : Nat) : target (2*d)=4*target d := by
  unfold target
  rw [sq_double]
  ac_rfl

theorem den_succ (j : Nat) : den (j+1)=2*den j := by
  unfold den
  rw [Nat.pow_succ]
  exact Nat.mul_comm _ _

def child (d a : Nat) : Nat :=
  if sq (2*a+1)≤target (2*d) then 2*a+1 else 2*a

theorem child_window (d a : Nat) : 2*a≤child d a ∧ child d a+1≤2*(a+1) := by
  unfold child
  constructor <;> split <;> omega

theorem child_good {d a : Nat} (h : GoodAt d a) : GoodAt (2*d) (child d a) := by
  rcases h with ⟨lo,hi⟩
  unfold child
  split
  · rename_i htest
    refine ⟨htest,?_⟩
    have hshift : 2*a+1+1=2*(a+1) := by omega
    rw [hshift,sq_double,target_double]
    exact Nat.mul_lt_mul_of_pos_left hi (by decide)
  · rename_i htest
    refine ⟨?_,by omega⟩
    rw [sq_double,target_double]
    exact Nat.mul_le_mul_left 4 lo

theorem good_unique {d a b : Nat} (ha : GoodAt d a) (hb : GoodAt d b) : a=b := by
  have ab : a≤b := by
    by_cases hba : b<a
    · have h1:=sq_mono (a:=b+1) (b:=a) (by omega)
      have h2:=hb.2
      have h3:=ha.1
      omega
    · omega
  have ba : b≤a := by
    by_cases hab : a<b
    · have h1:=sq_mono (a:=a+1) (b:=b) (by omega)
      have h2:=ha.2
      have h3:=hb.1
      omega
    · omega
  omega

def generate : Nat → Nat
  | 0 => 1
  | depth+1 => child (den depth) (generate depth)

theorem generate_valid (depth : Nat) : Authentic depth (generate depth) := by
  induction depth with
  | zero => decide
  | succ j ih =>
    unfold Authentic at ih ⊢
    rw [den_succ]
    exact child_good ih

theorem accepted_is_generator (j a : Nat) :
    Authentic j a ↔ a=generate j := by
  constructor
  · intro h
    exact good_unique h (generate_valid j)
  · intro h
    rw [h]
    exact generate_valid j

theorem independent_children_nest {j a b : Nat}
    (ha : Authentic j a) (hb : Authentic (j+1) b) :
    2*a≤b ∧ b+1≤2*(a+1) := by
  unfold Authentic at ha hb
  rw [den_succ] at hb
  rw [good_unique hb (child_good ha)]
  exact child_window _ _

def advance (j a : Nat) : Nat → Nat
  | 0 => a
  | r+1 => child (den (j+r)) (advance j a r)

theorem advance_valid (j a r : Nat) (ha : Authentic j a) :
    Authentic (j+r) (advance j a r) := by
  induction r with
  | zero => exact ha
  | succ r ih =>
    unfold Authentic at ih ⊢
    change GoodAt (den ((j+r)+1)) (child (den (j+r)) (advance j a r))
    rw [den_succ]
    exact child_good ih

theorem independent_depths_compose (j a r b : Nat) (ha : Authentic j a)
    (hb : Authentic (j+r) b) : advance j a r=b :=
  good_unique (advance_valid j a r ha) hb

theorem independent_cube_nest {j a b : Nat} (ha : Authentic j a) (hb : Authentic (j+1) b) :
    8*cube a≤cube b ∧ cube (b+1)≤8*cube (a+1) := by
  rcases independent_children_nest ha hb with ⟨hlo,hhi⟩
  constructor
  · rw [←cube_double]
    exact cube_mono hlo
  · rw [←cube_double]
    exact cube_mono hhi

def cubeGap (a : Nat) : Nat := cube (a+1)-cube a

structure Wire where
  depth : Nat
  numerator : Nat
  precision : Nat
  deriving Repr

def encode (w : Wire) : List Nat := [w.depth,w.numerator,w.precision]
def decode : List Nat → Option Wire
  | [j,a,p] => some ⟨j,a,p⟩
  | _ => none

theorem parse_roundtrip (w : Wire) : decode (encode w)=some w := by cases w; rfl

def bracket (w : Wire) : Prop := Authentic w.depth w.numerator

def rootAccurate (w : Wire) : Prop := w.precision≤w.depth

def cubeAccurate (w : Wire) : Prop :=
  cubeGap w.numerator*den w.precision ≤ 3*cube (den w.depth)


theorem den_positive (j : Nat) : 0<den j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [den_succ]
    omega

theorem den_step_strict (j : Nat) : den j<den (j+1) := by
  rw [den_succ]
  have hp := den_positive j
  omega

theorem den_mono {i j : Nat} (h : i≤j) : den i≤den j := by
  induction j generalizing i with
  | zero =>
    have hi : i=0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases hh : i=j+1
    · simp [hh]
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (den_step_strict j))

theorem cube_succ_identity (a : Nat) :
    cube (a+1)=cube a+(sq (a+1)+(a+1)*a+sq a) := by
  simp only [cube,sq,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem cube_gap_identity (a : Nat) : cubeGap a=sq (a+1)+(a+1)*a+sq a := by
  unfold cubeGap
  rw [cube_succ_identity]
  omega

theorem valid_root_upper_twice (j a : Nat) (h : Authentic j a) :
    a+1≤2*den j := by
  by_cases hp : a+1≤2*den j
  · exact hp
  · have hm:=sq_mono (a:=2*den j) (b:=a) (by omega)
    rw [sq_double] at hm
    have hlo : sq a≤2*sq (den j) := h.1
    have hpos : 0<sq (den j) := Nat.mul_pos (den_positive j) (den_positive j)
    omega

theorem authentic_cube_gap_bound (j a : Nat) (h : Authentic j a) :
    cubeGap a≤12*sq (den j) := by
  have h1:=valid_root_upper_twice j a h
  have h0 : a≤2*den j := by omega
  have hp:=sq_mono h1
  have hq:=sq_mono h0
  have hr : (a+1)*a≤sq (2*den j) := Nat.mul_le_mul h1 h0
  rw [sq_double] at hp hq hr
  rw [cube_gap_identity]
  omega

theorem cube_precision_sufficient (w : Wire) (h : bracket w)
    (hp : w.precision+2≤w.depth) : cubeAccurate w := by
  unfold cubeAccurate
  have hg := authentic_cube_gap_bound w.depth w.numerator h
  have hm := den_mono hp
  have hp' : 4*den w.precision≤den w.depth := by
    unfold den at hm ⊢
    rw [Nat.pow_add] at hm
    simpa [Nat.mul_comm] using hm
  have hc := Nat.mul_le_mul_left (3*sq (den w.depth)) hp'
  exact calc
    cubeGap w.numerator*den w.precision ≤ (12*sq (den w.depth))*den w.precision :=
      Nat.mul_le_mul_right _ hg
    _ = (3*sq (den w.depth))*(4*den w.precision) := by
      change ((3*4)*sq (den w.depth))*den w.precision = _
      ac_rfl
    _ ≤ (3*sq (den w.depth))*den w.depth := hc
    _ = 3*cube (den w.depth) := by unfold sq cube; ac_rfl

theorem cube_width_additive (w : Wire) :
    cubeAccurate w ↔ cube (w.numerator+1)*den w.precision ≤
      cube w.numerator*den w.precision+3*cube (den w.depth) := by
  have hmono : cube w.numerator≤cube (w.numerator+1) := cube_mono (by omega)
  have hsum := Nat.sub_add_cancel hmono
  have hcalc : (cubeGap w.numerator+cube w.numerator)*den w.precision =
      cube (w.numerator+1)*den w.precision := by
    unfold cubeGap
    rw [hsum]
  rw [Nat.add_mul] at hcalc
  unfold cubeAccurate
  constructor <;> intro h <;> omega

def replayRoot (w : Wire) : Option Bool :=
  if Authentic w.depth w.numerator then some (decide (w.precision≤w.depth)) else none

def replayCube (w : Wire) : Option Bool :=
  if Authentic w.depth w.numerator then
    some (decide (cubeGap w.numerator*den w.precision≤3*cube (den w.depth))) else none


theorem root_width (w : Wire) :
    rootAccurate w ↔ den w.precision≤den w.depth := by
  constructor
  · exact den_mono
  · intro h
    unfold rootAccurate
    by_cases hc : w.precision≤w.depth
    · exact hc
    · have hm := den_mono (i:=w.depth+1) (j:=w.precision) (by omega)
      have hs := den_step_strict w.depth
      omega

theorem no_bad_endpoint (w : Wire) : replayRoot w=none ↔ ¬bracket w := by
  unfold replayRoot bracket
  split <;> simp_all

theorem no_bad_cube (w : Wire) : replayCube w=none ↔ ¬bracket w := by
  unfold replayCube bracket
  split <;> simp_all

theorem root_accurate (w : Wire) : replayRoot w=some true ↔ bracket w ∧ rootAccurate w := by
  unfold replayRoot bracket rootAccurate
  split <;> simp_all

theorem root_coarse (w : Wire) : replayRoot w=some false ↔ bracket w ∧ ¬rootAccurate w := by
  unfold replayRoot bracket rootAccurate
  split <;> simp_all

theorem cube_accurate (w : Wire) : replayCube w=some true ↔ bracket w ∧ cubeAccurate w := by
  unfold replayCube bracket cubeAccurate
  split <;> simp_all

theorem cube_coarse (w : Wire) : replayCube w=some false ↔ bracket w ∧ ¬cubeAccurate w := by
  unfold replayCube bracket cubeAccurate
  split <;> simp_all

def emit (j p : Nat) : Wire := ⟨j,generate j,p⟩

theorem emit_checks (j p : Nat) :
    replayRoot (emit j p)=some (decide (p≤j)) ∧
    replayCube (emit j p)=some (decide (cubeGap (generate j)*den p≤3*cube (den j))) := by
  have h := generate_valid j
  constructor <;> simp [emit,replayRoot,replayCube,h]

def replayRootTokens (xs : List Nat) : Option Bool := (decode xs).bind replayRoot
def replayCubeTokens (xs : List Nat) : Option Bool := (decode xs).bind replayCube

theorem replay_token_roundtrip (w : Wire) :
    replayRootTokens (encode w)=replayRoot w ∧ replayCubeTokens (encode w)=replayCube w := by
  constructor <;> simp [replayRootTokens,replayCubeTokens,parse_roundtrip]

#eval (generate 0,generate 1,generate 2,generate 3,generate 4,generate 5)
#eval (replayRootTokens [3,11,3],replayCubeTokens [3,11,3],
  replayRootTokens [3,11,4],replayCubeTokens [3,11,1],replayRootTokens [3,12,1])
example : replayRootTokens [3,11,3]=some true := by decide
example : replayCubeTokens [3,11,3]=some false := by decide
example : replayRootTokens [3,11,4]=some false := by decide
example : replayCubeTokens [3,11,1]=some true := by decide
example : replayRootTokens [3,12,1]=none := by decide
example : replayRootTokens [3,11,1,44]=none := by decide

#print axioms generate_valid
#print axioms accepted_is_generator
#print axioms independent_children_nest
#print axioms independent_depths_compose
#print axioms independent_cube_nest
#print axioms den_mono
#print axioms root_width
#print axioms cube_gap_identity
#print axioms authentic_cube_gap_bound
#print axioms cube_precision_sufficient
#print axioms cube_width_additive
#print axioms no_bad_endpoint
#print axioms no_bad_cube
#print axioms root_accurate
#print axioms root_coarse
#print axioms cube_accurate
#print axioms cube_coarse
#print axioms emit_checks
#print axioms replay_token_roundtrip
end DyadicRootReplay
