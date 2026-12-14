import MovingStrip
set_option autoImplicit false
namespace MovingStrip

def midpointRows (raw : List (Int×Int)) : List (Int×Int) :=
  raw.map (fun r => (r.1,r.1*r.2))

def midpointFits (t s : Int) : Int → List (Int×Int) → Prop
  | _, [] => True
  | x, r::rs =>
    0≤r.1 ∧ -(t+s*(2*x+r.1))≤r.2 ∧ r.2≤t+s*(2*x+r.1) ∧
      midpointFits t s (x+r.1) rs

theorem midpoint_times (t s x w : Int) :
    w*(t+s*(2*x+w))=budget t s x w := by
  unfold budget
  rw [Int.mul_add]
  congr 1 <;> ac_rfl

theorem midpoint_produces (t s x : Int) (raw : List (Int×Int))
    (h : midpointFits t s x raw) : fits t s x (midpointRows raw) := by
  induction raw generalizing x with
  | nil => exact True.intro
  | cons r rs ih =>
    obtain ⟨hw,hlo,hhi,hr⟩ := h
    have lo := Int.mul_le_mul_of_nonneg_left hlo hw
    have hi := Int.mul_le_mul_of_nonneg_left hhi hw
    rw [Int.mul_neg,midpoint_times] at lo
    rw [midpoint_times] at hi
    exact ⟨lo,hi,ih (x+r.1) hr⟩

theorem midpoint_signed (t s x : Int) (raw : List (Int×Int))
    (h : midpointFits t s x raw) :
    let rows := midpointRows raw;
    -budget t s x (length rows) ≤ residual rows ∧
    residual rows ≤ budget t s x (length rows) ∧
    -budget t s x (length rows) ≤ -residual rows ∧
    -residual rows ≤ budget t s x (length rows) := by
  have h' := midpoint_produces t s x raw h
  have a := strip_bounds t s x _ h'
  have b := oriented_strip_bounds t s x _ h'
  exact ⟨a.1,a.2,b.1,b.2⟩

def saturated (t s : Int) : Int → List Int → List (Int×Int)
  | _, [] => []
  | x, w::ws => (w,t+s*(2*x+w))::saturated t s (x+w) ws

theorem midpoint_bound_sharp (t s x : Int) (ws : List Int) :
    let rows := midpointRows (saturated t s x ws)
    residual rows = budget t s x (length rows) := by
  induction ws generalizing x with
  | nil => simp [saturated,midpointRows,residual,budget,length]
  | cons w rest ih =>
    change w*(t+s*(2*x+w)) + residual (midpointRows (saturated t s (x+w) rest)) =
      budget t s x (w+length (midpointRows (saturated t s (x+w) rest)))
    rw [midpoint_times,ih,exact_budget]

theorem saturated_admissible (t s x : Int) (ws : List Int)
    (ht : 0≤t) (hs : 0≤s) (hx : 0≤x) (hw : ∀ w, w ∈ ws → 0≤w) :
    midpointFits t s x (saturated t s x ws) := by
  induction ws generalizing x with
  | nil => exact True.intro
  | cons w ws ih =>
    have w0 := hw w (List.Mem.head _)
    have xw : 0≤x+w := Int.add_nonneg hx w0
    have z : 0≤2*x+w := by omega
    have v := Int.add_nonneg ht (Int.mul_nonneg hs z)
    have lo : -(t+s*(2*x+w))≤t+s*(2*x+w) := by omega
    exact ⟨w0,lo,Int.le_refl _,ih (x+w) xw (fun y hy => hw y (List.Mem.tail w hy))⟩

#print axioms saturated_admissible
#print axioms midpoint_produces
#print axioms midpoint_signed
#print axioms midpoint_bound_sharp
end MovingStrip
