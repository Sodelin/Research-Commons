import Lean
namespace ProofBridge.Flow
structure Edge (V : Type) where
  src : V
  dst : V
  amount : Int

def edgeMass {V : Type} : List (Edge V) → Int
  | [] => 0
  | e :: es => e.amount + edgeMass es

def arrival {V : Type} (p : V → Int) : List (Edge V) → Int
  | [] => 0
  | e :: es => p e.dst * e.amount + arrival p es

def departure {V : Type} (p : V → Int) : List (Edge V) → Int
  | [] => 0
  | e :: es => p e.src * e.amount + departure p es

theorem mass_le_potential_flux {V : Type} (p : V → Int) (es : List (Edge V))
    (hn : ∀ e ∈ es, 0 ≤ e.amount)
    (ha : ∀ e ∈ es, p e.src + 1 ≤ p e.dst) :
    edgeMass es ≤ arrival p es - departure p es := by
  induction es with
  | nil => simp [edgeMass, arrival, departure]
  | cons e rest ih =>
    have hw := hn e (by simp)
    have hp := ha e (by simp)
    have hf : e.amount ≤ p e.dst*e.amount-p e.src*e.amount := by
      have h := Int.mul_le_mul_of_nonneg_right hp hw
      rw [Int.add_mul, Int.one_mul] at h
      omega
    have hr := ih (fun x hx => hn x (List.mem_cons_of_mem e hx))
      (fun x hx => ha x (List.mem_cons_of_mem e hx))
    simp only [edgeMass, arrival, departure]
    omega

theorem edgeAmount_le_mass {V : Type} {e : Edge V} {es : List (Edge V)}
    (hn : ∀ x ∈ es, 0 ≤ x.amount) (he : e ∈ es) : e.amount ≤ edgeMass es := by
  have nonneg : ∀ ls : List (Edge V), (∀ x ∈ ls, 0 ≤ x.amount) → 0 ≤ edgeMass ls := by
    intro ls
    induction ls with
    | nil => simp [edgeMass]
    | cons x rest ih =>
      intro hall
      have hx := hall x (by simp)
      have htail := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
      simp only [edgeMass]
      omega
  induction es with
  | nil => simp at he
  | cons x rest ih =>
    have hx := hn x (by simp)
    have hnr : ∀ y ∈ rest, 0 ≤ y.amount := fun y hy => hn y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.mp he with rfl | hr
    · have h := nonneg rest hnr
      simp only [edgeMass]
      omega
    · have h := ih hnr hr
      simp only [edgeMass]
      omega

theorem balanced_potential_has_zero_flow {V : Type} (p : V → Int) (es : List (Edge V))
    (hn : ∀ e ∈ es, 0 ≤ e.amount)
    (ha : ∀ e ∈ es, p e.src + 1 ≤ p e.dst)
    (hb : arrival p es = departure p es) : ∀ e ∈ es, e.amount = 0 := by
  intro e he
  have h₁ := mass_le_potential_flux p es hn ha
  have h₂ := edgeAmount_le_mass hn he
  have h₃ := hn e he
  omega
end ProofBridge.Flow

namespace ProofBridge.Flow
def vertexSum {V : Type} (f : V → Int) : List V → Int
  | [] => 0
  | v :: vs => f v + vertexSum f vs

def divergence {V : Type} [DecidableEq V] (v : V) : List (Edge V) → Int
  | [] => 0
  | e :: es => (if v = e.dst then e.amount else 0) -
      (if v = e.src then e.amount else 0) + divergence v es

theorem vertexSumAdd {V : Type} (f g : V → Int) (vs : List V) :
    vertexSum (fun v => f v+g v) vs = vertexSum f vs+vertexSum g vs := by
  induction vs with
  | nil => simp [vertexSum]
  | cons v rest ih => simp only [vertexSum, ih]; omega

theorem vertexSumSub {V : Type} (f g : V → Int) (vs : List V) :
    vertexSum (fun v => f v-g v) vs = vertexSum f vs-vertexSum g vs := by
  induction vs with
  | nil => simp [vertexSum]
  | cons v rest ih => simp only [vertexSum, ih]; omega

theorem vertexImpulse {V : Type} [DecidableEq V] (p : V → Int) (a : V) (w : Int)
    (vs : List V) (hn : vs.Nodup) :
    vertexSum (fun v => p v * (if v = a then w else 0)) vs =
      if a ∈ vs then p a*w else 0 := by
  induction vs with
  | nil => simp [vertexSum]
  | cons v rest ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    by_cases hv : v = a
    · subst v
      simp [vertexSum, ih htail, hnot]
    · simp [vertexSum, ih htail, hv, Ne.symm hv]

theorem divergence_flux {V : Type} [DecidableEq V] (p : V → Int)
    (vs : List V) (es : List (Edge V)) (hn : vs.Nodup)
    (hc : ∀ e ∈ es, e.src ∈ vs ∧ e.dst ∈ vs) :
    vertexSum (fun v => p v*divergence v es) vs = arrival p es-departure p es := by
  induction es with
  | nil =>
    simp only [divergence, arrival, departure, Int.mul_zero, Int.sub_zero]
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      simp only [vertexSum, Int.zero_add]
      exact ih (List.nodup_cons.mp hn).2 (by simp)
  | cons e rest ih =>
    obtain ⟨hs, hd⟩ := hc e (by simp)
    have hr := ih (fun x hx => hc x (List.mem_cons_of_mem e hx))
    simp only [divergence, Int.mul_add, Int.mul_sub, vertexSumAdd, vertexSumSub,
      vertexImpulse p e.dst e.amount vs hn, vertexImpulse p e.src e.amount vs hn,
      if_pos hd, if_pos hs, hr, arrival, departure]
    omega

theorem zero_vertex_divergence_has_zero_flow {V : Type} [DecidableEq V] (p : V → Int)
    (vs : List V) (es : List (Edge V)) (hvs : vs.Nodup)
    (hc : ∀ e ∈ es, e.src ∈ vs ∧ e.dst ∈ vs)
    (hn : ∀ e ∈ es, 0 ≤ e.amount)
    (ha : ∀ e ∈ es, p e.src + 1 ≤ p e.dst)
    (hb : ∀ v ∈ vs, divergence v es = 0) :
    ∀ e ∈ es, e.amount = 0 := by
  have hzero : vertexSum (fun v => p v*divergence v es) vs = 0 := by
    have aux : ∀ ls : List V, (∀ v ∈ ls, divergence v es = 0) →
        vertexSum (fun v => p v*divergence v es) ls = 0 := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons v rest ih =>
        intro hv
        have hr := ih (fun u hu => hv u (List.mem_cons_of_mem v hu))
        simp [vertexSum, hv v (by simp), hr]
    exact aux vs hb
  have hflux := divergence_flux p vs es hvs hc
  exact balanced_potential_has_zero_flow p es hn ha (by omega)

theorem vertexSumMul {V : Type} (k : Int) (f : V → Int) (vs : List V) :
    vertexSum (fun v => k*f v) vs = k*vertexSum f vs := by
  induction vs with
  | nil => simp [vertexSum]
  | cons v rest ih => simp only [vertexSum, ih, Int.mul_add]

theorem vertexSumMono {V : Type} (f g : V → Int) (vs : List V)
    (h : ∀ v ∈ vs, f v ≤ g v) : vertexSum f vs ≤ vertexSum g vs := by
  induction vs with
  | nil => simp [vertexSum]
  | cons v rest ih =>
    have hv := h v (by simp)
    have hi := ih (fun x hx => h x (List.mem_cons_of_mem v hx))
    simp only [vertexSum]
    omega

theorem centeredPoint (L p d : Int) (h0 : 0 ≤ p) (hL : p ≤ L) :
    (2*p-L)*d ≤ L * max d (-d) := by
  by_cases hd : 0 ≤ d
  · rw [Int.max_eq_left (by omega : -d ≤ d)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) hd
  · rw [Int.max_eq_right (by omega : d ≤ -d)]
    have h := Int.mul_le_mul_of_nonneg_right
      (by omega : -L ≤ 2*p-L) (by omega : 0 ≤ -d)
    simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] at h ⊢
    omega

theorem total_mass_le_half_margin_defect {V : Type} [DecidableEq V] (p : V → Int)
    (vs : List V) (es : List (Edge V)) (L : Int) (hvs : vs.Nodup)
    (hc : ∀ e ∈ es, e.src ∈ vs ∧ e.dst ∈ vs)
    (hn : ∀ e ∈ es, 0 ≤ e.amount)
    (ha : ∀ e ∈ es, p e.src + 1 ≤ p e.dst)
    (hrange : ∀ v ∈ vs, 0 ≤ p v ∧ p v ≤ L) :
    2*edgeMass es ≤ L * vertexSum (fun v => max (divergence v es) (-divergence v es)) vs := by
  have htotal : vertexSum (fun v => divergence v es) vs = 0 := by
    have h := divergence_flux (fun _ : V => 1) vs es hvs hc
    simp only [Int.one_mul] at h
    have heq : ∀ ls : List (Edge V), arrival (fun _ => 1) ls = departure (fun _ => 1) ls := by
      intro ls
      induction ls with
      | nil => rfl
      | cons e rest ih => simp only [arrival, departure, ih]
    rw [heq, Int.sub_self] at h
    exact h
  have hu := vertexSumMono
    (fun v => (2*p v-L)*divergence v es)
    (fun v => L*max (divergence v es) (-divergence v es)) vs
    (fun v hv => centeredPoint L (p v) (divergence v es) (hrange v hv).1 (hrange v hv).2)
  simp only [Int.sub_mul, Int.mul_assoc, vertexSumSub, vertexSumMul, htotal,
    Int.mul_zero, Int.sub_zero, divergence_flux p vs es hvs hc] at hu
  have hm := mass_le_potential_flux p es hn ha
  omega
end ProofBridge.Flow
