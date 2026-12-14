import EllipseOverlap
set_option autoImplicit false
namespace EllipseChord

def fromRatio (R d t : Int) (hd : 0<d) (s : d∣R) : Param R :=
  ⟨d,t,(R/d)*t,hd,by
    calc
      _ = (d*(R/d))*t := by ac_rfl
      _ = _ := by rw [Int.mul_ediv_cancel' s]⟩

-- Once a common stock includes the two chart denominator factors,
-- the actual cleared secant components are constructed, not assumed.
theorem secant_supply (R a b : Int) (x y : Param R)
    (h : Z x.d x.t*Z y.d y.t ∣ R) : ∃ u : Vec, At a b x y u := by
  obtain ⟨q,hq⟩ := h
  refine ⟨⟨q*(2*a*Q x.d x.t y.d y.t),q*(2*b*P x.d x.t y.d y.t)⟩,?_⟩
  unfold At
  dsimp only
  constructor
  · calc
      _ = ((Z x.d x.t*Z y.d y.t)*q)*(2*a*Q x.d x.t y.d y.t) := by ac_rfl
      _ = _ := congrArg (fun r : Int => r*(2*a*Q x.d x.t y.d y.t)) hq.symm
  · calc
      _ = ((Z x.d x.t*Z y.d y.t)*q)*(2*b*P x.d x.t y.d y.t) := by ac_rfl
      _ = _ := congrArg (fun r : Int => r*(2*b*P x.d x.t y.d y.t)) hq.symm

def factorProd : List Int → Int
  | [] => 1
  | a::l => a*factorProd l

-- One positive local stock works for all five vectors needed by the
-- four-hop overlap comparison, even for five unrelated chart scales.
theorem stock_five (d t e u f v g w h p : Int)
    (hd : 0<d) (he : 0<e) (hf : 0<f) (hg : 0<g) (hh : 0<h) :
    ∃ R : Int, 0<R ∧ d∣R ∧ e∣R ∧ f∣R ∧ g∣R ∧ h∣R ∧
      (Z d t*Z e u ∣ R) ∧ (Z f v*Z g w ∣ R) ∧
      (Z e u*Z h p ∣ R) ∧ (Z g w*Z h p ∣ R) ∧ (Z h p*Z h p ∣ R) := by
  let L := [d,e,f,g,h,Z d t*Z e u,Z f v*Z g w,Z e u*Z h p,Z g w*Z h p,Z h p*Z h p]
  have zpos {a : Int} (b : Int) (ha : 0<a) : 0<Z a b :=
    Int.lt_of_lt_of_le (Int.mul_pos ha ha) (z_lo _ _)
  have each : ∀ z∈L, 0<z := by
    intro z hz
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hd
    · exact he
    · exact hf
    · exact hg
    · exact hh
    · exact Int.mul_pos (zpos _ hd) (zpos _ he)
    · exact Int.mul_pos (zpos _ hf) (zpos _ hg)
    · exact Int.mul_pos (zpos _ he) (zpos _ hh)
    · exact Int.mul_pos (zpos _ hg) (zpos _ hh)
    · exact Int.mul_pos (zpos _ hh) (zpos _ hh)
  have prodpos (l : List Int) (a : ∀ z∈l,0<z) : 0<factorProd l := by
    induction l with
    | nil => decide
    | cons z l ih =>
      exact Int.mul_pos (a _ (List.mem_cons_self ..)) (ih (fun _ k => a _ (List.mem_cons_of_mem _ k)))
  have div (l : List Int) {z : Int} : z∈l → z∣factorProd l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hz
      rcases List.mem_cons.mp hz with rfl|inl
      · exact Int.dvd_mul_right _ _
      · exact Int.dvd_trans (ih inl) (Int.dvd_mul_left _ _)
  refine ⟨factorProd L,prodpos L each,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    apply div L <;> simp [L]

#print axioms fromRatio
#print axioms secant_supply
#print axioms stock_five
end EllipseChord
