import Init

namespace ExactMesh

def span : List Nat → Nat
  | [] => 0
  | h::hs => h + span hs

def area2 : Nat → List Nat → Nat
  | _, [] => 0
  | x, h::hs => 2*x*h + area2 (x+h) hs

def defect : List Nat → Nat
  | [] => 0
  | h::hs => h*h + defect hs

theorem exact_square_telescoping (x : Nat) (hs : List Nat) :
    (x+span hs)*(x+span hs) = x*x + area2 x hs + defect hs := by
  induction hs generalizing x with
  | nil => simp [span,area2,defect]
  | cons h hs ih =>
    simp only [span,area2,defect]
    rw [← Nat.add_assoc, ih (x+h)]
    rw [Nat.add_mul, Nat.mul_add x, Nat.mul_add h, Nat.two_mul, Nat.add_mul]
    rw [Nat.mul_comm h x]
    omega

theorem defect_le (H : Nat) (hs : List Nat) (cap : ∀ h, h ∈ hs → h ≤ H) :
    defect hs ≤ H*span hs := by
  induction hs with
  | nil => simp [span,defect]
  | cons h hs ih =>
    simp only [span,defect,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right h (cap h (by simp)))
      (ih (fun k hk => cap k (by simp [hk])))

theorem from_zero (N H : Nat) (hs : List Nat) (total : span hs = N)
    (cap : ∀ h, h ∈ hs → h ≤ H) :
    area2 0 hs ≤ N*N ∧ N*N ≤ area2 0 hs + H*N := by
  have eq := exact_square_telescoping 0 hs
  simp only [total,Nat.zero_add,Nat.zero_mul] at eq
  have hb := defect_le H hs cap
  rw [total] at hb
  constructor
  · rw [eq]
    exact Nat.le_add_right _ _
  · rw [eq]
    exact Nat.add_le_add_left hb _

end ExactMesh

#print axioms ExactMesh.exact_square_telescoping
#print axioms ExactMesh.defect_le
#print axioms ExactMesh.from_zero


namespace ExactMesh.RationalTags

abbrev Cell := Nat × Nat

def widths (cs : List Cell) : List Nat := cs.map Prod.fst

def tagged2 : Nat → List Cell → Nat
  | _, [] => 0
  | x, (h,s)::cs => 2*(x+s)*h + tagged2 (x+h) cs

def ideal2 (x : Nat) (cs : List Cell) : Nat :=
  (x+span (widths cs))*(x+span (widths cs))-x*x

def TagsValid (cs : List Cell) : Prop := ∀ c, c ∈ cs → c.2≤c.1

theorem tags_between_extremes (x : Nat) (cs : List Cell) (valid : TagsValid cs) :
    area2 x (widths cs) ≤ tagged2 x cs ∧
      tagged2 x cs ≤ area2 x (widths cs)+2*defect (widths cs) := by
  induction cs generalizing x with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons head tail ih =>
    obtain ⟨h,s⟩ := head
    have htag : s≤h := valid (h,s) (List.Mem.head tail)
    have htail : TagsValid tail := fun c hc => valid c (List.Mem.tail _ hc)
    have hInd := ih (x+h) htail
    have hstep : 2*(x+s)*h=2*x*h+2*(s*h) := by
      rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2 s h]
    have hcap : 2*(s*h)≤2*(h*h) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right h htag)
    change 2*x*h+area2 (x+h) (widths tail) ≤
      2*(x+s)*h+tagged2 (x+h) tail ∧
      2*(x+s)*h+tagged2 (x+h) tail ≤
      2*x*h+area2 (x+h) (widths tail)+2*(h*h+defect (widths tail))
    rw [hstep,Nat.mul_add 2]
    constructor
    · omega
    · omega

theorem ideal_eq (x : Nat) (cs : List Cell) :
    ideal2 x cs = area2 x (widths cs)+defect (widths cs) := by
  have ht := exact_square_telescoping x (widths cs)
  unfold ideal2
  omega

theorem exact_bracket (x H : Nat) (cs : List Cell) (valid : TagsValid cs)
    (cap : ∀ h, h ∈ widths cs → h≤H) :
    tagged2 x cs≤ideal2 x cs+H*span (widths cs) ∧
      ideal2 x cs≤tagged2 x cs+H*span (widths cs) := by
  have t := tags_between_extremes x cs valid
  have e := defect_le H (widths cs) cap
  rw [ideal_eq]
  constructor
  · omega
  · omega

-- If local widths are h/D and the length is N/D, then
-- qH≤D and N≤M·D imply error ≤ M/(2q). The tolerance is e/b.
theorem dyadic_or_rational_budget (D H N M q e b : Nat) (hq : 0<q)
    (hmesh : q*H≤D) (hlen : N≤M*D) (hweight : b*M≤q*(2*e)) :
    b*(H*N)≤e*(2*D*D) := by
  refine Nat.le_of_mul_le_mul_left ?_ hq
  calc
    q*(b*(H*N)) = b*((q*H)*N) := by ac_rfl
    _ ≤ b*(D*(M*D)) := Nat.mul_le_mul_left b (Nat.mul_le_mul hmesh hlen)
    _ = (b*M)*(D*D) := by ac_rfl
    _ ≤ (q*(2*e))*(D*D) := Nat.mul_le_mul_right _ hweight
    _ = q*(e*(2*D*D)) := by ac_rfl

-- Least dyadic exponent for the mesh-width/length budget, not for any
-- one realized mesh (which may have strictly smaller actual error).
def depth (e b M : Nat) : Nat :=
  let t := (b*M-1)/(2*e)
  if t=0 then 0 else t.log2+1

theorem depth_exact (e b M k : Nat) (he : 0<e) :
    depth e b M≤k ↔ b*M≤2^k*(2*e) := by
  let t := (b*M-1)/(2*e)
  have hden : 0<2*e := by omega
  have hp : 0<(2:Nat)^k := Nat.pow_pos (by decide)
  have hpos : 0<(2:Nat)^k*(2*e) := Nat.mul_pos hp hden
  have hrel : t<2^k ↔ b*M≤2^k*(2*e) := by
    change (b*M-1)/(2*e)<2^k ↔ _
    rw [Nat.div_lt_iff_lt_mul hden]
    exact ⟨fun h => by omega,fun h => by omega⟩
  change (if t=0 then 0 else t.log2+1)≤k ↔ _
  rw [←hrel]
  by_cases h : t=0
  · rw [if_pos h,h]
    exact ⟨fun _ => hp,fun _ => Nat.zero_le _⟩
  · rw [if_neg h]
    exact Nat.log2_lt h

theorem common_grid_modulus (x D H M e b : Nat) (cs : List Cell)
    (he : 0<e) (valid : TagsValid cs)
    (cap : ∀ h, h ∈ widths cs → h≤H)
    (hmesh : 2^(depth e b M)*H≤D)
    (hlen : span (widths cs)≤M*D) :
    b*tagged2 x cs≤b*ideal2 x cs+e*(2*D*D) ∧
      b*ideal2 x cs≤b*tagged2 x cs+e*(2*D*D) := by
  let q := (2:Nat)^(depth e b M)
  have hq : 0<q := Nat.pow_pos (by decide)
  have hw : b*M≤q*(2*e) := (depth_exact e b M _ he).mp (Nat.le_refl _)
  have hz := dyadic_or_rational_budget D H (span (widths cs)) M q e b hq hmesh hlen hw
  have hb := exact_bracket x H cs valid cap
  have hl := Nat.mul_le_mul_left b hb.1
  have hr := Nat.mul_le_mul_left b hb.2
  rw [Nat.mul_add] at hl hr
  exact ⟨Nat.le_trans hl (Nat.add_le_add_left hz _),
    Nat.le_trans hr (Nat.add_le_add_left hz _)⟩

def rescale (k : Nat) (cs : List Cell) : List Cell :=
  cs.map (fun (h,s) => (k*h,k*s))

theorem span_rescale (k : Nat) (cs : List Cell) :
    span (widths (rescale k cs)) = k*span (widths cs) := by
  induction cs with
  | nil => exact (Nat.mul_zero k).symm
  | cons head tail ih =>
    obtain ⟨h,s⟩ := head
    change k*h+span (widths (rescale k tail))=k*(h+span (widths tail))
    rw [ih,Nat.mul_add]

theorem tagged_rescale (k x : Nat) (cs : List Cell) :
    tagged2 (k*x) (rescale k cs) = (k*k)*tagged2 x cs := by
  induction cs generalizing x with
  | nil => exact (Nat.mul_zero _).symm
  | cons head tail ih =>
    obtain ⟨h,s⟩ := head
    change 2*(k*x+k*s)*(k*h)+tagged2 (k*x+k*h) (rescale k tail) =
      (k*k)*(2*(x+s)*h+tagged2 (x+h) tail)
    rw [←Nat.mul_add k x s,←Nat.mul_add k x h,ih,Nat.mul_add (k*k)]
    ac_rfl

theorem ideal_rescale (k x : Nat) (cs : List Cell) :
    ideal2 (k*x) (rescale k cs) = (k*k)*ideal2 x cs := by
  unfold ideal2
  rw [span_rescale,←Nat.mul_add,Nat.mul_sub]
  congr 1 <;> ac_rfl

theorem rational_representation_consistent (D E x y : Nat) (cs ds : List Cell)
    (start : E*x=D*y) (cells : rescale E cs=rescale D ds) :
    (E*E)*tagged2 x cs=(D*D)*tagged2 y ds ∧
    (E*E)*ideal2 x cs=(D*D)*ideal2 y ds := by
  constructor
  · rw [←tagged_rescale,←tagged_rescale,start,cells]
  · rw [←ideal_rescale,←ideal_rescale,start,cells]

private theorem left_tags (x n h : Nat) :
    tagged2 x (List.replicate n (h,0))=area2 x (widths (List.replicate n (h,0))) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change 2*x*h+tagged2 (x+h) (List.replicate n (h,0)) =
      2*x*h+area2 (x+h) (widths (List.replicate n (h,0)))
    rw [ih]

private theorem equal_width_defect (n h : Nat) :
    defect (widths (List.replicate n (h,0)))=h*span (widths (List.replicate n (h,0))) := by
  induction n with
  | zero => exact (Nat.mul_zero h).symm
  | succ n ih =>
    change h*h+defect (widths (List.replicate n (h,0))) =
      h*(h+span (widths (List.replicate n (h,0))))
    rw [ih,Nat.mul_add]

theorem error_bound_is_attained (x n h : Nat) :
    let cs := List.replicate n (h,0)
    ideal2 x cs=tagged2 x cs+h*span (widths cs) := by
  dsimp
  rw [ideal_eq,left_tags,equal_width_defect]

#print axioms error_bound_is_attained
#print axioms tags_between_extremes
#print axioms ideal_eq
#print axioms exact_bracket
#print axioms dyadic_or_rational_budget
#print axioms depth_exact
#print axioms common_grid_modulus
#print axioms span_rescale
#print axioms tagged_rescale
#print axioms ideal_rescale
#print axioms rational_representation_consistent
end ExactMesh.RationalTags

namespace ExactMesh.MixedRationalGrid
open RationalTags

structure LocalCell where
  width : Nat
  offset : Nat
  den : Nat
  positive : 0<den
  inCell : offset≤width

def commonDen : List LocalCell → Nat
  | [] => 1
  | c::cs => c.den*commonDen cs

def liftCells : List LocalCell → List Cell
  | [] => []
  | c::cs =>
    (commonDen cs*c.width,commonDen cs*c.offset)::rescale c.den (liftCells cs)

inductive Represents (D : Nat) : List LocalCell → List Cell → Prop where
  | nil : Represents D [] []
  | cons (c : LocalCell) (d : Cell) {cs : List LocalCell} {ds : List Cell} :
    c.den*d.1=D*c.width → c.den*d.2=D*c.offset → Represents D cs ds →
      Represents D (c::cs) (d::ds)

theorem common_positive (cs : List LocalCell) : 0<commonDen cs := by
  induction cs with
  | nil => decide
  | cons c cs ih => exact Nat.mul_pos c.positive ih

theorem Represents.rescales {D : Nat} {cs : List LocalCell} {ds : List Cell}
    (k : Nat) (r : Represents D cs ds) : Represents (k*D) cs (rescale k ds) := by
  induction r with
  | nil => exact .nil
  | cons c d rw rt rest ih =>
    apply Represents.cons c (k*d.1,k*d.2) _ _ ih
    · change c.den*(k*d.1) = _
      rw [show c.den*(k*d.1)=k*(c.den*d.1) by ac_rfl,rw,Nat.mul_assoc]
    · change c.den*(k*d.2) = _
      rw [show c.den*(k*d.2)=k*(c.den*d.2) by ac_rfl,rt,Nat.mul_assoc]

theorem liftCells_represents (cs : List LocalCell) :
    Represents (commonDen cs) cs (liftCells cs) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    refine .cons c (commonDen cs*c.width,commonDen cs*c.offset) ?_ ?_ (ih.rescales c.den)
    · change c.den*(commonDen cs*c.width)=(c.den*commonDen cs)*c.width
      exact (Nat.mul_assoc ..).symm
    · change c.den*(commonDen cs*c.offset)=(c.den*commonDen cs)*c.offset
      exact (Nat.mul_assoc ..).symm

theorem Represents.valid {D : Nat} {cs : List LocalCell} {ds : List Cell}
    (r : Represents D cs ds) : TagsValid ds := by
  induction r with
  | nil => intro d h; cases h
  | cons c d rw rt rest ih =>
    intro e h
    cases h with
    | head =>
      apply Nat.le_of_mul_le_mul_left _ c.positive
      rw [rt,rw]
      exact Nat.mul_le_mul_left _ c.inCell
    | tail _ h => exact ih e h

theorem Represents.common_scale {D E : Nat} {cs : List LocalCell} {ds es : List Cell}
    (r : Represents D cs ds) (s : Represents E cs es) :
    rescale E ds=rescale D es := by
  induction r generalizing es with
  | nil => cases s; rfl
  | cons c d rw rt rest ih =>
    cases s with
    | cons _ e sw st tail =>
      change (E*d.1,E*d.2)::rescale E _=(D*e.1,D*e.2)::rescale D _
      have h1 : E*d.1=D*e.1 := by
        apply Nat.eq_of_mul_eq_mul_left c.positive
        calc
          _ = E*(c.den*d.1) := by ac_rfl
          _ = E*(D*c.width) := by rw [rw]
          _ = D*(E*c.width) := by ac_rfl
          _ = D*(c.den*e.1) := by rw [sw]
          _ = _ := by ac_rfl
      have h2 : E*d.2=D*e.2 := by
        apply Nat.eq_of_mul_eq_mul_left c.positive
        calc
          _ = E*(c.den*d.2) := by ac_rfl
          _ = E*(D*c.offset) := by rw [rt]
          _ = D*(E*c.offset) := by ac_rfl
          _ = D*(c.den*e.2) := by rw [st]
          _ = _ := by ac_rfl
      rw [h1,h2,ih tail]

theorem all_equal_encodings {D E x y : Nat} {cs : List LocalCell} {ds es : List Cell}
    (r : Represents D cs ds) (s : Represents E cs es)
    (start : E*x=D*y) :
    (E*E)*tagged2 x ds=(D*D)*tagged2 y es ∧
    (E*E)*ideal2 x ds=(D*D)*ideal2 y es :=
  rational_representation_consistent D E x y ds es start (r.common_scale s)

theorem compiled_modulus (x H M e b : Nat) (cs : List LocalCell)
    (he : 0<e)
    (cap : ∀ h, h ∈ widths (liftCells cs) → h≤H)
    (hmesh : 2^(depth e b M)*H≤commonDen cs)
    (hlen : span (widths (liftCells cs))≤M*commonDen cs) :
    let Z := e*(2*commonDen cs*commonDen cs)
    b*tagged2 x (liftCells cs)≤b*ideal2 x (liftCells cs)+Z ∧
      b*ideal2 x (liftCells cs)≤b*tagged2 x (liftCells cs)+Z :=
  common_grid_modulus x (commonDen cs) H M e b (liftCells cs) he
    (liftCells_represents cs).valid cap hmesh hlen

#print axioms common_positive
#print axioms liftCells_represents
#print axioms Represents.common_scale
#print axioms all_equal_encodings
#print axioms compiled_modulus
end ExactMesh.MixedRationalGrid
