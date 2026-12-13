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


namespace ExactMesh.TaggedCubes

open RationalTags

def cube (x : Nat) := x*x*x

def chunk (x h : Nat) : Nat := 3*h*(x*x)+h*h*(3*x+h)

def sample (x h s : Nat) : Nat := 3*h*((x+s)*(x+s))

def leak (x h : Nat) : Nat := h*h*(3*x+2*h)

def cubed3 : Nat → List Cell → Nat
  | _, [] => 0
  | x, (h,s)::cs => sample x h s+cubed3 (x+h) cs

def cubeMass : Nat → List Cell → Nat
  | _, [] => 0
  | x, (h,_)::cs => chunk x h+cubeMass (x+h) cs

def errorMass : Nat → List Cell → Nat
  | _, [] => 0
  | x, (h,_)::cs => leak x h+errorMass (x+h) cs

private theorem three_repeat (x : Nat) : 3*x=x+x+x := by omega
private theorem two_repeat (x : Nat) : 2*x=x+x := by omega

theorem cube_step (x h : Nat) : cube (x+h)=cube x+chunk x h := by
  simp only [cube,chunk,three_repeat,Nat.mul_add,Nat.add_mul]
  ac_rfl

theorem right_endpoint_exact (x h : Nat) : sample x h h=chunk x h+leak x h := by
  simp only [sample,chunk,leak,three_repeat,two_repeat,Nat.mul_add,Nat.add_mul]
  ac_rfl

theorem left_endpoint_leak (x h : Nat) : chunk x h≤sample x h 0+leak x h := by
  unfold chunk sample leak
  rw [Nat.add_zero]
  have hh : 3*x+h≤3*x+2*h := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _

private theorem sample_mono {x h s t : Nat} (h0 : s≤t) :
    sample x h s≤sample x h t :=
  Nat.mul_le_mul_left (3*h)
    (Nat.mul_le_mul (Nat.add_le_add_left h0 x) (Nat.add_le_add_left h0 x))

theorem arbitrary_cell (x h s : Nat) (hs : s≤h) :
    sample x h s≤chunk x h+leak x h ∧ chunk x h≤sample x h s+leak x h := by
  constructor
  · rw [←right_endpoint_exact]
    exact sample_mono hs
  · exact Nat.le_trans (left_endpoint_leak x h)
      (Nat.add_le_add_right (sample_mono (Nat.zero_le s)) _)

theorem cube_telescopes (x : Nat) (cs : List Cell) :
    cube (x+span (widths cs))=cube x+cubeMass x cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨h,s⟩ := head
    change cube (x+(h+span (widths tail)))=cube x+(chunk x h+cubeMass (x+h) tail)
    rw [←Nat.add_assoc,ih,cube_step]
    exact Nat.add_assoc ..

theorem mesh_signed_envelope (x : Nat) (cs : List Cell) (valid : TagsValid cs) :
    cubed3 x cs≤cubeMass x cs+errorMass x cs ∧
    cubeMass x cs≤cubed3 x cs+errorMass x cs := by
  induction cs generalizing x with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons head tail ih =>
    obtain ⟨h,s⟩ := head
    have htag := valid (h,s) (List.Mem.head tail)
    have htail : TagsValid tail := fun c hc => valid c (List.Mem.tail _ hc)
    have h1 := arbitrary_cell x h s htag
    have h2 := ih (x+h) htail
    change sample x h s+cubed3 (x+h) tail≤
        (chunk x h+cubeMass (x+h) tail)+(leak x h+errorMass (x+h) tail) ∧
      chunk x h+cubeMass (x+h) tail≤
        (sample x h s+cubed3 (x+h) tail)+(leak x h+errorMass (x+h) tail)
    exact ⟨by omega,by omega⟩

private theorem double_leak_identity (x h : Nat) :
    2*leak x h=h*(3*(2*x*h)+4*(h*h)) := by
  have four (n : Nat) : 4*n=n+n+n+n := by omega
  simp only [leak,two_repeat,three_repeat,four,Nat.mul_add,Nat.add_mul]
  ac_rfl

theorem doubled_mesh_leak_general (H x : Nat) (cs : List Cell)
    (cap : ∀ h, h ∈ widths cs → h≤H) :
    2*errorMass x cs≤H*(3*area2 x (widths cs)+4*defect (widths cs)) := by
  induction cs generalizing x with
  | nil => simp [errorMass,widths,area2,defect]
  | cons head tail ih =>
    obtain ⟨h,s⟩ := head
    have hh : h≤H := cap h (List.Mem.head (widths tail))
    have hcap : ∀ a, a ∈ widths tail → a≤H :=
      fun a ha => cap a (List.Mem.tail h ha)
    let a := area2 (x+h) (widths tail)
    let d := defect (widths tail)
    have h2 : 2*errorMass (x+h) tail≤H*(3*a+4*d) := ih (x+h) hcap
    have h1 : 2*leak x h≤H*(3*(2*x*h)+4*(h*h)) := by
      rw [double_leak_identity]
      exact Nat.mul_le_mul_right _ hh
    change 2*(leak x h+errorMass (x+h) tail)≤H*(3*(2*x*h+a)+4*(h*h+d))
    rw [Nat.mul_add 2,Nat.mul_add 3,Nat.mul_add 4]
    calc
      _ ≤ H*(3*(2*x*h)+4*(h*h))+H*(3*a+4*d) := Nat.add_le_add h1 h2
      _ = _ := by simp only [Nat.mul_add]; ac_rfl

theorem doubled_mesh_leak (H : Nat) (cs : List Cell)
    (cap : ∀ h, h ∈ widths cs → h≤H) :
    2*errorMass 0 cs≤H*(3*(span (widths cs)*span (widths cs))+defect (widths cs)) := by
  have h := doubled_mesh_leak_general H 0 cs cap
  have ht := exact_square_telescoping 0 (widths cs)
  simp only [Nat.zero_add,Nat.zero_mul] at ht
  have he : 3*area2 0 (widths cs)+3*defect (widths cs)+defect (widths cs)=
      3*area2 0 (widths cs)+4*defect (widths cs) := by omega
  rw [ht,Nat.mul_add 3,he]
  exact h

private theorem width_le_span (hs : List Nat) (h : Nat) (hh : h ∈ hs) : h≤span hs := by
  induction hh with
  | head hs => exact Nat.le_add_right _ _
  | tail k _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem mesh_leak (H : Nat) (cs : List Cell)
    (cap : ∀ h, h ∈ widths cs → h≤H) :
    errorMass 0 cs≤2*H*(span (widths cs)*span (widths cs)) := by
  let T := span (widths cs)
  have hh : defect (widths cs)≤T*T :=
    defect_le T (widths cs) (fun h hmem => width_le_span _ h hmem)
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<2)
  calc
    2*errorMass 0 cs ≤ H*(3*(T*T)+defect (widths cs)) := doubled_mesh_leak H cs cap
    _ ≤ H*(4*(T*T)) := Nat.mul_le_mul_left H (by omega)
    _ = 2*(2*H*(T*T)) := calc
      _ = (2*2)*H*(T*T) := by change H*((2*2)*(T*T))=_; ac_rfl
      _ = _ := by ac_rfl

theorem mesh_cube_bound (H : Nat) (cs : List Cell) (valid : TagsValid cs)
    (cap : ∀ h, h ∈ widths cs → h≤H) :
    let T := span (widths cs)
    cubed3 0 cs≤cube T+2*H*(T*T) ∧ cube T≤cubed3 0 cs+2*H*(T*T) := by
  have ht : cube (span (widths cs))=cubeMass 0 cs := by
    simpa only [Nat.zero_add,show cube 0=0 from rfl] using cube_telescopes 0 cs
  have h1 := mesh_signed_envelope 0 cs valid
  rw [←ht] at h1
  have h2 := mesh_leak H cs cap
  exact ⟨Nat.le_trans h1.1 (Nat.add_le_add_left h2 _),
    Nat.le_trans h1.2 (Nat.add_le_add_left h2 _)⟩

theorem cube_cleared_8 (D H : Nat) (cs : List Cell) (valid : TagsValid cs)
    (cap : ∀ h, h ∈ widths cs → h≤H) (hT : span (widths cs)≤2*D) :
    cubed3 0 cs≤cube (span (widths cs))+8*D*D*H ∧
    cube (span (widths cs))≤cubed3 0 cs+8*D*D*H := by
  have hh := mesh_cube_bound H cs valid cap
  have hn : 2*H*(span (widths cs)*span (widths cs))≤8*D*D*H := calc
    _ ≤ 2*H*((2*D)*(2*D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hT hT)
    _ = (2*2*2)*D*D*H := by ac_rfl
    _ = _ := rfl
  exact ⟨Nat.le_trans hh.1 (Nat.add_le_add_left hn _),
    Nat.le_trans hh.2 (Nat.add_le_add_left hn _)⟩

theorem sharp_singleton (D : Nat) :
    cubed3 0 [(2*D,2*D)] = cube (2*D)+8*D*D*(2*D) := by
  change sample 0 (2*D) (2*D)+0=_
  rw [Nat.add_zero,right_endpoint_exact]
  have he : chunk 0 (2*D)=cube (2*D) := by
    have ht := cube_step 0 (2*D)
    simpa only [Nat.zero_add,cube,Nat.zero_mul] using ht.symm
  rw [he]
  congr 1
  unfold leak
  rw [Nat.mul_zero,Nat.zero_add]
  calc
    _ = (2*2*2)*D*D*(2*D) := by ac_rfl
    _ = _ := rfl


theorem cube_window_le (L W : Nat) : cube (L+W)≤cube L+3*W*((L+W)*(L+W)) := by
  rw [cube_step]
  apply Nat.add_le_add_left
  show chunk L W≤sample L W W
  rw [right_endpoint_exact]
  exact Nat.le_add_right _ _

theorem cube_mono {x y : Nat} (h : x≤y) : cube x≤cube y :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

-- All quantities are nums in one positive common grid. The target can
-- be *any* point of [L,L+W], including either bracket endpoint.
theorem joint_cube_bracket (L W E H : Nat) (cs : List Cell) (valid : TagsValid cs)
    (cap : ∀ h, h ∈ widths cs → h≤H)
    (hT1 : L≤span (widths cs)) (hT2 : span (widths cs)≤L+W)
    (hE1 : L≤E) (hE2 : E≤L+W) :
    let gap := (2*H+3*W)*((L+W)*(L+W))
    cubed3 0 cs≤cube E+gap ∧ cube E≤cubed3 0 cs+gap := by
  let T := span (widths cs)
  let U := L+W
  have bT := mesh_cube_bound H cs valid cap
  change cubed3 0 cs≤cube T+2*H*(T*T) ∧ cube T≤cubed3 0 cs+2*H*(T*T) at bT
  have hCost : 2*H*(T*T)≤2*H*(U*U) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hT2 hT2)
  have width : cube U≤cube L+3*W*(U*U) := cube_window_le L W
  have hTE : cube T≤cube E+3*W*(U*U) :=
    Nat.le_trans (cube_mono hT2) (Nat.le_trans width
      (Nat.add_le_add_right (cube_mono hE1) _))
  have hET : cube E≤cube T+3*W*(U*U) :=
    Nat.le_trans (cube_mono hE2) (Nat.le_trans width
      (Nat.add_le_add_right (cube_mono hT1) _))
  change cubed3 0 cs≤cube E+(2*H+3*W)*(U*U) ∧
    cube E≤cubed3 0 cs+(2*H+3*W)*(U*U)
  rw [Nat.add_mul]
  exact ⟨by omega,by omega⟩

private theorem improvement_budget (D H W U q : Nat)
    (hmesh : 4*q*H≤D) (hwindow : 4*q*W≤D) (hu : 2*U≤3*D) :
    16*(q*((2*H+3*W)*(U*U)))≤45*(D*D*D) := by
  have hm : 4*q*(2*H+3*W)≤5*D := by
    rw [Nat.mul_add]
    have h2 : 4*q*(2*H) ≤ 2*D := by
      rw [show 4*q*(2*H)=2*(4*q*H) by ac_rfl]
      exact Nat.mul_le_mul_left _ hmesh
    have h3 : 4*q*(3*W) ≤ 3*D := by
      rw [show 4*q*(3*W)=3*(4*q*W) by ac_rfl]
      exact Nat.mul_le_mul_left _ hwindow
    omega
  calc
    _ = (4*q*(2*H+3*W))*((2*U)*(2*U)) := by
      change (4*2*2)*(q*((2*H+3*W)*(U*U)))=_
      ac_rfl
    _ ≤ (5*D)*((3*D)*(3*D)) := Nat.mul_le_mul hm (Nat.mul_le_mul hu hu)
    _ = (5*3*3)*(D*D*D) := by ac_rfl
    _ = _ := rfl

theorem exact_joint_15over16 (D H L W E q : Nat) (cs : List Cell)
    (valid : TagsValid cs) (cap : ∀ h, h ∈ widths cs → h≤H)
    (hT1 : L≤span (widths cs)) (hT2 : span (widths cs)≤L+W)
    (hE1 : L≤E) (hE2 : E≤L+W)
    (hmesh : 4*q*H≤D) (hwindow : 4*q*W≤D) (hu : 2*(L+W)≤3*D) :
    16*q*cubed3 0 cs≤16*q*cube E+45*(D*D*D) ∧
    16*q*cube E≤16*q*cubed3 0 cs+45*(D*D*D) := by
  have h := joint_cube_bracket L W E H cs valid cap hT1 hT2 hE1 hE2
  have b := improvement_budget D H W (L+W) q hmesh hwindow hu
  rw [←Nat.mul_assoc] at b
  have h₁ := Nat.mul_le_mul_left (16*q) h.1
  have h₂ := Nat.mul_le_mul_left (16*q) h.2
  rw [Nat.mul_add] at h₁ h₂
  exact ⟨Nat.le_trans h₁ (Nat.add_le_add_left b _),
    Nat.le_trans h₂ (Nat.add_le_add_left b _)⟩


theorem cube_rescale (k x : Nat) : cube (k*x)=cube k*cube x := by
  simp only [cube]
  ac_rfl

theorem samples_rescale (k x : Nat) (cs : List Cell) :
    cubed3 (k*x) (rescale k cs)=cube k*cubed3 x cs := by
  induction cs generalizing x with
  | nil => exact (Nat.mul_zero _).symm
  | cons c tail ih =>
    obtain ⟨h,s⟩ := c
    change sample (k*x) (k*h) (k*s)+cubed3 (k*x+k*h) (rescale k tail)
      =cube k*(sample x h s+cubed3 (x+h) tail)
    rw [←Nat.mul_add k x h,ih,Nat.mul_add (cube k)]
    congr 1
    unfold sample
    rw [←Nat.mul_add k x s]
    unfold cube
    ac_rfl

theorem all_equal_cube_encodings {D E x y : Nat}
    {cs : List MixedRationalGrid.LocalCell} {ds es : List Cell}
    (r : MixedRationalGrid.Represents D cs ds)
    (s : MixedRationalGrid.Represents E cs es) (start : E*x=D*y) :
    cube E*cubed3 x ds=cube D*cubed3 y es := by
  rw [←samples_rescale,←samples_rescale,start,r.common_scale s]

#print axioms samples_rescale
#print axioms all_equal_cube_encodings
#print axioms cube_window_le
#print axioms joint_cube_bracket
#print axioms exact_joint_15over16
#print axioms cube_step
#print axioms right_endpoint_exact
#print axioms arbitrary_cell
#print axioms cube_telescopes
#print axioms mesh_signed_envelope
#print axioms doubled_mesh_leak
#print axioms mesh_leak
#print axioms mesh_cube_bound
#print axioms cube_cleared_8
#print axioms sharp_singleton
end ExactMesh.TaggedCubes
