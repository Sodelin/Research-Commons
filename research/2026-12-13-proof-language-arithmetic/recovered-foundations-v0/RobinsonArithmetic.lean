import Init
set_option autoImplicit false

namespace Robinson1949

/-- Robinson's sign multiplication, as an exact subtraction identity on Nat.
    It also handles zero because the subtraction is truncated there. -/
theorem minusOne_mul_minusOne {m u v : Nat}
    (hu : m ∣ u+1) (hv : m ∣ v+1) : m ∣ u*v-1 := by
  have hp : m ∣ (u+1)*(v+1) :=
    Nat.dvd_trans hu (Nat.dvd_mul_right _ _)
  have hsum : m ∣ (u+1)+(v+1) := Nat.dvd_add hu hv
  have h := Nat.dvd_sub hp hsum
  have he : (u+1)*(v+1)-((u+1)+(v+1))=u*v-1 := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  rw [he] at h
  exact h

theorem minusOne_four_factors {m a b x y : Nat}
    (hx : m ∣ a*x+1) (hy : m ∣ b*y+1) : m ∣ a*b*x*y-1 := by
  have h := minusOne_mul_minusOne hx hy
  have he : (a*x)*(b*y)=a*b*x*y := by ac_rfl
  rw [he] at h
  exact h

/-- Specialized lcm eliminator used at each coprime pair. -/
theorem lcm_of_coprime {a b : Nat} (h : a.gcd b=1) : a.lcm b=a*b := by
  have he := Nat.gcd_mul_lcm a b
  rw [h,Nat.one_mul] at he
  exact he

theorem coprime_pair_product {c x y : Nat} (hx : c.gcd x=1) (hy : c.gcd y=1) :
    c.gcd (x*y)=1 := by
  have hh := Nat.gcd_mul_dvd_mul_gcd c x y
  rw [hx,hy,Nat.one_mul] at hh
  exact Nat.eq_one_of_dvd_one hh

/-- The coprime formula is expressed by divisibility alone; in the intended
    positive carrier the universal quantifiers range over positive inputs. -/
def CoprimeDvd (a b : Nat) : Prop :=
  ∀ d, d∣a → d∣b → ∀ z, d∣z

theorem coprime_dvd_iff (a b : Nat) : CoprimeDvd a b ↔ a.gcd b=1 := by
  constructor
  · intro h
    exact Nat.eq_one_of_dvd_one (h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b) 1)
  · intro h d ha hb z
    have hd := Nat.dvd_gcd ha hb
    rw [h] at hd
    rw [Nat.eq_one_of_dvd_one hd]
    exact Nat.one_dvd _

/-- lcm graph as equality of common-multiple predicates (no order used). -/
def LCMDvd (a b c : Nat) : Prop := ∀ z, (a∣z ∧ b∣z) ↔ c∣z

theorem lcm_dvd_iff (a b c : Nat) : LCMDvd a b c ↔ c=a.lcm b := by
  constructor
  · intro h
    have h₁ : c ∣ a.lcm b := (h _).mp ⟨Nat.dvd_lcm_left a b,Nat.dvd_lcm_right a b⟩
    have h₂ := (h c).mpr (Nat.dvd_refl c)
    exact Nat.dvd_antisymm h₁ (Nat.lcm_dvd h₂.1 h₂.2)
  · intro h z
    rw [h]
    exact ⟨fun h' => Nat.lcm_dvd h'.1 h'.2,
      fun h' => ⟨Nat.dvd_trans (Nat.dvd_lcm_left a b) h',
        Nat.dvd_trans (Nat.dvd_lcm_right a b) h'⟩⟩

/-- Positivity guards only implement the positive sorts in the source formula.
    They do not assert that numeric order is a primitive in that formula. -/
structure Ready (a b c x y m : Nat) : Prop where
  x_pos : 0<x
  y_pos : 0<y
  m_pos : 0<m
  ax : a.gcd x=1
  byCoprime : b.gcd y=1
  cx : c.gcd x=1
  cy : c.gcd y=1
  xy : x.gcd y=1
  congX : m ∣ Nat.succ (a.lcm x)
  congY : m ∣ Nat.succ (b.lcm y)

def UnitBranch (a b c : Nat) : Prop :=
  ∀ z, 0<z → a∣z ∧ b∣z ∧ c∣z

def TestBranch (a b c : Nat) : Prop :=
  ∀ x y m, Ready a b c x y m →
    ∃ u, 0<u ∧ m∣u ∧ Nat.succ u=c.lcm (x.lcm y)

def RobinsonProduct (a b c : Nat) : Prop :=
  UnitBranch a b c ∨ TestBranch a b c

theorem ready_modular {a b c x y m : Nat} (h : Ready a b c x y m) :
    m ∣ a*x+1 ∧ m ∣ b*y+1 := by
  have hx := h.congX
  have hy := h.congY
  rw [lcm_of_coprime h.ax] at hx
  rw [lcm_of_coprime h.byCoprime] at hy
  exact ⟨hx,hy⟩

theorem test_last_lcm {a b c x y m : Nat} (h : Ready a b c x y m) :
    c.lcm (x.lcm y)=c*(x*y) := by
  rw [lcm_of_coprime h.xy,lcm_of_coprime (coprime_pair_product h.cx h.cy)]

/-- Entire forward implication of the printed formula, including the
    exceptional unit disjunct and positive predecessor requirement. -/
theorem product_forward {a b c : Nat} (ha : 0<a) (hb : 0<b) (he : a*b=c) :
    RobinsonProduct a b c := by
  by_cases hc : c=1
  · apply Or.inl
    have a1 : a=1 := Nat.eq_one_of_dvd_one
      (he.trans hc ▸ Nat.dvd_mul_right a b)
    have b1 : b=1 := Nat.eq_one_of_dvd_one
      (he.trans hc ▸ Nat.dvd_mul_left b a)
    intro z _
    rw [a1,b1,hc]
    exact ⟨Nat.one_dvd _,Nat.one_dvd _,Nat.one_dvd _⟩
  · apply Or.inr
    intro x y m hh
    obtain ⟨hx,hy⟩ := ready_modular hh
    have hdvd := minusOne_four_factors hx hy
    have hAssoc : a*b*x*y=c*(x*y) := by rw [← he,Nat.mul_assoc]
    rw [hAssoc] at hdvd
    have hc0 : 0<c := he ▸ Nat.mul_pos ha hb
    have hcp : 1<c := by omega
    have hxy := Nat.mul_pos hh.x_pos hh.y_pos
    have hcp' : 1<c*(x*y) := Nat.lt_of_lt_of_le hcp (Nat.le_mul_of_pos_right c hxy)
    refine ⟨c*(x*y)-1, by omega, hdvd, ?_⟩
    rw [test_last_lcm hh]
    exact Nat.sub_add_cancel (Nat.le_of_lt hcp')

#print axioms minusOne_mul_minusOne
#print axioms minusOne_four_factors
#print axioms coprime_dvd_iff
#print axioms lcm_dvd_iff
#print axioms product_forward
end Robinson1949


namespace Robinson1949

/-- Elementary cancellation of the common test factor using one inverselike
    residue. This avoids assuming CRT or introducing integers in the proof. -/
theorem residue_gap_one_side {m p q t : Nat} (hq : 0<q) (ht : 0<t)
    (hp : m ∣ p*t-1) (hqD : m ∣ q*t-1) : m ∣ p-q := by
  have hqt : 0<q*t := Nat.mul_pos hq ht
  have hgap := Nat.dvd_sub hp hqD
  have he : (p*t-1)-(q*t-1)=(p-q)*t := by
    rw [Nat.mul_sub_right_distrib]
    omega
  rw [he] at hgap
  have hG : m ∣ ((p-q)*t)*q := Nat.dvd_trans hgap (Nat.dvd_mul_right _ _)
  have hh : ((p-q)*t)*q=(p-q)*(q*t) := by ac_rfl
  rw [hh] at hG
  have hB : m ∣ (p-q)*(q*t-1) := Nat.dvd_trans hqD (Nat.dvd_mul_left _ _)
  have h := Nat.dvd_sub hG hB
  have hx : q*t-(q*t-1)=1 := by omega
  rw [← Nat.mul_sub_left_distrib,hx,Nat.mul_one] at h
  exact h

theorem test_forces_modular_equality {a b c x y m : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (htest : TestBranch a b c) (h : Ready a b c x y m) :
    m ∣ a*b-c ∧ m ∣ c-a*b := by
  obtain ⟨hx,hy⟩ := ready_modular h
  have hp := minusOne_four_factors hx hy
  rw [Nat.mul_assoc (a*b) x y] at hp
  obtain ⟨u,_,hu,hsucc⟩ := htest x y m h
  rw [test_last_lcm h] at hsucc
  have hq : m ∣ c*(x*y)-1 := by
    rw [← hsucc,Nat.succ_sub_one]
    exact hu
  exact ⟨residue_gap_one_side hc (Nat.mul_pos h.x_pos h.y_pos) hp hq,
    residue_gap_one_side (Nat.mul_pos ha hb) (Nat.mul_pos h.x_pos h.y_pos) hq hp⟩

theorem no_test_at_unit {a b : Nat} : ¬ TestBranch a b 1 := by
  intro h
  have h1 : Ready a b 1 1 1 1 := {
    x_pos := by decide
    y_pos := by decide
    m_pos := by decide
    ax := Nat.gcd_one_right _
    byCoprime := Nat.gcd_one_right _
    cx := by decide
    cy := by decide
    xy := by decide
    congX := Nat.one_dvd _
    congY := Nat.one_dvd _
  }
  obtain ⟨u,hu,_,he⟩ := h 1 1 1 h1
  rw [Nat.lcm_one_right,Nat.lcm_one_right] at he
  omega

/-- One modulus greater than the two fixed factors already decides equality.
    The variable x,y can be much larger; their size is not a premise. -/
theorem test_reverse_at_large_modulus {a b c x y m : Nat}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hLarge : a*b+c<m) (htest : TestBranch a b c)
    (h : Ready a b c x y m) : a*b=c := by
  obtain ⟨hp,hq⟩ := test_forces_modular_equality ha hb hc htest h
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro hd
    have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hd) hp
    omega
  · apply Nat.le_of_not_gt
    intro hd
    have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hd) hq
    omega

/-- Sole missing reverse premise: construct a positive coprime x,y pair
    satisfying the literal test conditions at some sufficiently large modulus.
    The source obtains arbitrarily large such moduli by congruence selection. -/
def ReadyAbove (a b c : Nat) : Prop :=
  ∀ N, ∃ x y m, N<m ∧ Ready a b c x y m

theorem reverse_from_readyAbove {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (selection : c≠1 → ReadyAbove a b c)
    (h : RobinsonProduct a b c) : a*b=c := by
  rcases h with hu | ht
  · obtain ⟨h₁,h₂,h₃⟩ := hu 1 (by decide)
    rw [Nat.eq_one_of_dvd_one h₁,Nat.eq_one_of_dvd_one h₂,Nat.eq_one_of_dvd_one h₃]
  · have hc1 : c≠1 := by
      intro he
      rw [he] at ht
      exact no_test_at_unit ht
    obtain ⟨x,y,m,hm,hready⟩ := selection hc1 (a*b+c)
    exact test_reverse_at_large_modulus ha hb hc hm ht hready

theorem equivalence_from_readyAbove {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (selection : c≠1 → ReadyAbove a b c) :
    (a*b=c) ↔ RobinsonProduct a b c :=
  ⟨product_forward ha hb,reverse_from_readyAbove ha hb hc selection⟩

#print axioms residue_gap_one_side
#print axioms test_forces_modular_equality
#print axioms no_test_at_unit
#print axioms test_reverse_at_large_modulus
#print axioms equivalence_from_readyAbove
end Robinson1949


namespace Robinson1949

theorem gcd_succ_multiple {p D : Nat} (hp : p∣D) (u : Nat) : p.gcd (1+D*u)=1 := by
  let d := p.gcd (1+D*u)
  have hd : d∣p := Nat.gcd_dvd_left _ _
  have hdu : d∣D*u := Nat.dvd_trans hd (Nat.dvd_trans hp (Nat.dvd_mul_right _ _))
  have hds : d∣1+D*u := Nat.gcd_dvd_right _ _
  have hdiv := Nat.dvd_sub hds hdu
  have he : 1+D*u-D*u=1 := Nat.add_sub_cancel_right ..
  rw [he] at hdiv
  exact Nat.eq_one_of_dvd_one hdiv

/-- A nonnegative complement to r modulo D, without integers or CRT. -/
def shift (D r : Nat) : Nat := 1+D+(D-1)*r

theorem shift_add {D : Nat} (hD : 0<D) (r : Nat) :
    r+shift D r=1+D*(r+1) := by
  have hsum : (D-1)*r+r=D*r := by
    calc
      (D-1)*r+r=(D-1)*r+1*r := by rw [Nat.one_mul]
      _ = ((D-1)+1)*r := (Nat.add_mul ..).symm
      _ = D*r := by rw [Nat.sub_add_cancel hD]
  unfold shift
  rw [Nat.mul_succ]
  omega

theorem lifted_is_succ_multiple {D : Nat} (hD : 0<D) (r T : Nat) :
    r+(1+D*T)*shift D r=1+D*(r+1+T*shift D r) := by
  calc
    r+(1+D*T)*shift D r=(r+shift D r)+D*(T*shift D r) := by
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      rw [Nat.add_assoc]
    _ = 1+D*(r+1+T*shift D r) := by
      rw [shift_add hD]
      simp only [Nat.mul_add,Nat.add_assoc]

theorem congruent_add_mul {m a r : Nat} (he : a*r+1=m) (k : Nat) :
    a*(r+m*k)+1=m*(1+a*k) := by
  calc
    a*(r+m*k)+1=(a*r+1)+m*(a*k) := by
      rw [Nat.mul_add]
      ac_rfl
    _ = m*(1+a*k) := by rw [he,Nat.mul_add,Nat.mul_one]

/-- The first selected x gives an explicit inverse of m modulo x. Adjust its
    representative by x(D-a) to make it an inverse modulo D*x as well. -/
theorem lift_inverse {m D T x q a : Nat} (hm : m=1+D*T)
    (ha : a≤D) (hq : m*q=1+a*x) :
    m*(q+x*(D-a))=1+(D*x)*(1+T*(D-a)) := by
  let d := D-a
  have had : a+d=D := Nat.add_sub_of_le ha
  have hc : a+m*d=D*(1+T*d) := by
    rw [hm,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  change m*(q+x*d)=1+(D*x)*(1+T*d)
  calc
    m*(q+x*d)=1+x*(a+m*d) := by
      rw [Nat.mul_add,hq,Nat.mul_add]
      ac_rfl
    _ = 1+(D*x)*(1+T*d) := by
      rw [hc]
      ac_rfl

/-- More explicit than the paper's residue-class existence step: all witnesses
    are constructed using natural multiplication and successor; no generic CRT
    or noncomputable choice is needed in the metatheoretic proof. -/
theorem readyAbove_constructive {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ReadyAbove a b c := by
  intro N
  let D := a*b*c
  let T := N+1
  let m := 1+D*T
  let x₀ := b*c*T
  let y₀ := a*c*T
  let t := shift D x₀
  let x := x₀+m*t
  let q := 1+a*t
  let v := q+x*(D-a)
  let H := D*x
  let s := shift H y₀
  let y := y₀+m*(v*s)
  have hD : 0<D := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hda : a∣D := Nat.dvd_trans (Nat.dvd_mul_right a b) (Nat.dvd_mul_right (a*b) c)
  have hdb : b∣D := Nat.dvd_trans (Nat.dvd_mul_left b a) (Nat.dvd_mul_right (a*b) c)
  have hdc : c∣D := Nat.dvd_mul_left c (a*b)
  have haD := Nat.le_of_dvd hD hda
  have hx0 : a*x₀+1=m := by
    dsimp only [x₀,m,D]
    ac_rfl
  have hy0 : b*y₀+1=m := by
    dsimp only [y₀,m,D]
    ac_rfl
  have hX : x=1+D*(x₀+1+T*t) := lifted_is_succ_multiple hD x₀ T
  have hxp : 0<x := by rw [hX]; omega
  have hxEq : a*x+1=m*q := congruent_add_mul hx0 t
  have hv : m*v=1+H*(1+T*(D-a)) :=
    lift_inverse (rfl : m=1+D*T) haD (by rw [← hxEq,Nat.add_comm])
  have hHY : 0<H := Nat.mul_pos hD hxp
  have hY : y=1+H*(y₀+1+(1+T*(D-a))*s) := by
    change y₀+m*(v*s)=_
    rw [← Nat.mul_assoc,hv]
    exact lifted_is_succ_multiple hHY y₀ (1+T*(D-a))
  have hyp : 0<y := by rw [hY]; omega
  have hyEq : b*y+1=m*(1+b*(v*s)) := congruent_add_mul hy0 (v*s)
  have gax : a.gcd x=1 := by rw [hX]; exact gcd_succ_multiple hda _
  have gcx : c.gcd x=1 := by rw [hX]; exact gcd_succ_multiple hdc _
  have gby : b.gcd y=1 := by
    rw [hY]
    exact gcd_succ_multiple (Nat.dvd_trans hdb (Nat.dvd_mul_right D x)) _
  have gcy : c.gcd y=1 := by
    rw [hY]
    exact gcd_succ_multiple (Nat.dvd_trans hdc (Nat.dvd_mul_right D x)) _
  have gxy : x.gcd y=1 := by
    rw [hY]
    exact gcd_succ_multiple (Nat.dvd_mul_left x D) _
  have hmx : m ∣ Nat.succ (a.lcm x) := by
    rw [lcm_of_coprime gax]
    exact ⟨q,hxEq⟩
  have hmy : m ∣ Nat.succ (b.lcm y) := by
    rw [lcm_of_coprime gby]
    exact ⟨1+b*(v*s),hyEq⟩
  have hml : N<m := by
    have hl : T≤D*T := Nat.le_mul_of_pos_left T hD
    dsimp only [m,T] at hl ⊢
    omega
  exact ⟨x,y,m,hml,⟨hxp,hyp,Nat.lt_of_le_of_lt (Nat.zero_le _) hml,
    gax,gby,gcx,gcy,gxy,hmx,hmy⟩⟩

/-- Printed multiplication graph over positive Nat: fully reconstructed. -/
theorem product_iff {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a*b=c ↔ RobinsonProduct a b c :=
  equivalence_from_readyAbove ha hb hc (fun _ => readyAbove_constructive ha hb hc)

#print axioms gcd_succ_multiple
#print axioms shift_add
#print axioms lift_inverse
#print axioms readyAbove_constructive
#print axioms product_iff
end Robinson1949


namespace Robinson1949

/-- Expanding these macros exposes only successor and divisibility as
    arithmetic symbols. The 0<n tests implement the already-positive sort. -/
def DvdReady (a b c x y m : Nat) : Prop :=
  0<x ∧ 0<y ∧ 0<m ∧
  CoprimeDvd a x ∧ CoprimeDvd b y ∧ CoprimeDvd c x ∧ CoprimeDvd c y ∧
  CoprimeDvd x y ∧
  ∃ ax byVal, LCMDvd a x ax ∧ LCMDvd b y byVal ∧
    m ∣ Nat.succ ax ∧ m ∣ Nat.succ byVal

def DvdPred (c x y m : Nat) : Prop :=
  ∃ u xy full, 0<u ∧ m∣u ∧ LCMDvd x y xy ∧ LCMDvd c xy full ∧
    Nat.succ u=full

def DvdProduct (a b c : Nat) : Prop :=
  UnitBranch a b c ∨ ∀ x y m, DvdReady a b c x y m → DvdPred c x y m

theorem dvdReady_iff {a b c x y m : Nat} :
    DvdReady a b c x y m ↔ Ready a b c x y m := by
  constructor
  · rintro ⟨hp,hyp,hmp,ax,byC,cx,cy,xy,⟨u,v,hu,hv,hmu,hmv⟩⟩
    have eu := (lcm_dvd_iff a x u).mp hu
    have ev := (lcm_dvd_iff b y v).mp hv
    rw [eu] at hmu
    rw [ev] at hmv
    exact ⟨hp,hyp,hmp,(coprime_dvd_iff a x).mp ax,
      (coprime_dvd_iff b y).mp byC,(coprime_dvd_iff c x).mp cx,
      (coprime_dvd_iff c y).mp cy,(coprime_dvd_iff x y).mp xy,hmu,hmv⟩
  · intro h
    exact ⟨h.x_pos,h.y_pos,h.m_pos,(coprime_dvd_iff a x).mpr h.ax,
      (coprime_dvd_iff b y).mpr h.byCoprime,(coprime_dvd_iff c x).mpr h.cx,
      (coprime_dvd_iff c y).mpr h.cy,(coprime_dvd_iff x y).mpr h.xy,
      ⟨a.lcm x,b.lcm y,(lcm_dvd_iff _ _ _).mpr rfl,
        (lcm_dvd_iff _ _ _).mpr rfl,h.congX,h.congY⟩⟩

theorem dvdPred_iff {c x y m : Nat} :
    DvdPred c x y m ↔ ∃ u,0<u ∧ m∣u ∧ Nat.succ u=c.lcm (x.lcm y) := by
  constructor
  · rintro ⟨u,xy,full,hu,hmu,hxy,hh,he⟩
    have ex := (lcm_dvd_iff x y xy).mp hxy
    have ef := (lcm_dvd_iff c xy full).mp hh
    exact ⟨u,hu,hmu,by rw [he,ef,ex]⟩
  · rintro ⟨u,hu,hmu,he⟩
    exact ⟨u,x.lcm y,c.lcm (x.lcm y),hu,hmu,
      (lcm_dvd_iff _ _ _).mpr rfl,(lcm_dvd_iff _ _ _).mpr rfl,he⟩

theorem dvdProduct_graph_iff (a b c : Nat) :
    DvdProduct a b c ↔ RobinsonProduct a b c := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun x y m hr => dvdPred_iff.mp (h x y m (dvdReady_iff.mpr hr)))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun x y m hr => dvdPred_iff.mpr (h x y m (dvdReady_iff.mp hr)))

theorem product_via_successor_dvd {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a*b=c ↔ DvdProduct a b c :=
  (product_iff ha hb hc).trans (dvdProduct_graph_iff _ _ _).symm

/-- The prior addition decoder (Robinson Theorem 1.1) used by Theorem 1.2. -/
theorem sum_from_successor_products {a b c : Nat} (hc : 0<c) :
    a+b=c ↔ Nat.succ (a*c)*Nat.succ (b*c)=Nat.succ ((c*c)*Nat.succ (a*b)) := by
  change a+b=c ↔ (a*c+1)*(b*c+1)=(c*c)*(a*b+1)+1
  have hl : (a*c+1)*(b*c+1)=1+(a+b)*c+(a*b)*(c*c) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    ac_rfl
  have hr : (c*c)*(a*b+1)+1=1+c*c+(a*b)*(c*c) := by
    simp only [Nat.mul_add,Nat.mul_one]
    ac_rfl
  rw [hl,hr]
  exact ⟨fun h => by rw [h],fun h => Nat.mul_right_cancel hc
    (Nat.add_left_cancel (Nat.add_right_cancel h))⟩

def DvdSum (a b c : Nat) : Prop :=
  ∃ ac bc ab cc v, 0<ac ∧ 0<bc ∧ 0<ab ∧ 0<cc ∧ 0<v ∧
    DvdProduct a c ac ∧ DvdProduct b c bc ∧
    DvdProduct a b ab ∧ DvdProduct c c cc ∧
    DvdProduct cc (Nat.succ ab) v ∧
    DvdProduct (Nat.succ ac) (Nat.succ bc) (Nat.succ v)

theorem sum_via_successor_dvd {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a+b=c ↔ DvdSum a b c := by
  constructor
  · intro h
    have h₁ := Nat.mul_pos ha hc
    have h₂ := Nat.mul_pos hb hc
    have h₃ := Nat.mul_pos ha hb
    have h₄ := Nat.mul_pos hc hc
    have h₅ := Nat.mul_pos h₄ (Nat.succ_pos (a*b))
    refine ⟨a*c,b*c,a*b,c*c,(c*c)*Nat.succ (a*b),h₁,h₂,h₃,h₄,h₅,
      (product_via_successor_dvd ha hc h₁).mp rfl,
      (product_via_successor_dvd hb hc h₂).mp rfl,
      (product_via_successor_dvd ha hb h₃).mp rfl,
      (product_via_successor_dvd hc hc h₄).mp rfl,
      (product_via_successor_dvd h₄ (Nat.succ_pos _) h₅).mp rfl,
      (product_via_successor_dvd (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)).mp
        ((sum_from_successor_products hc).mp h)⟩
  · rintro ⟨ac,bc,ab,cc,v,h₁,h₂,h₃,h₄,h₅,g₁,g₂,g₃,g₄,g₅,g₆⟩
    have e₁ := (product_via_successor_dvd ha hc h₁).mpr g₁
    have e₂ := (product_via_successor_dvd hb hc h₂).mpr g₂
    have e₃ := (product_via_successor_dvd ha hb h₃).mpr g₃
    have e₄ := (product_via_successor_dvd hc hc h₄).mpr g₄
    have e₅ := (product_via_successor_dvd h₄ (Nat.succ_pos _) h₅).mpr g₅
    have e₆ := (product_via_successor_dvd (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)).mpr g₆
    rw [← e₁,← e₂,← e₅,← e₄,← e₃] at e₆
    exact (sum_from_successor_products hc).mpr e₆

#print axioms dvdReady_iff
#print axioms product_via_successor_dvd
#print axioms sum_from_successor_products
#print axioms sum_via_successor_dvd
end Robinson1949
