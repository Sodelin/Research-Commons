import PairArithmetic
open PairArithmetic
set_option autoImplicit false
namespace TaggedAgreement

abbrev Cell := Nat × Nat
def span : List Cell → Nat
  | [] => 0
  | c::cs => c.1 + span cs
def valid (cap : Nat) : List Cell → Prop
  | [] => True
  | c::cs => c.2 ≤ c.1 ∧ c.1 ≤ cap ∧ valid cap cs
def tagged (f : Nat → Int) (off : Nat) : List Cell → Int
  | [] => 0
  | c::cs => (Int.ofNat c.1)*f (off+c.2)+tagged f (off+c.1) cs

def atoms (f : Nat → Int) (off : Nat) : Nat → Int
  | 0 => 0
  | n+1 => atoms f off n + f (off+n)

theorem atoms_split (f : Nat → Int) (off m n : Nat) :
    atoms f off (m+n)=atoms f off m+atoms f (off+m) n := by
  induction n with
  | zero => exact (Int.add_zero _).symm
  | succ n ih =>
    rw [Nat.add_succ,atoms,atoms,ih,Nat.add_assoc,asc]

theorem against_constant (f : Nat → Int) (off n : Nat) (v E : Int)
    (h : ∀ j, j<n → -E≤v-f (off+j) ∧ v-f (off+j)≤E) :
    -(Int.ofNat n*E)≤Int.ofNat n*v-atoms f off n ∧
       Int.ofNat n*v-atoms f off n≤Int.ofNat n*E := by
  induction n with
  | zero =>
    change -(0*E)≤0*v-0 ∧ 0*v-0≤0*E
    rw [zeroTimes,zeroTimes]
    exact ⟨Int.NonNeg.mk 0,Int.NonNeg.mk 0⟩
  | succ n ih =>
    have p := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have z := h n (Nat.lt_succ_self n)
    rw [atoms,next,next]
    exact combine p z

def localBound (f : Nat → Int) (cap : Nat) (E : Int) : Prop :=
  ∀ x y, x≤y+cap → y≤x+cap → -E≤f x-f y ∧ f x-f y≤E

theorem against_atoms (f : Nat → Int) (cap : Nat) (E : Int)
    (h : localBound f cap E) (cs : List Cell) (off : Nat) (hc : valid cap cs) :
    -(Int.ofNat (span cs)*E)≤tagged f off cs-atoms f off (span cs) ∧
    tagged f off cs-atoms f off (span cs)≤Int.ofNat (span cs)*E := by
  induction cs generalizing off with
  | nil =>
    change -(0*E)≤0-0 ∧ 0-0≤0*E
    rw [zeroTimes]
    exact ⟨Int.NonNeg.mk 0,Int.NonNeg.mk 0⟩
  | cons c cs ih =>
    obtain ⟨ct,cw,rest⟩ := hc
    have near {a b : Nat} (ha : a≤cap) : off+a≤off+b+cap :=
      Nat.le_trans (Nat.add_le_add_left ha off)
        (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    have p := against_constant f off c.1 (f (off+c.2)) E (fun j hj =>
      h (off+c.2) (off+j) (near (Nat.le_trans ct cw)) (near (Nat.le_trans (Nat.le_of_lt hj) cw)))
    have r := ih (off+c.1) rest
    have q := combine p r
    rw [←distributeLeft] at q
    rw [span,tagged,atoms_split]
    exact q

theorem independent_tagged_agreement (f : Nat → Int) (off P Q : Nat) (E F : Int)
    (hf : localBound f P E) (hg : localBound f Q F) (p q : List Cell)
    (hp : valid P p) (hq : valid Q q) (extent : span p=span q) :
    -(Int.ofNat (span p)*(E+F))≤tagged f off p-tagged f off q ∧
      tagged f off p-tagged f off q≤Int.ofNat (span p)*(E+F) := by
  have a := against_atoms f P E hf p off hp
  have b := against_atoms f Q F hg q off hq
  rw [←extent] at b
  rw [distribute]
  exact PairArithmetic.compare a b

#print axioms against_atoms
#print axioms independent_tagged_agreement
end TaggedAgreement

namespace TaggedAgreement
def scale (k : Nat) (cs : List Cell) : List Cell :=
  cs.map (fun c => (k*c.1,k*c.2))

theorem scale_span (k : Nat) (cs : List Cell) : span (scale k cs)=k*span cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [scale,List.map_cons,span] at *; rw [ih,Nat.mul_add]

theorem scale_valid (k cap : Nat) (cs : List Cell) (h : valid cap cs) :
    valid (k*cap) (scale k cs) := by
  induction cs with
  | nil => exact True.intro
  | cons c cs ih =>
    obtain ⟨a,b,hc⟩ := h
    exact ⟨Nat.mul_le_mul_left k a,Nat.mul_le_mul_left k b,ih hc⟩

theorem tagged_scale (f g : Nat → Int) (k : Nat) (H : Int)
    (readback : ∀ x, g (k*x)=H*f x) (p : List Cell) (off : Nat) :
    tagged g (k*off) (scale k p) = (Int.ofNat k*H)*tagged f off p := by
  induction p generalizing off with
  | nil => exact (Int.mul_zero _).symm
  | cons c p ih =>
    simp only [scale,List.map_cons,tagged]
    have htail := ih (off+c.1)
    unfold scale at htail
    rw [←Nat.mul_add,←Nat.mul_add,htail,readback, distribute (Int.ofNat k * H),wt]

#print axioms scale_valid
#print axioms tagged_scale
end TaggedAgreement
