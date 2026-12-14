import Init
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
  | zero => simp [atoms]
  | succ n ih =>
    rw [Nat.add_succ,atoms,atoms,ih,Nat.add_assoc,Int.add_assoc]

private theorem join {x y z w A B : Int}
    (a : -A ≤ x-y ∧ x-y ≤ A) (b : -B ≤ z-w ∧ z-w ≤ B) :
    -(A+B) ≤ x+z-(y+w) ∧ x+z-(y+w) ≤ A+B := by
  have e : x+z-(y+w) = (x-y)+(z-w) := by
    rw [←Int.sub_sub,←Int.add_sub_assoc (x-y),Int.sub_eq_add_neg (a:=x+z),
      Int.sub_eq_add_neg (a:=x),Int.add_right_comm x z]
  rw [e,Int.neg_add]
  exact ⟨Int.add_le_add a.1 b.1,Int.add_le_add a.2 b.2⟩

theorem against_constant (f : Nat → Int) (off n : Nat) (v E : Int)
    (h : ∀ j, j<n → -E≤v-f (off+j) ∧ v-f (off+j)≤E) :
    -(Int.ofNat n*E)≤Int.ofNat n*v-atoms f off n ∧
       Int.ofNat n*v-atoms f off n≤Int.ofNat n*E := by
  induction n with
  | zero => simp [atoms]
  | succ n ih =>
    have p := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have z := h n (Nat.lt_succ_self n)
    simp only [atoms]
    rw [show Int.ofNat (n+1)=Int.ofNat n+1 from Int.natCast_succ n]
    simp only [Int.add_mul,Int.one_mul]
    exact join p z

def localBound (f : Nat → Int) (cap : Nat) (E : Int) : Prop :=
  ∀ x y, x≤y+cap → y≤x+cap → -E≤f x-f y ∧ f x-f y≤E

theorem against_atoms (f : Nat → Int) (cap : Nat) (E : Int)
    (h : localBound f cap E) (cs : List Cell) (off : Nat) (hc : valid cap cs) :
    -(Int.ofNat (span cs)*E)≤tagged f off cs-atoms f off (span cs) ∧
    tagged f off cs-atoms f off (span cs)≤Int.ofNat (span cs)*E := by
  induction cs generalizing off with
  | nil => simp [span,tagged,atoms]
  | cons c cs ih =>
    obtain ⟨ct,cw,rest⟩ := hc
    have p := against_constant f off c.1 (f (off+c.2)) E (fun j hj =>
      h (off+c.2) (off+j) 
        ((Nat.add_assoc off j cap).symm ▸ Nat.add_le_add_left (Nat.le_trans (Nat.le_trans ct cw) (Nat.le_add_left _ j)) off)
        ((Nat.add_assoc off c.2 cap).symm ▸ Nat.add_le_add_left (Nat.le_trans (Nat.le_trans (Nat.le_of_lt hj) cw) (Nat.le_add_left _ c.2)) off))
    have r := ih (off+c.1) rest
    simp only [span,tagged,atoms_split]
    rw [show Int.ofNat (c.1+span cs)=Int.ofNat c.1+Int.ofNat (span cs) from Int.natCast_add _ _]
    simp only [Int.add_mul]
    exact join p r

theorem independent_tagged_agreement (f : Nat → Int) (off P Q : Nat) (E F : Int)
    (hf : localBound f P E) (hg : localBound f Q F) (p q : List Cell)
    (hp : valid P p) (hq : valid Q q) (extent : span p=span q) :
    -(Int.ofNat (span p)*(E+F))≤tagged f off p-tagged f off q ∧
      tagged f off p-tagged f off q≤Int.ofNat (span p)*(E+F) := by
  have a := against_atoms f P E hf p off hp
  have b := against_atoms f Q F hg q off hq
  rw [←extent] at b
  rw [Int.mul_add]
  have l := Int.neg_le_neg b.2
  have u := Int.neg_le_neg b.1
  rw [Int.neg_sub] at l
  rw [Int.neg_sub,Int.neg_neg] at u
  have i := Int.add_le_add a.1 l
  have j := Int.add_le_add a.2 u
  rw [←Int.add_sub_assoc, Int.sub_add_cancel] at i j
  rw [Int.neg_add]
  exact ⟨i,j⟩

#print axioms against_atoms
#print axioms independent_tagged_agreement
end TaggedAgreement

namespace TaggedAgreement
def scale (k : Nat) (cs : List Cell) : List Cell :=
  cs.map (fun c => (k*c.1,k*c.2))

theorem scale_span (k : Nat) (cs : List Cell) : span (scale k cs)=k*span cs := by
  induction cs with
  | nil => simp [scale,span]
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
  | nil => simp [scale,tagged]
  | cons c p ih =>
    simp only [scale,List.map_cons,tagged]
    have htail := ih (off+c.1)
    unfold scale at htail
    rw [←Nat.mul_add,←Nat.mul_add,htail,readback,
      show Int.ofNat (k*c.1)=Int.ofNat k*Int.ofNat c.1 from Int.natCast_mul _ _,Int.mul_add]
    congr 1
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

#print axioms scale_valid
#print axioms tagged_scale
end TaggedAgreement
