import MasonOrdinaryProduct
set_option autoImplicit false
namespace CoefficientPole.PolynomialPacking

variable {C : Type}

def Similar (A : Rules C) (p q : Series C) : Prop := ∀ i,A.eq (p i) (q i)

local notation:50 p " ≋[" A "] " q => Similar A p q

def sum (A : Rules C) (p q : Series C) : Series C := fun i=>A.add (p i) (q i)

structure Laws (A : Rules C) where
  one : Series C
  unit : ∀ p, mul A one p ≋[A] p
  assoc : ∀ p q r, mul A (mul A p q) r ≋[A] mul A p (mul A q r)
  commute : ∀ p q, mul A p q ≋[A] mul A q p
  dist : ∀ p q r, mul A p (sum A q r) ≋[A] sum A (mul A p q) (mul A p r)
  addCongr : ∀ {p q r s : Series C}, (p ≋[A] q) → (r ≋[A] s) → sum A p r ≋[A] sum A q s
  mulCongr : ∀ {p q r s : Series C}, (p ≋[A] q) → (r ≋[A] s) → mul A p r ≋[A] mul A q s

variable {A : Rules C}

private theorem sim_refl (p : Series C) : p ≋[A] p := fun _=>A.refl _
private theorem sim_symm {p q : Series C} (h : p ≋[A] q) : q ≋[A] p := fun i=>A.sym (h i)
private theorem sim_trans {p q r : Series C} (h : p ≋[A] q) (k : q ≋[A] r) : p ≋[A] r :=
  fun i=>A.chain (h i) (k i)

local instance : Trans (Similar A) (Similar A) (Similar A) where
  trans := sim_trans

private theorem distribute_left (L : Laws A) (p q r : Series C) :
    mul A (sum A p q) r ≋[A] sum A (mul A p r) (mul A q r) := by
  calc
    mul A (sum A p q) r ≋[A] mul A r (sum A p q) := L.commute _ _
    _ ≋[A] sum A (mul A r p) (mul A r q) := L.dist _ _ _
    _ ≋[A] sum A (mul A p r) (mul A q r) := L.addCongr (L.commute _ _) (L.commute _ _)

private theorem shuffle_product (L : Laws A) (a b c d : Series C) :
    mul A (mul A a b) (mul A c d) ≋[A] mul A (mul A a c) (mul A b d) := by
  have h : mul A (mul A a b) c ≋[A] mul A (mul A a c) b :=
    sim_trans (L.assoc a b c) (sim_trans (L.mulCongr (sim_refl a) (L.commute b c))
      (sim_symm (L.assoc a c b)))
  calc
    mul A (mul A a b) (mul A c d) ≋[A] mul A (mul A (mul A a b) c) d :=
      sim_symm (L.assoc _ _ _)
    _ ≋[A] mul A (mul A (mul A a c) b) d := L.mulCongr h (sim_refl d)
    _ ≋[A] mul A (mul A a c) (mul A b d) := L.assoc _ _ _

structure Divisor (A : Rules C) (p f : Series C) where
  cofactor : Series C
  exact : f ≋[A] mul A p cofactor

structure Bezout (L : Laws A) (p q : Series C) where
  u : Series C
  v : Series C
  exact : sum A (mul A p u) (mul A q v) ≋[A] L.one

def packPair (L : Laws A) {p q f : Series C} (b : Bezout L p q)
    (l : Divisor A p f) (r : Divisor A q f) : Divisor A (mul A p q) f := by
  refine ⟨sum A (mul A b.u r.cofactor) (mul A b.v l.cofactor),?_⟩
  calc
    f ≋[A] mul A L.one f := sim_symm (L.unit f)
    _ ≋[A] mul A (sum A (mul A p b.u) (mul A q b.v)) f :=
      L.mulCongr (sim_symm b.exact) (sim_refl f)
    _ ≋[A] sum A (mul A (mul A p b.u) f) (mul A (mul A q b.v) f) :=
      distribute_left L _ _ _
    _ ≋[A] sum A (mul A (mul A p b.u) (mul A q r.cofactor))
                 (mul A (mul A q b.v) (mul A p l.cofactor)) :=
      L.addCongr (L.mulCongr (sim_refl _) r.exact) (L.mulCongr (sim_refl _) l.exact)
    _ ≋[A] sum A (mul A (mul A p q) (mul A b.u r.cofactor))
                 (mul A (mul A q p) (mul A b.v l.cofactor)) :=
      L.addCongr (shuffle_product L _ _ _ _) (shuffle_product L _ _ _ _)
    _ ≋[A] sum A (mul A (mul A p q) (mul A b.u r.cofactor))
                 (mul A (mul A p q) (mul A b.v l.cofactor)) :=
      L.addCongr (sim_refl _) (L.mulCongr (L.commute _ _) (sim_refl _))
    _ ≋[A] mul A (mul A p q) (sum A (mul A b.u r.cofactor) (mul A b.v l.cofactor)) :=
      sim_symm (L.dist _ _ _)

def splitPair (L : Laws A) {p q f : Series C} (proof : Divisor A (mul A p q) f) :
    Divisor A p f × Divisor A q f :=
  ⟨⟨mul A q proof.cofactor,sim_trans proof.exact (L.assoc _ _ _)⟩,
    ⟨mul A p proof.cofactor,sim_trans proof.exact
      (sim_trans (L.mulCongr (L.commute _ _) (sim_refl _)) (L.assoc _ _ _))⟩⟩

inductive PackTree (L : Laws A) : Series C→Type where
  | leaf (p : Series C) : PackTree L p
  | fork {p q : Series C} : PackTree L p→PackTree L q→Bezout L p q→PackTree L (mul A p q)

def Receipts {L : Laws A} {p : Series C} (bundle : PackTree L p) (f : Series C) : Type :=
  match bundle with
  | .leaf p => Divisor A p f
  | .fork l r _ => Receipts l f × Receipts r f

def pack {L : Laws A} {p : Series C} (bundle : PackTree L p) {f : Series C}
    (receipts : Receipts bundle f) : Divisor A p f :=
  match bundle with
  | .leaf _ => receipts
  | .fork l r b => packPair L b (pack l receipts.1) (pack r receipts.2)

def unpack {L : Laws A} {p : Series C} (bundle : PackTree L p) {f : Series C}
    (certificate : Divisor A p f) : Receipts bundle f :=
  match bundle with
  | .leaf _ => certificate
  | .fork l r _ =>
    let split := splitPair L certificate
    ⟨unpack l split.1,unpack r split.2⟩

theorem pack_iff {L : Laws A} {p f : Series C} (bundle : PackTree L p) :
    Nonempty (Receipts bundle f) ↔ Nonempty (Divisor A p f) :=
  ⟨fun ⟨x⟩=>⟨pack bundle x⟩,fun ⟨x⟩=>⟨unpack bundle x⟩⟩

#print axioms packPair
#print axioms splitPair
#print axioms pack
#print axioms unpack
#print axioms pack_iff
end CoefficientPole.PolynomialPacking

