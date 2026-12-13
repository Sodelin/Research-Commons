import Std
set_option autoImplicit false
namespace DerivedTensor

structure RawLayout (S X : Type) where
  agree : S → X → X → Prop
  perSite : ∀ s, Equivalence (agree s)
  separate : ∀ x y, (∀ s, agree s x y) → x=y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, agree s x (f s)

def coordinates (S : Type) (A : S → Type) : RawLayout S (∀ s, A s) where
  agree s x y := x s=y s
  perSite _ := ⟨fun _ => rfl, fun h=>h.symm, fun h k=>h.trans k⟩
  separate _ _ h := funext h
  glue _ f := ⟨fun s=>f s s, fun _=>rfl⟩

theorem glue_unique {S X : Type} (L : RawLayout S X) (f : S → X)
    (x y : X) (hx : ∀ s, L.agree s x (f s))
    (hy : ∀ s, L.agree s y (f s)) : x=y :=
  L.separate x y (fun s => (L.perSite s).trans (hx s) ((L.perSite s).symm (hy s)))

def productLayout {S X Y : Type} (L : RawLayout S X) (M : RawLayout S Y) :
    RawLayout S (X×Y) where
  agree s x y := L.agree s x.1 y.1 ∧ M.agree s x.2 y.2
  perSite s := ⟨fun x=>⟨(L.perSite s).refl x.1,(M.perSite s).refl x.2⟩,
      fun h=>⟨(L.perSite s).symm h.1,(M.perSite s).symm h.2⟩,
      fun h k=>⟨(L.perSite s).trans h.1 k.1,(M.perSite s).trans h.2 k.2⟩⟩
  separate x y h := Prod.ext (L.separate x.1 y.1 (fun s=>(h s).1))
                            (M.separate x.2 y.2 (fun s=>(h s).2))
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 (fun s=>(f s).1)
    obtain ⟨y,hy⟩ := M.glue a.2 (fun s=>(f s).2)
    exact ⟨(x,y), fun s=>⟨hx s,hy s⟩⟩

def outer {X Y : Type} (T : X→Int) (U : Y→Int) (i : X×Y) : Int := T i.1*U i.2
theorem outer_assoc {X Y Z : Type} (T : X→Int) (U : Y→Int) (V : Z→Int)
    (x : X) (y : Y) (z : Z) :
    outer (outer T U) V ((x,y),z) = outer T (outer U V) (x,(y,z)) :=
  Int.mul_assoc _ _ _

def copyWire (i j : Nat) : Int := if i=j then 1 else 0
def contractCopy (T : Nat→Int) (j : Nat) : Nat→Int
  | 0 => 0
  | n+1 => contractCopy T j n + T n * copyWire n j

theorem contract_copy (T : Nat→Int) (j n : Nat) :
    contractCopy T j n = if j<n then T j else 0 := by
  induction n with
  | zero => simp [contractCopy]
  | succ n ih =>
    rw [contractCopy, ih]
    by_cases he : n=j
    · subst j
      simp [copyWire]
    · by_cases h : j<n
      · have hh : j<n+1 := by omega
        simp [copyWire,he,h,hh]
      · have hh : ¬ j<n+1 := by omega
        simp [copyWire,he,h,hh]

#print axioms coordinates
#print axioms glue_unique
#print axioms productLayout
#print axioms outer_assoc
#print axioms contract_copy
def contract (T k : Nat→Int) : Nat→Int
  | 0 => 0
  | n+1 => contract T k n + T n*k n

theorem local_divisibility (d : Int) (T k : Nat→Int) (n : Nat)
    (h : ∀ i, i<n → d∣T i) : d∣contract T k n := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    simp [contract]
  | succ n ih =>
    rw [contract]
    apply Int.dvd_add
    · exact ih (fun i hi=>h i (by omega))
    · obtain ⟨q,hq⟩ := h n (by omega)
      exact ⟨q*k n,by rw [hq,Int.mul_assoc]⟩

theorem combined_multiplicity (p x y : Int) (r s : Nat)
    (hx : p^r∣x) (hy : p^s∣y) : p^(r+s)∣x*y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  have powers (t : Nat) : p^(r+t)=p^r*p^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [← Nat.add_assoc, Int.pow_succ p (r+t),Int.pow_succ p t,ih]; ac_rfl
  rw [ha,hb,powers s]
  ac_rfl

#print axioms local_divisibility
#print axioms combined_multiplicity
end DerivedTensor
