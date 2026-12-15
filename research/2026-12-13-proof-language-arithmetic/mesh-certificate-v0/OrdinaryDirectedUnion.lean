import OrdinaryFreeSeam
set_option autoImplicit false
namespace OrdinaryDirectedUnion
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Supply Cauchy Late Sep Lower Upper)
open SignedOrderCore PairArithmetic
variable {ι : Type} {a b : Value}

def Includes (G H : Graph) := ∀ t v,G t v → H t v
def Directed (F : ι → Graph) := ∀ i j,∃ k, Includes (F i) (F k) ∧ Includes (F j) (F k)
def union (F : ι → Graph) : Graph := fun t v=>∃ i,F i t v

theorem lift {G H : Graph} (f : Includes G H) {k : Int} {a b v : Value}
    (p : Sum G k a b v) : Sum H k a b v := by
  induction p with
  | leaf p q r s t => exact .leaf p q r s (f _ _ t)
  | join _ _ r s => exact .join r s

theorem capture (F : ι → Graph) (d : Directed F) {k : Int} {x y v : Value} :
    Sum (union F) k x y v ↔ ∃ i,Sum (F i) k x y v := by
  constructor
  · intro p
    induction p with
    | leaf xy f l r e =>
      obtain ⟨i,h⟩ := e
      exact ⟨i,.leaf xy f l r h⟩
    | join _ _ l r =>
      obtain ⟨i,m⟩ := l
      obtain ⟨j,n⟩ := r
      obtain ⟨k,u,v⟩ := d i j
      exact ⟨k,.join (lift u m) (lift v n)⟩
  rintro ⟨i,p⟩
  exact lift (fun _ _ h=>⟨i,h⟩) p

theorem capture_late (F : ι → Graph) (d : Directed F) (n : Nat) (v : Value) :
    Late (ordinary (union F) a b) n v ↔ ∃ i,Late (ordinary (F i) a b) n v := by
  constructor
  · rintro ⟨k,l,p⟩
    obtain ⟨i,q⟩ := (capture F d).mp p
    exact ⟨i,k,l,q⟩
  rintro ⟨i,k,l,p⟩
  exact ⟨k,l,(capture F d).mpr ⟨i,p⟩⟩

def Uniform (F : ι → Graph) (a b : Value) :=
  ∀ j : Int,0<j → ∃ n : Nat,∀ i u v,
    Late (ordinary (F i) a b) n u → Late (ordinary (F i) a b) n v → ¬Sep j v u

/-- Uniform precision is essential: the same depth must work in every
    stage, not an independently chosen depth per stage. -/
theorem cauchy_iff (F : ι → Graph) (d : Directed F) :
    Cauchy (ordinary (union F) a b) ↔ Uniform F a b := by
  constructor
  · intro c j hj
    obtain ⟨n,h⟩ := c j hj
    exact ⟨n,fun i x y u v=>h x y ((capture_late F d n x).mpr ⟨i,u⟩)
      ((capture_late F d n y).mpr ⟨i,v⟩)⟩
  intro c j hj
  obtain ⟨n,h⟩ := c j hj
  refine ⟨n,?_⟩
  intro x y u v
  obtain ⟨i,k,m,p⟩ := (capture_late F d n x).mp u
  obtain ⟨q,l,r,s⟩ := (capture_late F d n y).mp v
  obtain ⟨t,f,g⟩ := d i q
  exact h t x y ⟨k,m,lift f p⟩ ⟨l,r,lift g s⟩

theorem supplied (F : ι → Graph) (i : ι) (s : Supply (ordinary (F i) a b)) :
    Supply (ordinary (union F) a b) := by
  intro n
  obtain ⟨v,k,j,p⟩ := s n
  exact ⟨v,k,j,lift (fun _ _ h=>⟨i,h⟩) p⟩

theorem cut_iff (F : ι → Graph) (d : Directed F) (i : ι) (s : Supply (ordinary (F i) a b)) :
    Integrates (union F) a b ↔ Uniform F a b :=
  ⟨fun h=>(cauchy_iff F d).mp (MixedCriterion.law h.2),
    fun h=>⟨supplied F i s,CleanCut.cut (supplied F i s) ((cauchy_iff F d).mpr h)⟩⟩

/-- No choice of per-stage witness depths occurs in the cut tests either. -/
theorem tests (F : ι → Graph) (d : Directed F) (p : Value) :
    (Lower (ordinary (union F) a b) p ↔
      ∃ j : Int,0<j ∧ ∃ n,∀ i v,Late (ordinary (F i) a b) n v → Sep j p v) ∧
    (Upper (ordinary (union F) a b) p ↔
      ∃ j : Int,0<j ∧ ∃ n,∀ i v,Late (ordinary (F i) a b) n v → Sep j v p) := by
  constructor <;> constructor
  · rintro ⟨j,h,n,r⟩
    exact ⟨j,h,n,fun i v p=>r v ((capture_late F d n v).mpr ⟨i,p⟩)⟩
  · rintro ⟨j,h,n,r⟩
    exact ⟨j,h,n,fun v p=>let ⟨i,t⟩ := (capture_late F d n v).mp p;r i v t⟩
  · rintro ⟨j,h,n,r⟩
    exact ⟨j,h,n,fun i v p=>r v ((capture_late F d n v).mpr ⟨i,p⟩)⟩
  · rintro ⟨j,h,n,r⟩
    exact ⟨j,h,n,fun v p=>let ⟨i,t⟩ := (capture_late F d n v).mp p;r i v t⟩

#print axioms lift
#print axioms capture
#print axioms capture_late
#print axioms cauchy_iff
#print axioms supplied
#print axioms cut_iff
#print axioms tests
end OrdinaryDirectedUnion

