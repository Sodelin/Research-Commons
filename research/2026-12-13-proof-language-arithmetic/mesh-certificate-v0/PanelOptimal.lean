import PanelDesign
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
namespace FreeProofAction.PanelDesign
open SuffixPanel (flag bits seek)
open SuffixRelabel (Label)
open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter)
open PowerPanel (distance Apart)
variable {n k j : Nat} {r d : Body}

inductive Result {X : Type} (P : X → Prop) : Type
  | found (x : X) (h : P x)
  | empty (g : ∀ x, ¬P x)

def resultTest {X : Type} {P : X → Prop} : Result P → Decidable (∃ x, P x)
  | .found x h => .isTrue ⟨x,h⟩
  | .empty g => .isFalse (fun z=>z.elim g)

def Search (X : Type) := ∀ P : X → Prop, (∀ x, Decidable (P x)) → Result P

def finite (n : Nat) : Search (Fin n) :=
  fun P test=>match seek P test with
  | ⟨some a,g⟩ => .found a g.1
  | ⟨none,t⟩ => .empty (fun a=>t a a.isLt)

def product {X Y : Type} (f : Search X) (g : Search Y) : Search (X × Y) :=
  fun P test=>
    let q (x : X) := g (fun y=>P (x,y)) (fun y=>test (x,y))
    match f (fun x=>∃ y, P (x,y)) (fun x=>resultTest (q x)) with
    | .found x e =>
      match q x with
      | .found y h => .found (x,y) h
      | .empty h => False.elim (e.elim h)
    | .empty h => .empty (fun z u=>h z.1 ⟨z.2,u⟩)

def optional {X : Type} (g : Search X) : Search (Option X) :=
  fun P test=>
    match test none with
    | .isTrue l => .found none l
    | .isFalse f =>
      match g (fun x=>P (some x)) (fun x=>test (some x)) with
      | .found x h => .found (some x) h
      | .empty h => .empty (fun z=> by cases z with | none => exact f | some a => exact h a)

def prepend {X : Type} (x : X) (z : Fin k → X) : Fin (k+1) → X
  | ⟨0,_⟩ => x
  | ⟨i+1,l⟩ => z ⟨i,Nat.lt_of_succ_lt_succ l⟩

-- Pointwise congruence avoids function extensionality.
def vectors {X : Type} (f : Search X) : (k : Nat) → (P : (Fin k → X) → Prop) →
    (∀ z, Decidable (P z)) → (∀ u v, (∀ i,u i=v i) → P u → P v) → Result P
  | 0,P,test,g => by
    let z : Fin 0 → X := fun i=>nomatch i
    match test z with
    | .isTrue h => exact .found z h
    | .isFalse h => exact .empty (fun v l=>h (g v z (fun i=>nomatch i) l))
  | k+1,P,test,g => by
    have ext (x : X) (u v : Fin k → X) (e : ∀ i,u i=v i) :
        P (prepend x u) → P (prepend x v) := by
      apply g
      rintro ⟨i,l⟩
      cases i with
      | zero => rfl
      | succ i => exact e _
    let q (x : X) := vectors f k (fun z=>P (prepend x z)) (fun z=>test _) (ext x)
    match f (fun x=>∃ z, P (prepend x z)) (fun x=>resultTest (q x)) with
    | .found x u =>
      match q x with
      | .found z h => exact .found (prepend x z) h
      | .empty h => exact False.elim (u.elim h)
    | .empty h =>
      apply Result.empty
      intro z l
      apply h (z ⟨0,Nat.succ_pos _⟩)
      refine ⟨fun i=>z i.succ,g _ _ ?_ l⟩
      rintro ⟨i,t⟩
      cases i <;> rfl

variable (s : Ready r d j) (h : Nat)

def check (p : Fin k → List (Letter r)) : Decidable (Apart s p h) := by
  by_cases small : count r d 0 j≤1
  · exact .isTrue (fun a b e=>False.elim (e (Fin.ext
      ((Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le a.isLt small))).trans
        (Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le b.isLt small))).symm))))
  · have l := Nat.lt_of_not_ge small
    let a : Label r d j := ⟨0,Nat.lt_trans Nat.zero_lt_one l⟩
    let b : Label r d j := ⟨1,l⟩
    have ne : a≠b := fun e=>Nat.ne_of_lt Nat.zero_lt_one (congrArg Fin.val e)
    have q := SuffixPrune.exact_min s p a b ne h
    if e : h≤SuffixPrune.minimum s p then exact .isTrue (q.mp e)
    else exact .isFalse (fun z=>e (q.mpr z))

def trial (k : Nat) : Result (fun p : Fin k → List (Letter r)=>Apart s p h) := by
  let tokens : Search (Token r d j) := optional (product (finite _) (finite _))
  have agree (u v : Fin k → Token r d j) (e : ∀ i,u i=v i)
      (g : Apart s (render s u) h) : Apart s (render s v) h := by
    intro a b ne
    rw [congruent s (render s u) (render s v) (fun i z=>by unfold render;rw [e i])]
    exact g _ _ ne
  match vectors tokens k (fun z=>Apart s (render s z) h)
      (fun z=>check s h (render s z)) agree with
  | .found z g => exact .found (render s z) g
  | .empty t =>
    apply Result.empty
    intro p g
    apply t (fun i=>pack s (p i))
    intro a b ne
    rw [exact_pack]
    exact g a b ne

#print axioms finite
#print axioms product
#print axioms optional
#print axioms vectors
#print axioms check
#print axioms trial

structure Design (s : Ready r d j) (h lo : Nat) where
  size : Nat
  words : Fin size → List (Letter r)
  valid : Apart s words h
  bound : size ≤ h*(count r d 0 j - 1)
  least : ∀ m, lo≤m → ∀ p : Fin m → List (Letter r), Apart s p h → size≤m

-- Test successively larger widths. At the endpoint the verified seed
-- suffices directly; no scan of the last width is needed.
def build : (lo fuel : Nat) → lo+fuel=h*(count r d 0 j - 1) → Design s h lo
  | lo,0,e => by
    refine ⟨_,seed s h,supplies s h,Nat.le_refl _,?_⟩
    intro m l _ _
    exact Nat.le_trans (Nat.le_of_eq e.symm) l
  | lo,t+1,e => by
    match trial s h lo with
    | .found p g =>
      exact ⟨lo,p,g,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e),fun _ l _ _=>l⟩
    | .empty g =>
      let z := build (lo+1) t (by rw [Nat.succ_add];exact e)
      refine ⟨z.size,z.words,z.valid,z.bound,?_⟩
      intro m l p f
      rcases Nat.eq_or_lt_of_le l with u|u
      · subst m;exact False.elim (g p f)
      exact z.least m u p f

def optimal := build s h 0 (h*(count r d 0 j - 1)) (Nat.zero_add _)

theorem least :
    Apart s (optimal s h).words h ∧
    (optimal s h).size ≤ h*(count r d 0 j - 1) ∧
    ∀ m, ∀ p : Fin m → List (Letter r), Apart s p h → (optimal s h).size≤m :=
  ⟨(optimal s h).valid,(optimal s h).bound,fun m=>(optimal s h).least m (Nat.zero_le _)⟩

def compile (r d : Body) (h : Nat) := optimal (SuffixPanel.compiled r d) h

theorem correction (t : Nat) :
    let z := optimal s (t+t+1)
    PowerPanel.Correct s z.words t (PowerPanel.recover s z.words t) ∧
    ∀ k, ∀ p : Fin k → List (Letter r), ∀ decode,
      PowerPanel.Correct s p t decode → z.size≤k :=
  ⟨PowerPanel.correct s _ t (optimal s _).valid,
    fun k p _ g=>(optimal s _).least k (Nat.zero_le _) p (PowerPanel.necessary s p t g)⟩

#print axioms build
#print axioms optimal
#print axioms least
#print axioms compile
#print axioms correction

#eval let z := compile .x (PrimeOrbit.body 2) 2
      (z.size,(List.finRange z.size).map
         (fun i=>(z.words i).reverse.map (fun u=>ActionPrimes.rank u.val)))
#eval ((compile .x .x 7).size,(compile .x (PrimeOrbit.body 5) 0).size)
end FreeProofAction.PanelDesign
