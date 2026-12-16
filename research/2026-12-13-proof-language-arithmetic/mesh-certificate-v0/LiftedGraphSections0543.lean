set_option autoImplicit false
namespace LiftedGraphSections0543
universe u v w
structure Transport (I : Type u) (F : I → Type v) where
  Path : I → I → Type w
  id : ∀ i, Path i i
  append : ∀ {i j k}, Path i j → Path j k → Path i k
  reverse : ∀ {i j}, Path i j → Path j i
  carry : ∀ {i j}, Path i j → F i → F j
  atId : ∀ i (x : F i), carry (id i) x = x
  atAppend : ∀ {i j k} (p : Path i j) (q : Path j k) (x : F i),
    carry (append p q) x = carry q (carry p x)
  undo : ∀ {i j} (p : Path i j) (y : F j), carry p (carry (reverse p) y) = y
variable {I : Type u} {F : I → Type v}
def IsSection (T : Transport.{u,v,w} I F) (s : ∀ i, F i) : Prop :=
  ∀ i j (p : T.Path i j), T.carry p (s i) = s j
def LoopFix (T : Transport.{u,v,w} I F) (o : I) (x : F o) : Prop :=
  ∀ p : T.Path o o, T.carry p x = x
def fill (T : Transport.{u,v,w} I F) {o : I} (route : ∀ i, T.Path o i) (x : F o) :
    ∀ i, F i := fun i => T.carry (route i) x
theorem sameLift {T : Transport.{u,v,w} I F} {o i : I} {x : F o}
    (h : LoopFix T o x) (p q : T.Path o i) : T.carry p x = T.carry q x := by
  have E := h (T.append p (T.reverse q))
  rw [T.atAppend] at E
  exact (T.undo q (T.carry p x)).symm.trans (congrArg (T.carry q) E)
theorem validFill {T : Transport.{u,v,w} I F} {o : I} {x : F o}
    (h : LoopFix T o x) (route : ∀ i, T.Path o i) :
    IsSection T (fill T route x) ∧ fill T route x o = x := by
  refine ⟨?_,h (route o)⟩
  intro i j p
  exact (T.atAppend (route i) p x).symm.trans (sameLift h (T.append (route i) p) (route j))
theorem fromSection {T : Transport.{u,v,w} I F} {o : I} {s : ∀ i, F i} {x : F o}
    (h : IsSection T s) (base : s o = x) : LoopFix T o x := by
  intro p
  rw [←base]
  exact h o o p
theorem uniquePointwise {T : Transport.{u,v,w} I F} {o : I} (route : ∀ i, T.Path o i)
    {s r : ∀ i, F i} (S : IsSection T s) (R : IsSection T r) (B : s o = r o) :
    ∀ i, s i = r i :=
  fun i => (S o i (route i)).symm.trans ((congrArg (T.carry (route i)) B).trans (R o i (route i)))
theorem existsIff {T : Transport.{u,v,w} I F} {o : I} (route : ∀ i, T.Path o i) (x : F o) :
    (∃ s : ∀ i, F i, IsSection T s ∧ s o = x) ↔ LoopFix T o x :=
  ⟨fun ⟨_,v,b⟩ => fromSection v b,fun h => ⟨fill T route x,validFill h route⟩⟩
theorem allIndependentIff {T : Transport.{u,v,w} I F} {o : I} :
    (∀ x : F o, LoopFix T o x) ↔
      ∀ i (p q : T.Path o i) (x : F o), T.carry p x = T.carry q x :=
  ⟨fun h _ p q x => sameLift (h x) p q,
   fun h x p => (h o p (T.id o) x).trans (T.atId o x)⟩
def twist (p : Bool) : Option Bool → Option Bool
  | none => none
  | some b => some (if p then !b else b)
def fixture : Transport Unit (fun _ => Option Bool) where
  Path _ _ := Bool
  id _ := false
  append p q := p ^^ q
  reverse p := p
  carry := twist
  atId := by intro _ x; cases x <;> rfl
  atAppend := by intro _ _ _ p q x; cases p <;> cases q <;> cases x with
    | none => rfl
    | some b => cases b <;> rfl
  undo := by intro _ _ p x; cases p <;> cases x with
    | none => rfl
    | some b => cases b <;> rfl
theorem oneNotAll : (∃ s : Unit → Option Bool, IsSection fixture s ∧ s ()=none) ∧
    ¬LoopFix fixture () (some false) :=
  ⟨(existsIff (T:=fixture) (o:=()) (fun _ => false) none).mpr (fun p => by cases p <;> rfl),
   fun h => Bool.noConfusion (Option.some.inj (h true))⟩
#print axioms sameLift
#print axioms validFill
#print axioms uniquePointwise
#print axioms existsIff
#print axioms allIndependentIff
#print axioms oneNotAll
end LiftedGraphSections0543
