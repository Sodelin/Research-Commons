import LiftedGraphSections0543
set_option autoImplicit false
namespace FreeGraphTransport0543
open LiftedGraphSections0543
universe u v w
variable {I : Type u} {F : I → Type v} {E : I → I → Type w}
variable {i j k : I}
structure EdgeReads (F : I → Type v) (E : I → I → Type w) where
  apply : ∀ {i j}, E i j → F i → F j
  unapply : ∀ {i j}, E i j → F j → F i
  cancelL : ∀ {i j} (e : E i j) (x : F i), unapply e (apply e x) = x
  cancelR : ∀ {i j} (e : E i j) (y : F j), apply e (unapply e y) = y
inductive Signed (E : I → I → Type w) : I → I → Type (max u w)
  | fwd {i j} : E i j → Signed E i j
  | back {i j} : E j i → Signed E i j
def reverseStep : Signed E i j → Signed E j i
  | .fwd e => .back e
  | .back e => .fwd e
def step (A : EdgeReads F E) : Signed E i j → F i → F j
  | .fwd e => A.apply e
  | .back e => A.unapply e
inductive Walk (E : I → I → Type w) : I → I → Type (max u w)
  | nil (i : I) : Walk E i i
  | cons {i j k} : Signed E i j → Walk E j k → Walk E i k
def append {i j k : I} : Walk E i j → Walk E j k → Walk E i k
  | .nil _, q => q
  | .cons e p, q => .cons e (append p q)
def reversal {i j : I} : Walk E i j → Walk E j i
  | .nil i => .nil i
  | .cons e p => append (reversal p) (.cons (reverseStep e) (.nil _))
def read (A : EdgeReads F E) {i j : I} : Walk E i j → F i → F j
  | .nil _, x => x
  | .cons e p, x => read A p (step A e x)
theorem readAppend (A : EdgeReads F E) (p : Walk E i j) (q : Walk E j k) (x : F i) :
    read A (append p q) x = read A q (read A p x) := by
  induction p with
  | nil => rfl
  | cons e p ih => exact ih q (step A e x)
theorem reverseReads (A : EdgeReads F E) (p : Walk E i j) :
    ∀ y : F j, read A p (read A (reversal p) y) = y := by
  induction p with
  | nil => exact fun _ => rfl
  | cons e p ih =>
    intro y
    change read A p (step A e (read A (append (reversal p) (.cons (reverseStep e) (.nil _))) y)) = y
    rw [readAppend]
    have C : ∀ z, step A e (step A (reverseStep e) z) = z := by
      intro z
      cases e with
      | fwd e => exact A.cancelR e z
      | back e => exact A.cancelL e z
    exact (congrArg (read A p) (C _)).trans (ih y)
def packet (A : EdgeReads F E) : Transport.{u,v,max u w} I F where
  Path := Walk E
  id := Walk.nil
  append := append
  reverse := reversal
  carry := read A
  atId := fun _ _ => rfl
  atAppend := readAppend A
  undo := reverseReads A
theorem pathBased (A : EdgeReads F E) {o : I} (routes : ∀ i, Walk E o i) (x : F o) :
    (∃ s : ∀ i, F i, IsSection (packet A) s ∧ s o = x) ↔
      ∀ p : Walk E o o, read A p x = x :=
  existsIff (T:=packet A) (o:=o) routes x
#print axioms readAppend
#print axioms reverseReads
#print axioms pathBased
end FreeGraphTransport0543
