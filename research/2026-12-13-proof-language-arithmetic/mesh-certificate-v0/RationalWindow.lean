import RationalCaps
set_option autoImplicit false
namespace RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}

open CutHost (Point)
open ClosureTag (Inside Adheres)
open OrdinaryTag (ordinary)
open RealWindow (readings Span)
open RelationalTail (Supply Lower Upper)
open CutShape (IsCut)
open CutAudit (lt)
open RationalDensity (Graph Uniform Dense)
variable {s : Tree} {f : Form} {G : Graph} {T V X Y Z : Point} {p q t : Value}


open AdjacentSplice (delta)
open WindowSlope (area)
open OrdinaryTag (Sum)
open GaugeBalls (low high)
variable {H : Graph} {i j : Int} {v u : Value}

open MixedMesh (stage)
private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)



open RelationalTail (Late lower_cutoff)
variable {l r : Value}

def reserve (k : Int) := 2*(2*(2*(2*k)))
def accuracy (a b : Value) (f : Form) (k : Int) := reserve k * bound a b f
def depth (a b : Value) (f : Form) (k : Int) :=
  (resolution a b f (reserve k) + 2*(2*k)).toNat
def approx (a b : Value) (f : Form) (k : Int) := innerRule a b f (reserve k)
def Snap (X : Point) (k : Int) (l r : Value) := X.L l ∧ X.U r ∧ ¬Sep k l r

theorem available (X : Point) (hk : 0<k) : ∃ l r, Snap X k l r := by
  obtain ⟨_,a⟩ := X.left
  obtain ⟨_,b⟩ := X.right
  exact CutMesh.narrow X.core a b hk

private theorem dbl (hk : 0<k) : 0<2*k := mulPos (positive 1) hk
theorem exact_precision (h : Safe a b f) (hk : 0<k) : 0<accuracy a b f k :=
  mulPos (dbl (dbl (dbl (dbl hk)))) (bounded h).1

private theorem eventually_in (d : Snap X k l r) :
    ∃ n, ∀ v, Late (RealGrid.guess X) n v → le l v ∧ le v r := by
  obtain ⟨i,p⟩ := RealGrid.left d.1
  obtain ⟨j,q⟩ := RealGrid.right d.2.1
  exact ⟨i+j,fun v h => ⟨weak (p v (lower_cutoff (Nat.le_add_right _ _) h)),
    weak (q v (lower_cutoff (Nat.le_add_left _ _) h))⟩⟩

theorem all_readings (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y)
    (c : Snap X (accuracy a b f k) l x) (d : Snap Y (accuracy a b f k) y r)
    (t : Late (readings G a b X Y) (depth a b f k) v) :
    Near (2*k) (approx a b f k x y) v := by
  obtain ⟨j,hj,S,s,n,w⟩ := t
  have h4 := dbl (dbl hk)
  have ht := exact_precision h hk
  have hm := resolves ab h (k:=reserve k) (dbl (dbl h4))
  let D := resolution a b f (reserve k) + 2*(2*k)
  obtain ⟨p,i,u⟩ := both hm h4
  have big : D ≤ stage j := by
    apply tri _ (stageLe hj)
    change D≤Int.ofNat D.toNat + 1
    rw [recast (n:=D) p]
    exact weak (show D<D+1 from refl _)
  obtain ⟨m,z⟩ := RealGrid.synchronize s (positive j) n
  obtain ⟨i₁,m₁⟩ := eventually_in c
  obtain ⟨i₂,m₂⟩ := eventually_in d
  obtain ⟨p,q,_,_,ap,_,qb,px,qy,_,_⟩ := RealWindow.edges g.1 e (m+(i₁+i₂))
  obtain ⟨w',sw,block⟩ := z p q (lower_cutoff (Nat.le_add_right _ _) px)
    (lower_cutoff (Nat.le_add_right _ _) qy)
  obtain ⟨lp,pX⟩ := m₁ p (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) px)
  obtain ⟨Yq,qr⟩ := m₂ q (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) qy)
  have a1 := trim (x:=x) (y:=y) ab h h4 g (tri i big) ap qb pX Yq
    (fun bad => c.2.2 (CutMesh.left ht lp bad)) (fun bad => d.2.2 (CutMesh.right ht qr bad)) block
  have a2 := clip h4 (tri u big) (w w' sw)
  exact ⟨fun bad => (RelationalTail.split bad w').elim a1.1 a2.2,
    fun bad => (RelationalTail.split bad w').elim a2.1 a1.2⟩

theorem represented (ab : lt a b) (h : Safe a b f) (hk : 0<k) (g : Samples G a b f)
    (e : Span a b X Y)
    (c : Snap X (accuracy a b f k) l x) (d : Snap Y (accuracy a b f k) y r) :
    Bracket k hk (approx a b f k x y) (readings G a b X Y) := by
  have close := fun v => all_readings (v:=v) ab h hk g e c d
  obtain ⟨lo,hi⟩ := sides (approx a b f k x y) hk
  exact ⟨⟨_,dbl hk,depth a b f k,fun u z =>
      (RelationalTail.split lo u).resolve_right (close u z).2⟩,
    ⟨_,dbl hk,depth a b f k,fun u z =>
      (RelationalTail.split hi u).resolve_left (close u z).1⟩⟩

theorem certified_window (ab : lt a b) (cert : verify a b s f=true) (hk : 0<k)
    (e : Span a b X Y) :
    (∃ l x, Snap X (accuracy a b f k) l x) ∧
    (∃ y r, Snap Y (accuracy a b f k) y r) ∧
    ∀ l x y r, Snap X (accuracy a b f k) l x → Snap Y (accuracy a b f k) y r →
      Bracket k hk (approx a b f k x y) (readings (graph f) a b X Y) := by
  have p := exact_precision (sound cert) hk
  exact ⟨available X p,available Y p,fun _ _ _ _ c d => represented ab (sound cert) hk (full a b f) e c d⟩

#print axioms available
#print axioms exact_precision
#print axioms all_readings
#print axioms represented
#print axioms certified_window
end RationalProgram
