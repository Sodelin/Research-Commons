import FreeReflection
import LocalTagOscillation0235
set_option autoImplicit false
namespace CoefficientPole.MonotoneMeshImage0305
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open RationalDensity (Graph)
open MixedMesh (Read)
open StepMesh (Grid)
open FreeSeam (Block)
open RelationalTail (Sep)
open AdjacentSplice (Same)

def Monotone (f : Value → Value) (a b : Value) : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b → le x y → le (f x) (f y)

def FineMap (f : Value → Value) (a b : Value) (i j : Int) : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b → Near i x y → Near j (f x) (f y)

theorem spotBetween {x y t p : Value} {j : Int} (J : 0<j)
    (U : Near j x t) (V : Near j y t) (L : le x p) (R : le p y) : Near j p t :=
  ⟨fun S => U.1 (CutMesh.left J L S),fun S => V.2 (CutMesh.right J R S)⟩

/-- The image tag need not have an inverse at every point in the image
    cell. Nearness to the two image endpoints implies nearness throughout
    the cell. This works even when the monotone map collapses a cell. -/
theorem imageSpot {f : Value → Value} {G H : Graph} {a b x y t : Value} {i j : Int}
    (J : 0<j) (M : Monotone f a b) (F : FineMap f a b i j)
    (X : InWindow x a b) (Y : InWindow y a b) (T : InWindow t a b)
    (U : Near i x t) (V : Near i y t)
    {w : Value} (W : H (f t) w) :
    MixedMesh.Spot H (f a) (f b) j (f x) (f y) w := by
  have AB := Spike.Stack.transV X.1 X.2
  have A : InWindow a a b := ⟨SignedOrderCore.refl _,AB⟩
  have B : InWindow b a b := ⟨AB,SignedOrderCore.refl _⟩
  exact ⟨f t,M a t A T T.1,M t b T B T.2,W,fun p L R =>
    spotBetween J (F x t X T U) (F y t Y T V) L R⟩

/-- Direct image of a mixed tagged mesh under an arbitrary controlled
    monotone map. No error claim is made about its sums; they retain
    the actual image cell widths. -/
theorem push {f : Value → Value} {G H : Graph} {a b x y w : Value} {i j : Int}
    (I : 0<i) (J : 0<j) (M : Monotone f a b) (F : FineMap f a b i j)
    (T : ∀ t z, G t z → ∃ v, H (f t) v)
    (X : InWindow x a b) (Y : InWindow y a b) (B : Block G a b i x y w) :
    ∃ z, Block H (f a) (f b) j (f x) (f y) z := by
  obtain ⟨g,R⟩ := B
  induction R with
  | @leaf x y w XY S P =>
    obtain ⟨t,AT,TB,GT,NT⟩ := P
    obtain ⟨v,V⟩ := T t w GT
    have Q : Near i x y := ⟨S,fun H => Int.not_le_of_gt (RelationalTail.pos I H) XY⟩
    exact ⟨_,⟨Grid.leaf (M x y X Y XY) (F x y X Y Q).1,Read.leaf
      (imageSpot (G:=G) J M F X Y ⟨AT,TB⟩ (NT x (SignedOrderCore.refl _) XY)
        (NT y XY (SignedOrderCore.refl _)) V)⟩⟩
  | @join x t y u v g h _ _ L R =>
    have P : InWindow t a b := ⟨Spike.Stack.transV X.1 (StepMesh.ordered g),
      Spike.Stack.transV (StepMesh.ordered h) Y.2⟩
    obtain ⟨p,P'⟩ := L X P
    obtain ⟨q,Q'⟩ := R P Y
    exact ⟨_,FreeSeam.join P' Q'⟩

#print axioms spotBetween
#print axioms imageSpot
#print axioms push
end CoefficientPole.MonotoneMeshImage0305
