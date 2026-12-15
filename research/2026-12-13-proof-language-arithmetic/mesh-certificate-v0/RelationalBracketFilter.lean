import IntrinsicDerivedFTC
set_option autoImplicit false
namespace RelationalBracketFilter
open ModulusZone (Value)
open RationalDensity (Graph Dense Band)
open CutHost (Point rat)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
variable {a b : Value} {G : Graph} {T : Point}

structure Row where
  left : Value
  right : Value
  low : Value
  high : Value

def Admits (r : Row) (x v : Value) : Prop :=
  lt r.left x → lt x r.right → le r.low v ∧ le v r.high

def head (G : Graph) (rows : Nat → Row) (n : Nat) : Graph :=
  fun x v=>G x v ∧ ∀ i, i<n → Admits (rows i) x v

def all (G : Graph) (rows : Nat → Row) : Graph :=
  fun x v=>G x v ∧ ∀ i, Admits (rows i) x v

def Shrinks (rows : Nat → Row) (T : Point) : Prop :=
  ∀ p q, T.L p → T.U q → ∃ n, ∀ i, n≤i → le p (rows i).left ∧ le (rows i).right q

def OutputBands (rows : Nat → Row) (T : Point) : Prop :=
  ∀ k : Int, 0<k → ∃ i, T.L (rows i).left ∧ T.U (rows i).right ∧
    ¬Sep k (rows i).low (rows i).high

def Escape (rows : Nat → Row) (a b : Value) : Prop :=
  ∀ t p q, le a t → le t b → lt p t → lt t q →
    ∃ x l u n, le a x ∧ le x b ∧ le p l ∧ le u q ∧ lt l x ∧ lt x u ∧
      ∀ y, lt l y → lt y u → ∀ i, n≤i → ¬(lt (rows i).left y ∧ lt y (rows i).right)

theorem escape (ab : lt a b) {rows : Nat → Row} (s : Shrinks rows T) : Escape rows a b := by
  intro t p q at' tb pt tq
  have inside : Inside a b (rat t) :=
    ⟨fun _ h=>TubePatch.smaller h at',fun _ h=>TubePatch.larger tb h⟩
  obtain ⟨x,y,ax,px,xy,yq,yb⟩ := Spike.Stack.slit (CutHost.embed.mpr ab) inside pt tq
  cases CutHost.cotrans (CutHost.embed.mpr xy) T with
  | inl e =>
    obtain ⟨k,xk,kt⟩ := e
    obtain ⟨j,tj⟩ := T.right
    obtain ⟨n,h⟩ := s k j kt tj
    obtain ⟨u,uy,uk,v⟩ := BoundedSeam.smaller y k
    have xu : lt x u := v.elim (fun e=>e.symm ▸ xy) (fun e=>e.symm ▸ xk)
    obtain ⟨v,vu,xv⟩ := (rat x).core.right _ xu
    refine ⟨v,x,u,n,Spike.Stack.transV (weak ax) (weak xv),
      Spike.Stack.transV (weak vu) (Spike.Stack.transV uy (weak yb)),px,Spike.Stack.transV uy yq,
      xv,vu,?_⟩
    intro z _ zu i ni w
    exact noLt (Spike.Stack.transV (Spike.Stack.transV (weak zu) uk) (h i ni).1) w.1
  | inr e =>
    obtain ⟨k,tk,ky⟩ := e
    obtain ⟨j,tj⟩ := T.left
    obtain ⟨n,h⟩ := s j k tj tk
    have ub : lt y b := yb
    have bnd : ∃ u, le x u ∧ le k u ∧ (u=x ∨ u=k) := by
      by_cases f : x.v*k.d < k.v*x.d
      · exact ⟨k,weak f,refl _,.inr rfl⟩
      exact ⟨x,refl _,order f,.inl rfl⟩
    obtain ⟨u,xu,ku,v⟩ := bnd
    have uy : lt u y := v.elim (fun e=>e.symm ▸ xy) (fun e=>e.symm ▸ ky)
    obtain ⟨v,uv,vy⟩ := (rat y).core.left _ uy
    refine ⟨v,u,y,n,Spike.Stack.transV (weak ax) (Spike.Stack.transV xu (weak uv)),
      Spike.Stack.transV (weak vy) (weak ub),Spike.Stack.transV px xu,yq,uv,vy,?_⟩
    intro z uz _ i ni w
    exact noLt (Spike.Stack.transV (h i ni).2 (Spike.Stack.transV ku (weak uz))) w.2

theorem dense {rows : Nat → Row} (e : Escape rows a b)
    (d : ∀ n,Dense (head G rows n) a b) : Dense (all G rows) a b := by
  intro t p q at' tb pt tq
  obtain ⟨x,l,u,n,ax,xb,pl,uq,lx,xu,h⟩ := e t p q at' tb pt tq
  obtain ⟨z,v,az,zb,lz,zu,g,f⟩ := d n x l u ax xb lx xu
  refine ⟨z,v,az,zb,TubePatch.larger pl lz,TubePatch.smaller zu uq,g,?_⟩
  intro i il ir
  cases Nat.lt_or_ge i n with
  | inl hh => exact f i hh il ir
  | inr hh => exact False.elim (h z lz zu i hh ⟨il,ir⟩)

theorem thin {rows : Nat → Row} (o : OutputBands rows T) :
    WindowFTC.ThinAt (all G rows) a b T := by
  intro k hk
  obtain ⟨i,l,u,small⟩ := o k hk
  exact ⟨_,_,⟨_,_,l,u,fun _ _ _ _ lx xu g=>g.2 i lx xu⟩,small⟩

theorem intrinsic {rows : Nat → Row} (g : Integrates G a b) (t : Inside a b T)
    (s : Shrinks rows T) (d : ∀ n,Dense (head G rows n) a b) (o : OutputBands rows T) :
    ∃ V, WindowFTC.Limit G a b T V ∧
      ∀ W, IntrinsicDerivedFTC.RationalLimit G a b T W → CutHost.Same V W := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  exact IntrinsicDerivedFTC.reference g (fun _ _ h=>h.1) (dense (escape ab s) d)
    t (thin o)

#print axioms escape
#print axioms dense
#print axioms thin
#print axioms intrinsic
end RelationalBracketFilter
