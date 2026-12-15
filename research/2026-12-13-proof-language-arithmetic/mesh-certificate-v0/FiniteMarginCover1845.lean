import SignedQuotientDirected1835
import SparseQuotientDirected1840
import CanonicalSecantAway
set_option autoImplicit false
namespace FiniteMarginCover
open ModulusZone (Value)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open PrimitiveIncrement (difference)
open RationalCancellationTransfer (image)
open CutAudit (lt)
open WindowSlope (le)
open FiniteHornerModulus (eval)
open WindowOscillation (InWindow)
open RationalProgram (Away)
open QuotientPacket (val slope)
open RationalDensity (Graph Dense)
open SignedOrderCore (weak tri weakStrict positive)
variable {a b : Value} {X Y : Point}

abbrev Cell := Value × Value

def Local (F : Value → Value) (c : Cell) : Prop :=
  (∃ l : Value, 0<l.v ∧ ∀ t, InWindow t c.1 c.2 → le l (F t)) ∨
  (∃ u : Value, 0< -u.v ∧ ∀ t, InWindow t c.1 c.2 → le (F t) u)

def Covers (cells : List Cell) (a b : Value) : Prop :=
  ∀ t, InWindow t a b → ∃ c, c ∈ cells ∧ InWindow t c.1 c.2

theorem local_scale (F : Value → Value) {c : Cell} (h : Local F c) :
    ∃ k : Int, 0<k ∧ ∀ t, InWindow t c.1 c.2 → Away k (F t) := by
  rcases h with ⟨l,p,B⟩|⟨u,p,B⟩
  · exact ⟨l.d,l.pos,fun t h=>FiniteGuardReadout.above p (B t h)⟩
  exact ⟨u.d,u.pos,fun t h=>FiniteGuardReadout.below p (B t h)⟩

/-- Combining the scales is finite and does not choose a cell at each point. -/
theorem family (F : Value → Value) (cells : List Cell)
    (H : ∀ c ∈ cells, Local F c) :
    ∃ k : Int, 0<k ∧ ∀ c ∈ cells, ∀ t, InWindow t c.1 c.2 → Away k (F t) := by
  induction cells with
  | nil => exact ⟨1,positive 0,fun c h=>False.elim (List.not_mem_nil h)⟩
  | cons c cs ih =>
    obtain ⟨k,kp,K⟩ := local_scale F (H c (List.mem_cons_self))
    obtain ⟨j,jp,J⟩ := ih (fun d h=>H d (List.mem_cons_of_mem c h))
    have S := FiniteModulusSum.int_sum k j kp jp
    refine ⟨k+j,tri kp S.1,?_⟩
    intro d h t e
    cases h with
    | head => exact CanonicalSecantAway.away_monotone kp S.1 (K t e)
    | tail _ q => exact CanonicalSecantAway.away_monotone jp S.2 (J d q t e)

theorem guard (F : Value → Value) (cells : List Cell) (C : Covers cells a b)
    (H : ∀ c ∈ cells, Local F c) :
    ∃ k : Int, 0<k ∧ ∀ t, InWindow t a b → Away k (F t) := by
  obtain ⟨k,kp,K⟩ := family F cells H
  exact ⟨k,kp,fun t e=>let ⟨c,h,W⟩ := C t e; K c h t W⟩

/-- A finite rational cover supplies one verification tree for the original
    quotient; cover cells do not become seams or change the primitive. -/
theorem checked (cs ds : List Value) (ab : lt a b)
    (cells : List Cell) (C : Covers cells a b)
    (H : ∀ c ∈ cells, Local (fun t=>eval t ds) c) :
    NormalizedSeamQuotients.Unaligned (val cs ds) (slope cs ds) a b := by
  obtain ⟨n,s,T⟩ := (QuotientPacket.guard_iff ds (weak ab)).mp (guard _ cells C H)
  exact .source (.leaf cs ds (n:=n) s ab T)

theorem sparse (cs ds : List Value) (ab : lt a b)
    (cells : List Cell) (C : Covers cells a b)
    (H : ∀ c ∈ cells, Local (fun t=>eval t ds) c)
    {G : Graph} (D : Dense G a b)
    (M : ∀ t w, le a t → le t b → G t w → slope cs ds t w)
    (x : Inside a b X) (y : Inside a b Y) :
    Integrates G a b ∧ Agree (intrinsic G x y)
      (difference (image (val cs ds) a b Y) (image (val cs ds) a b X)) :=
  SparseQuotientDirected.sparse_tree (checked cs ds ab cells C H) D M x y

#print axioms local_scale
#print axioms family
#print axioms guard
#print axioms checked
#print axioms sparse
end FiniteMarginCover
