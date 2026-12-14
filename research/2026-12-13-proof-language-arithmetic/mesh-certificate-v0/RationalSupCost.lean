import CutHost
set_option autoImplicit false
namespace RationalSupCost
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open CutAudit (Core lt)
open CutHost (Point rat less left right host Ext)
open HostLimit (Host Complete)
variable {A : Type} {D : Host A} {p q : Value}

def EM := ∀ P : Prop, P ∨ ¬P

-- A two-point subset, with membership of its second point guarded
-- by an arbitrary proposition. No sequences or selectors needed.
theorem necessity (s : Complete D) : EM := by
  intro P
  let z : Value := ⟨0,1,positive 0⟩
  let x : Value := ⟨1,1,positive 0⟩
  let y : Value := ⟨2,1,positive 0⟩
  let b : Value := ⟨3,1,positive 0⟩
  have zx : lt z x := by unfold lt z x;decide
  have xy : lt x y := by unfold lt x y;decide
  have zb : lt z b := by unfold lt z b;decide
  have yb : lt y b := by unfold lt y b;decide
  let S := fun p => p=z ∨ (p=y ∧ P)
  have bounded : ∀ p, S p → D.lt (D.rat p) (D.rat b) := by
    rintro p (rfl|⟨rfl,_⟩)
    · exact D.embed.mpr zb
    exact D.embed.mpr yb
  obtain ⟨v,h⟩ := s S ⟨z,.inl rfl⟩ ⟨_,bounded⟩
  rcases D.cotrans (D.embed.mpr xy) v with h1|h2
  · obtain ⟨w,hw,t⟩ := (h _).mp h1
    rcases hw with rfl|⟨_,p'⟩
    · exact False.elim (D.asymm t (D.embed.mpr zx))
    exact .inl p'
  right
  intro p'
  obtain ⟨r,i,j⟩ := D.dense h2
  exact D.asymm i ((h _).mpr ⟨y,.inr ⟨rfl,p'⟩,j⟩)

def Down (S : Value → Prop) (q : Value) := ∃ p, S p ∧ lt q p
def Over (S : Value → Prop) (q : Value) := ∃ t, lt t q ∧ ¬Down S t

private theorem mid {x y : Value} (t : lt x y) : ∃ w, lt x w ∧ lt w y :=
  (rat y).core.left _ t

private theorem tr {x y z : Value} (p : lt x y) (q : lt y z) : lt x z :=
  CutHost.embed.mp (CutHost.trans (CutHost.embed.mpr p) (CutHost.embed.mpr q))

theorem located (em : EM) (S : Value → Prop) : Core (Down S) (Over S) := by
  constructor
  · rintro x ⟨p,a,i⟩ ⟨q,j,b⟩
    exact b ⟨p,a,tr j i⟩
  · intro x y t
    exact (em (Down S x)).imp_right (fun d => ⟨x,t,d⟩)
  · rintro x ⟨p,a,i⟩
    obtain ⟨q,j,k⟩ := mid i
    exact ⟨q,j,p,a,k⟩
  rintro y ⟨x,t,d⟩
  obtain ⟨q,i,j⟩ := mid t
  exact ⟨q,j,x,i,d⟩

theorem sufficient (e : Ext) (em : EM) : Complete (host e) := by
  rintro S ⟨p,a⟩ ⟨b,u⟩
  obtain ⟨q,h⟩ := (rat p).left
  obtain ⟨z,i⟩ := b.right
  obtain ⟨t,g⟩ := (rat z).right
  have bound : ¬Down S z := by
    rintro ⟨w,m,n⟩
    exact noLt (weak (CutAudit.separated b.core (left.mp (u w m)) i)) n
  let v : Point := ⟨Down S,Over S,located em S,⟨q,p,a,h⟩,⟨t,z,g,bound⟩⟩
  refine ⟨v,?_⟩
  intro Y
  change less Y v ↔ ∃ x, S x ∧ less Y (rat x)
  constructor
  · rintro ⟨w,i',r,f,k⟩
    exact ⟨r,f,right.mpr (CutAudit.up Y.core (weak k) i')⟩
  rintro ⟨w,m,r⟩
  obtain ⟨j,k,l⟩ := Y.core.right w (right.mp r)
  exact ⟨j,l,w,m,k⟩

theorem criterion (e : Ext) : Complete (host e) ↔ EM :=
  ⟨necessity,sufficient e⟩

#print axioms necessity
#print axioms located
#print axioms sufficient
#print axioms criterion
end RationalSupCost
