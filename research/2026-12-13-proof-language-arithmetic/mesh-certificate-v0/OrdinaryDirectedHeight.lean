import OrdinaryDirectedUnion
import SignedHeightCriterion
set_option autoImplicit false
namespace OrdinaryDirectedHeight
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open OrdinaryTag (ordinary)
open MovingWindow (atom)
open OrdinaryFreeSeam (Integrates)
open OrdinaryHeightCriterion (UpperBound)
open OrdinarySignedFootprint (reflected low)
open OrdinarySuperlevel (high)
open OrdinaryFootprint (Foot Vanishes)
open OrdinaryDirectedUnion (Includes Directed union)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
variable {ι : Type} {a b : Value}

def Supports (E F : Value → Prop) := ∀ t,E t → F t
def DirectedSites (S : ι → Value → Prop) :=
  ∀ i j,∃ k,Supports (S i) (S k) ∧ Supports (S j) (S k)
def sitesUnion (S : ι → Value → Prop) (t : Value) := ∃ i,S i t

theorem widen {E F : Value → Prop} (h : Supports E F) {k : Int} {x y v : Value}
    (p : Foot E k x y v) : Foot F k x y v := by
  induction p with
  | skip xy f xq qy => exact .skip xy f xq qy
  | mark xy f xq qy e => exact .mark xy f xq qy (h _ e)
  | join _ _ p q => exact .join p q

theorem capture (S : ι → Value → Prop) (d : DirectedSites S) (i₀ : ι)
    {k : Int} {x y v : Value} :
    Foot (sitesUnion S) k x y v ↔ ∃ i,Foot (S i) k x y v := by
  constructor
  · intro p
    induction p with
    | skip xy f xq qy => exact ⟨i₀,.skip xy f xq qy⟩
    | mark xy f xq qy e =>
      obtain ⟨i,m⟩ := e
      exact ⟨i,.mark xy f xq qy m⟩
    | join _ _ p q =>
      obtain ⟨i,u⟩ := p
      obtain ⟨j,v⟩ := q
      obtain ⟨k,g,h⟩ := d i j
      exact ⟨k,.join (widen g u) (widen h v)⟩
  rintro ⟨i,p⟩
  exact widen (fun _ e=>⟨i,e⟩) p

def UniformVanishes (S : ι → Value → Prop) (a b : Value) :=
  ∀ j : Int,0<j → ∃ n : Nat,∀ i : ι,∀ m : Nat,n≤m → ∀ w,
      Foot (S i) (MixedMesh.stage m) a b w → ¬Sep j (atom 0) w

theorem vanishes_union (S : ι → Value → Prop) (d : DirectedSites S) (i₀ : ι) :
    Vanishes (sitesUnion S) a b ↔ UniformVanishes S a b := by
  constructor
  · intro h j hj
    obtain ⟨n,p⟩ := h j hj
    exact ⟨n,fun i m k w s=>p m k w ((capture S d i₀).mpr ⟨i,s⟩)⟩
  intro h j hj
  obtain ⟨n,p⟩ := h j hj
  refine ⟨n,?_⟩
  intro m k w s
  obtain ⟨i,q⟩ := (capture S d i₀).mp s
  exact p i m k w q

private theorem highInc {G H : Graph} (inc : Includes G H) (t : Value)
    (h : Value) : high G h t → high H h t :=
  fun ⟨v,g,r⟩=>⟨v,inc _ _ g,r⟩

private theorem lowInc {G H : Graph} (inc : Includes G H) (t : Value)
    (h : Value) : low G h t → low H h t :=
  fun ⟨v,g,r⟩=>⟨v,inc _ _ g,r⟩

private theorem highEq (F : ι → Graph) (H t : Value) :
    high (union F) H t ↔ sitesUnion (fun i=>high (F i) H) t :=
  ⟨fun ⟨v,⟨i,g⟩,r⟩=>⟨i,v,g,r⟩,fun ⟨i,v,g,r⟩=>⟨v,⟨i,g⟩,r⟩⟩

private theorem lowEq (F : ι → Graph) (H t : Value) :
    low (union F) H t ↔ sitesUnion (fun i=>low (F i) H) t :=
  ⟨fun ⟨v,⟨i,g⟩,r⟩=>⟨i,v,g,r⟩,fun ⟨i,v,g,r⟩=>⟨v,⟨i,g⟩,r⟩⟩

theorem high_uniform (F : ι → Graph) (d : Directed F) (i₀ : ι) (H : Value) :
    Vanishes (high (union F) H) a b ↔ UniformVanishes (fun i=>high (F i) H) a b := by
  have e : DirectedSites (fun i=>high (F i) H) := by
    intro i j
    obtain ⟨k,p,q⟩ := d i j
    exact ⟨k,fun t=>highInc p t H,fun t=>highInc q t H⟩
  exact (show Vanishes (high (union F) H) a b ↔ Vanishes (sitesUnion (fun i=>high (F i) H)) a b
    from ⟨OrdinarySignedFootprint.footprint_mono (fun t=>(highEq F H t).mpr),
      OrdinarySignedFootprint.footprint_mono (fun t=>(highEq F H t).mp)⟩).trans
    (vanishes_union _ e i₀)

theorem low_uniform (F : ι → Graph) (d : Directed F) (i₀ : ι) (H : Value) :
    Vanishes (low (union F) H) a b ↔ UniformVanishes (fun i=>low (F i) H) a b := by
  have e : DirectedSites (fun i=>low (F i) H) := by
    intro i j
    obtain ⟨k,p,q⟩ := d i j
    exact ⟨k,fun t=>lowInc p t H,fun t=>lowInc q t H⟩
  exact (show Vanishes (low (union F) H) a b ↔ Vanishes (sitesUnion (fun i=>low (F i) H)) a b
    from ⟨OrdinarySignedFootprint.footprint_mono (fun t=>(lowEq F H t).mpr),
      OrdinarySignedFootprint.footprint_mono (fun t=>(lowEq F H t).mp)⟩).trans
    (vanishes_union _ e i₀)

theorem exact (F : ι → Graph) (d : Directed F) (i₀ : ι)
    (ab : lt a b) (zero : ∀ t,union F t (atom 0)) :
    Integrates (union F) a b ↔
      (∃ M : Int,0<M ∧ ∀ i,UpperBound (F i) M a b) ∧
      (∃ N : Int,0<N ∧ ∀ i,UpperBound (reflected (F i)) N a b) ∧
      ∀ H : Value,0<H.v →
        UniformVanishes (fun i=>high (F i) H) a b ∧ UniformVanishes (fun i=>low (F i) H) a b := by
  apply (SignedHeightCriterion.iff_tails ab zero).trans
  constructor
  · rintro ⟨⟨M,p,u⟩,⟨N,q,v⟩,h⟩
    exact ⟨⟨M,p,fun i t w x y e=>u t w x y ⟨i,e⟩⟩,
      ⟨N,q,fun i t w x y e=>v t w x y ⟨i,e⟩⟩,
      fun H p=>⟨(high_uniform F d i₀ H).mp (h H p).1,(low_uniform F d i₀ H).mp (h H p).2⟩⟩
  rintro ⟨⟨M,p,u⟩,⟨N,q,v⟩,h⟩
  exact ⟨⟨M,p,fun t w x y ⟨i,e⟩=>u i t w x y e⟩,
    ⟨N,q,fun t w x y ⟨i,e⟩=>v i t w x y e⟩,
    fun H p=>⟨(high_uniform F d i₀ H).mpr (h H p).1,(low_uniform F d i₀ H).mpr (h H p).2⟩⟩

#print axioms capture
#print axioms vanishes_union
#print axioms high_uniform
#print axioms low_uniform
#print axioms exact
end OrdinaryDirectedHeight

