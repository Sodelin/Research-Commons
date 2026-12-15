import QuotientPacket
import NamedContinuity
set_option autoImplicit false
namespace JointTailTransfer
open ModulusZone (Value)
open RelationalTail (Family Supply Late Cauchy lower_cutoff)
open NamedGraph (Agree)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open WindowPacket (Mod)
open SignedOrderCore PairArithmetic

/-- Input representatives need not arrive at the same stage. -/
def paired (F : Value → Value → Value) (X Y : Family) : Family :=
  fun n z => ∃ x y, Late X n x ∧ Late Y n y ∧ z = F x y

def EventuallyIn (X : Family) (a b : Value) :=
  ∃ n, ∀ x, Late X n x → InWindow x a b

theorem supply {F : Value → Value → Value} {X Y : Family} (sx : Supply X) (sy : Supply Y) :
    Supply (paired F X Y) := by
  intro n
  obtain ⟨x,hx⟩ := sx n
  obtain ⟨y,hy⟩ := sy n
  exact ⟨F x y,n,Nat.le_refl _,x,y,hx,hy,rfl⟩

theorem unpack {F : Value → Value → Value} {X Y : Family} {n : Nat} {z : Value}
    (h : Late (paired F X Y) n z) : paired F X Y n z := by
  obtain ⟨i,t,x,y,p,q,e⟩ := h
  exact ⟨x,y,lower_cutoff t p,lower_cutoff t q,e⟩

private theorem near_at {X Y : Family} (h : Agree X Y) {k : Int} (p : 0<k) :
    ∃ n, ∀ x y, Late X n x → Late Y n y → Near k x y := by
  obtain ⟨i,f⟩ := h.1 k p
  obtain ⟨j,g⟩ := h.2 k p
  exact ⟨i+j,fun x y hx hy =>
    ⟨g y x (lower_cutoff (Nat.le_add_left _ _) hy) (lower_cutoff (Nat.le_add_left _ _) hx),
     f x y (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) hy)⟩⟩

private theorem jointly {F : Value → Value → Value} {a b : Value} {X Y U V : Family}
    (hf : ∀ j, 0<j → ∃ m : Nat, Mod F a b j (Int.ofNat m+1))
    (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b) (uw : EventuallyIn U a b) (vw : EventuallyIn V a b)
    (xu : Agree X U) (yv : Agree Y V) {j : Int} (hj : 0<j) :
    ∃ n, ∀ z w, Late (paired F X Y) n z → Late (paired F U V) n w → Near j z w := by
  obtain ⟨m,h⟩ := hf j hj
  obtain ⟨i,h₁⟩ := near_at xu (positive m)
  obtain ⟨k,h₂⟩ := near_at yv (positive m)
  obtain ⟨x,hx⟩ := xw
  obtain ⟨y,hy⟩ := yw
  obtain ⟨u,hu⟩ := uw
  obtain ⟨v,hv⟩ := vw
  refine ⟨i+(k+(x+(y+(u+v)))),?_⟩
  intro z w p q
  obtain ⟨s,t,rs,rt,hs⟩ := unpack p
  obtain ⟨c,d,rc,rd,hc⟩ := unpack q
  have il := Nat.le_add_right i (k+(x+(y+(u+v))))
  have kl := Nat.le_trans (Nat.le_add_right k (x+(y+(u+v)))) (Nat.le_add_left _ i)
  have xl := Nat.le_trans (Nat.le_add_right x (y+(u+v))) (Nat.le_trans (Nat.le_add_left _ k) (Nat.le_add_left _ i))
  have yl := Nat.le_trans (Nat.le_add_right y (u+v)) (Nat.le_trans (Nat.le_add_left _ x) (Nat.le_trans (Nat.le_add_left _ k) (Nat.le_add_left _ i)))
  have ul := Nat.le_trans (Nat.le_add_right u v) (Nat.le_trans (Nat.le_add_left _ y) (Nat.le_trans (Nat.le_add_left _ x) (Nat.le_trans (Nat.le_add_left _ k) (Nat.le_add_left _ i))))
  have vl := Nat.le_trans (Nat.le_add_left v u) (Nat.le_trans (Nat.le_add_left _ y) (Nat.le_trans (Nat.le_add_left _ x) (Nat.le_trans (Nat.le_add_left _ k) (Nat.le_add_left _ i))))
  rw [hs,hc]
  exact h s t c d (hx s (lower_cutoff xl rs)) (hy t (lower_cutoff yl rt))
    (hu c (lower_cutoff ul rc)) (hv d (lower_cutoff vl rd))
    (h₁ s c (lower_cutoff il rs) (lower_cutoff il rc)) (h₂ t d (lower_cutoff kl rt) (lower_cutoff kl rd))

theorem congr {F : Value → Value → Value} {a b : Value} {X Y U V : Family}
    (hf : ∀ j, 0<j → ∃ m : Nat, Mod F a b j (Int.ofNat m+1))
    (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b) (uw : EventuallyIn U a b) (vw : EventuallyIn V a b)
    (xu : Agree X U) (yv : Agree Y V) : Agree (paired F X Y) (paired F U V) :=
  ⟨fun _ hj => let ⟨i,p⟩ := jointly hf xw yw uw vw xu yv hj; ⟨i,fun z w h g => (p z w h g).2⟩,
   fun _ hj => let ⟨i,p⟩ := jointly hf xw yw uw vw xu yv hj; ⟨i,fun w z g h => (p z w h g).1⟩⟩

theorem quotient {a b : Value} {X Y U V : Family} {n : Int} (cs ds : List Value)
    (hn : 0<n) (h : ∀ x, InWindow x a b → RationalProgram.Away n (FiniteHornerModulus.eval x ds))
    (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b) (uw : EventuallyIn U a b) (vw : EventuallyIn V a b)
    (xu : Agree X U) (yv : Agree Y V) :
    Agree (paired (QuotientPacket.divided cs ds) X Y) (paired (QuotientPacket.divided cs ds) U V) :=
  congr (FiniteQuotientModulus.modulus cs ds hn h) xw yw uw vw xu yv

theorem quotient_cauchy {a b : Value} {X Y : Family} {n : Int} (cs ds : List Value)
    (hn : 0<n) (h : ∀ x, InWindow x a b → RationalProgram.Away n (FiniteHornerModulus.eval x ds))
    (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b) (cx : Cauchy X) (cy : Cauchy Y) :
    Cauchy (paired (QuotientPacket.divided cs ds) X Y) :=
  (quotient cs ds hn h xw yw xw yw ⟨cx,cx⟩ ⟨cy,cy⟩).1

theorem quotient_checked {a b : Value} {X Y U V : Family} {n : Int} {s : RationalProgram.Tree}
    (cs ds : List Value)
    (ok : RationalProgram.verify a b s (.recip n (QuotientPacket.expression ds)) = true)
    (xw : EventuallyIn X a b) (yw : EventuallyIn Y a b) (uw : EventuallyIn U a b) (vw : EventuallyIn V a b)
    (xu : Agree X U) (yv : Agree Y V) :
    Agree (paired (QuotientPacket.divided cs ds) X Y) (paired (QuotientPacket.divided cs ds) U V) := by
  obtain ⟨_,hp,p⟩ := RationalProgram.sound ok
  apply quotient cs ds hp ?_ xw yw uw vw xu yv
  intro x hx
  rw [←QuotientPacket.expression_eval]
  exact p x hx

#print axioms supply
#print axioms congr
#print axioms quotient
#print axioms quotient_cauchy
#print axioms quotient_checked
end JointTailTransfer
