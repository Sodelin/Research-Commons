import CircleRaw
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open EndpointMotion (add)
open WindowSlope (le)
open SimplePole (imag)
open RelationalTail (Lower Upper)
open CutAudit (lt)
variable {A B : Address} {x y : Value}

private theorem both_sq {x y : Int} (p : 0≤x) (e : x≤y) : sq x≤sq y := by
  have f := scale0 (tri p e) e
  rw [timesComm y x] at f
  exact tri (scale0 p e) f
private theorem mix_sq (a b : Int) : sq (a*b)=sq a*sq b := by
  unfold sq
  rw [slide,switch b a,←slide]
private theorem direction (e : A.b*B.a ≤ B.b*A.a) : A.b*B.d≤B.b*A.d := by
  apply sq_le (nonneg B.up (weak A.pos))
  have g := both_sq (nonneg A.up B.right) e
  rw [mix_sq,mix_sq] at g
  rw [mix_sq,mix_sq,←A.circle,←B.circle,distribute,distribute,timesComm (sq B.b) (sq A.b)]
  exact orderJoin g (refl _)

private theorem translate_lt {u v w : Int} (h : u<v) : w+u<w+v := by
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
  exact (gap _ _).mp h

theorem local_order (A B : Address) :
    A.b*(B.d+B.a)≤B.b*(A.d+A.a) ↔ A.b*B.a≤B.b*A.a := by
  rw [distribute,distribute]
  constructor
  · intro f
    apply order
    intro g
    apply noLt f
    exact weakStrict (orderJoin (direction (weak g)) (refl _)) (translate_lt g)
  exact fun e => orderJoin (direction e) e


private theorem turn_order (i : Nat) (u v : Int × Int) :
    (spin i u).2*(spin i v).1 ≤ (spin i v).2*(spin i u).1 ↔ u.2*v.1≤v.2*u.1 := by
  induction i with
  | zero => exact Iff.rfl
  | succ i h =>
    dsimp only [spin,turn]
    rw [timesNeg,timesNeg,timesComm (spin i u).1,timesComm (spin i v).1]
    refine Iff.trans ⟨fun e => ?_,fun f => negOrder f⟩ h
    have g := negOrder e
    rw [Int.neg_neg,Int.neg_neg] at g
    exact g

-- Neither half-angle parameters nor chart coordinates are used by this test.
def Cyclic (A B : Address) :=
  A.i<B.i ∨ (A.i=B.i ∧ A.raw.num.2*B.raw.num.1≤B.raw.num.2*A.raw.num.1)

theorem cyclic_iff (A B : Address) : Cyclic A B ↔ InOrder A B := by
  have u (e : A.i=B.i) :
      A.raw.num.2*B.raw.num.1≤B.raw.num.2*A.raw.num.1 ↔
      A.b*(B.d+B.a)≤B.b*(A.d+A.a) := by
    dsimp only [Address.raw]
    rw [e]
    exact (turn_order B.i (A.a,A.b) (B.a,B.b)).trans (local_order A B).symm
  constructor
  · rintro (g|⟨e,f⟩)
    · exact .inl g
    exact .inr ⟨e,(u e).mp f⟩
  rintro (g|⟨e,f⟩)
  · exact .inl g
  exact .inr ⟨e,(u e).mpr f⟩


inductive CyclicPolygon : Address → Address → Value → Prop where
  | edge {A B l} : Cyclic A B → Bottom A.raw B.raw l → CyclicPolygon A B l
  | join {A B C l r} : CyclicPolygon A B l → CyclicPolygon B C r → CyclicPolygon A C (add l r)

def CyclicBelow (q : Value) :=
  ∃ A B l r, CyclicPolygon A B l ∧ Bottom B.raw A.raw r ∧ le (score q) (add l r)

theorem edges_iff : CyclicPolygon A B x ↔ RawPolygon A B x := by
  constructor
  · intro g
    induction g with
    | edge e f => exact .edge ((cyclic_iff _ _).mp e) f
    | join _ _ a b => exact .join a b
  intro g
  induction g with
  | edge e f => exact .edge ((cyclic_iff _ _).mpr e) f
  | join _ _ a b => exact .join a b

theorem cyclic_turn (q : Value) : CyclicBelow q ↔ TurnBelow q := by
  apply Iff.trans _ (raw_equiv q)
  constructor
  · rintro ⟨a,b,l,r,g,e,h⟩
    exact ⟨a,b,l,r,edges_iff.mp g,e,h⟩
  rintro ⟨a,b,l,r,g,e,h⟩
  exact ⟨a,b,l,r,edges_iff.mpr g,e,h⟩

theorem cyclic_lower (p : Value) :
    Lower imag p ↔ ∃ q, CyclicBelow q ∧ lt p q := by
  apply (polygon_supremum p).trans
  exact ⟨fun ⟨q,g,h⟩ => ⟨q,(cyclic_turn q).mpr g,h⟩,
    fun ⟨q,g,h⟩ => ⟨q,(cyclic_turn q).mp g,h⟩⟩

theorem cyclic_upper (p : Value) :
    Upper imag p ↔ ∃ u, lt u p ∧ ∀ q, CyclicBelow q → le q u := by
  apply (polygon_upper p).trans
  exact ⟨fun ⟨u,g,h⟩ => ⟨u,g,fun q e => h q ((cyclic_turn q).mp e)⟩,
    fun ⟨u,g,h⟩ => ⟨u,g,fun q e => h q ((cyclic_turn q).mpr e)⟩⟩


#print axioms local_order
#print axioms cyclic_iff
#print axioms edges_iff
#print axioms cyclic_turn
#print axioms cyclic_lower
#print axioms cyclic_upper
end CircleChart
