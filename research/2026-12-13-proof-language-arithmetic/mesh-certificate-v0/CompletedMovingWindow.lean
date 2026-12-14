import MovingWindow
import OrderedNames
import WindowComplete
set_option autoImplicit false
namespace CompletedMovingWindow
open ModulusZone RelationalTail MovingNames

def name (D : Value → Prop) (G : Value → Value → Prop) (A B : Family) : Family :=
  pair (guard D (MovingWindow.witness G)) A B

def PairSupply (D : Value → Prop) (A B : Family) : Prop :=
  ∀ n, ∃ a b, Late A n a ∧ Late B n b ∧ D a ∧ D b ∧ a.v*b.d≤b.v*a.d

variable {D : Value → Prop} {G : Value → Value → Prop} {M : Int} {A B C E : Family}

theorem supply (regular : MovingWindow.Regular D G M) (s : PairSupply D A B) :
    Supply (name D G A B) := by
  apply (guarded_supply (F:=MovingWindow.witness G) (R:=D) (A:=A) (B:=B) ?_).mpr s
  intro a b ha hb ord n
  obtain ⟨sup,ca,_⟩ := regular a b ha hb ord
  obtain ⟨z,hz⟩ := MovingWindow.supply sup ca n
  exact ⟨z,n,Nat.le_refl n,hz⟩

theorem cut (regular : MovingWindow.Regular D G M) (hm : 0<M) (s : PairSupply D A B)
    (ca : Cauchy A) (cb : Cauchy B) : CutShape.IsCut (name D G A B) :=
  CutShape.cut (supply regular s) (guarded_cauchy (MovingWindow.envelope regular hm) ca cb)

theorem agree (regular : MovingWindow.Regular D G M) (hm : 0<M)
    (l : NamedGraph.Agree A C) (r : NamedGraph.Agree B E) :
    NamedGraph.Agree (name D G A B) (name D G C E) :=
  guarded_congr (MovingWindow.envelope regular hm) l r

theorem strict_supply {p : Value}
    (sa : Supply A) (sb : Supply B) (u : Upper A p) (l : Lower B p)
    (da : ∀ n a, Late A n a → D a) (db : ∀ n b, Late B n b → D b) :
    PairSupply D A B := by
  intro n
  obtain ⟨a,b,ha,hb,ab⟩ := OrderedNames.ordered_pairs_supply sa sb u l n
  exact ⟨a,b,ha,hb,da n a ha,db n b hb,SignedOrderCore.weak ab⟩

theorem regular_of_lip {L : Int} (lip : ArbitraryTag.Lip G L)
    (total : ∀ x, ∃ z, AdjacentSplice.Sat G x z)
    (bound : ∀ a b, D a → D b → WindowSlope.le a b →
      WindowSlope.Band G a b (MovingWindow.atom (-M)) (MovingWindow.atom M)) :
    MovingWindow.Regular D G M := by
  intro a b ha hb ord
  exact ⟨WindowAddition.supplied (WindowSupply.every ord (fun x _ _ => total x)),
    WindowCauchy.cauchy lip a b,bound a b ha hb ord⟩

#print axioms supply
#print axioms cut
#print axioms agree
#print axioms strict_supply
#print axioms regular_of_lip
end CompletedMovingWindow
