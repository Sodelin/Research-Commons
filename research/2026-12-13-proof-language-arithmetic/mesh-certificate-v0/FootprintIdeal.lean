import FootprintUnion
set_option autoImplicit false
namespace FootprintIdeal
open ModulusZone (Value)
open OrdinaryFootprint (Foot Vanishes)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open ModulusZone (Value)
open EndpointMotion (add)
open AdjacentSplice (Same)
open Spike.Stack (symV)
variable {a b x y w : Value} {E F T : Value → Prop} {k : Int}

theorem map (m : ∀ x, E x → F x) (h : Foot E k x y w) : Foot F k x y w := by
  induction h with
  | skip p q l r => exact .skip p q l r
  | mark p q l r e => exact .mark p q l r (m _ e)
  | join _ _ l r => exact .join l r

theorem subset (m : ∀ x, E x → F x) (h : Vanishes F a b) : Vanishes E a b := by
  intro j hj
  obtain ⟨n,f⟩ := h j hj
  exact ⟨n,fun i hi w hw => f i hi w (map m hw)⟩

private theorem add_zero (x : Value) : Same (add x (atom 0)) x := by
  change (x.v*1+0*x.d)*x.d=x.v*(x.d*1)
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

private theorem translate (k : Int) (x y z : Value) :
    Sep k (add x z) (add y z) → Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,Spike.Stack.mix y.v,Spike.Stack.mix x.v,
    Spike.Stack.mix z.v y.d,Spike.Stack.mix z.v x.d,
    e,←subTimes,←slide k,Spike.Stack.mix x.d z.d,timesComm (x.d*y.d),timesComm (k*_)]
  exact fun h => unscale (mulPos z.pos z.pos) h

private theorem combine {j : Int} {u v : Value}
    (a : ¬Sep (2*j) (atom 0) u) (b : ¬Sep (2*j) (atom 0) v) :
    ¬Sep j (atom 0) (add u v) := by
  intro s
  rcases RelationalTail.split s u with p|q
  · exact a p
  have h : Sep (2*j) (add (atom 0) u) (add v u) := by
    rw [symV (atom 0) u,symV v u]
    exact GaugeReplay.carrySep (add_zero u).symm rfl q
  exact b (translate _ _ _ _ h)


def AtAccuracy (E : Value → Prop) (a b : Value) (j : Int) :=
  ∃ n : Nat, ∀ i : Nat, n≤i → ∀ w,
    Foot E (MixedMesh.stage i) a b w → ¬Sep j (atom 0) w

/-- The tail does not itself need to vanish: at a prescribed output
    accuracy, a single eventual mesh bound suffices for that tail. -/
theorem head_tail {j : Int} (hj : 0<j)
    (covers : ∀ x, E x → F x ∨ T x) (head : Vanishes F a b)
    (tail : AtAccuracy T a b (2*j)) : AtAccuracy E a b j := by
  have p := mulPos (positive 1) hj
  obtain ⟨m,l⟩ := head (2*j) p
  obtain ⟨n,r⟩ := tail
  refine ⟨m+n,?_⟩
  intro i hi w hw sep
  obtain ⟨u,v,s,t,q⟩ := FootprintUnion.partition (map covers hw)
  exact combine (l i (Nat.le_trans (Nat.le_add_right _ _) hi) u s)
    (r i (Nat.le_trans (Nat.le_add_left _ _) hi) v t) (GaugeReplay.carrySep rfl q sep)

theorem localized (h : ∀ j : Int, 0<j → ∃ F T : Value → Prop,
    (∀ x, E x → F x ∨ T x) ∧ Vanishes F a b ∧ AtAccuracy T a b (2*j)) :
    Vanishes E a b := by
  intro j hj
  obtain ⟨F,T,m,l,r⟩ := h j hj
  exact head_tail hj m l r

#print axioms map
#print axioms subset
#print axioms head_tail
#print axioms localized
end FootprintIdeal
