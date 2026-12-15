import CrossModulusComposition1750
set_option autoImplicit false
namespace UniformOrdinateCompletion
open ModulusZone (Value)
open WindowSlope (le)
open RationalDensity (Graph Dense InDomain Thin values)
open RelationalTail (Sep)
open UniformTagReplacement (CrossMod)
open MovingWindow (Near)
open GaugeBalls (low high)
open SignedOrderCore PairArithmetic
open CutAudit (Core lt)
variable {a b : Value} {E : Graph}

private theorem short {v : Value} {k : Int} (hk : 0<k) :
    ¬Sep k (low v (3*k) (mulPos (positive 2) hk)) (high v (3*k) (mulPos (positive 2) hk)) := by
  intro H
  let m := 3*k
  have hm : 0<m := mulPos (positive 2) hk
  change (m*v.d)*(m*v.d) ≤ k*((m*v.v+v.d)*(m*v.d)-(m*v.v-v.d)*(m*v.d)) at H
  have diff2 (x y : Int) : (x+y)-(x-y)=y+y := by
    rw [Int.sub_eq_add_neg (a:=x+y),diff,Int.sub_eq_add_neg (a:=y),comm x y,asc]
    have q : x+(y+-x)=y := by
      rw [←asc,comm x y,asc,inverse,Int.add_zero]
    rw [q]
  rw [distributeLeft,subTimes,diff2,←distributeLeft,←slide k (v.d+v.d)] at H
  have c : m*v.d≤k*(v.d+v.d) := unscale (mulPos hm v.pos) (by
    simpa only [timesComm (m*v.d) (k*(v.d+v.d))] using H)
  rw [distribute,←distributeLeft] at c
  have bad : m≤k+k := unscale v.pos (by simpa only [timesComm v.d] using c)
  have one : (3:Int)*k=(k+k)+k := by rw [show (3:Int)=2+1 from rfl,distributeLeft,
    show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  rw [show m=3*k from rfl,one] at bad
  exact noLt bad (by
    apply (gap _ _).mpr
    rw [Int.sub_eq_add_neg,comm (k+k) k,asc,inverse,Int.add_zero]
    exact hk)

theorem thin (ab : le a b) (D : Dense E a b) (M : CrossMod E E a b) : Thin E a b := by
  intro L U F k hk
  obtain ⟨l,la⟩ := (CutHost.rat a).left
  obtain ⟨r,br⟩ := (CutHost.rat b).right
  have k3 := mulPos (positive 2) hk
  obtain ⟨j,hj,P⟩ := M (3*k) k3
  obtain ⟨p,q,lp,uq,N⟩ := CutMesh.narrow F.1 (F.2.1 _ la) (F.2.2 _ br) hj
  obtain ⟨t,at',tb,pt,tq,_,_⟩ := IntrinsicCharts.common ab F.1 F.2.1 F.2.2 lp uq lp uq
  obtain ⟨z,v,az,zb,pz,zq,E'⟩ := D t p q at' tb pt tq
  refine ⟨low v (3*k) k3, high v (3*k) k3,⟨p,q,lp,uq,?_⟩,short hk⟩
  intro x u ax xb px xq H
  have S : Near j z x :=
    ⟨fun e=>N (CutMesh.left hj (weak pz) (CutMesh.right hj (weak xq) e)),
      fun e=>N (CutMesh.left hj (weak px) (CutMesh.right hj (weak zq) e))⟩
  have W := P z x v u ⟨az,zb⟩ ⟨ax,xb⟩ E' H S
  have J := (GaugeBalls.interval (t:=v) k3).mpr ⟨W.2,W.1⟩
  exact ⟨weak J.1,weak J.2⟩

/-- Every represented argument has a supplied Cauchy output relation;
    a global function of that argument is not chosen. -/
theorem completed (ab : le a b) (D : Dense E a b) (M : CrossMod E E a b)
    {L U : Value→Prop} (I : InDomain a b L U) :
    RelationalTail.Supply (values E a b L U) ∧ RelationalTail.Cauchy (values E a b L U) :=
  ⟨RationalDensity.supply (thin ab D M) I,RationalDensity.cauchy ab D I⟩

private theorem band_down {A B : Graph} {p q : Value} {L U : Value→Prop}
    (S : ∀ x v,A x v → B x v) (E : RationalDensity.Band B a b L U p q) :
    RationalDensity.Band A a b L U p q := by
  obtain ⟨l,r,J,K,W⟩ := E
  exact ⟨l,r,J,K,fun x v ax xb lx xr G=>W x v ax xb lx xr (S x v G)⟩

open CrossModulusComposition (joint compose common_envelope)

/-- Two dense relational graphs with one cross-modulus have the same
    completed output at every represented argument, using a common band
    witness at each precision rather than a single global selector. -/
theorem same_completed {A B : Graph} (ab : le a b) (DA : Dense A a b) (DB : Dense B a b)
    (M : CrossMod A B a b) {L U : Value → Prop} (I : InDomain a b L U) :
    NamedGraph.Agree (values A a b L U) (values B a b L U) := by
  have R := UniformTagReplacement.reverse M
  have XA := completed ab DA (compose DB M R) I
  have XB := completed ab DB (compose DA R M) I
  have DE : Dense (joint A B) a b := by
    intro t l u at' tb lt' tu
    obtain ⟨x,v,ax,xb,lx,xu,H⟩ := DA t l u at' tb lt' tu
    exact ⟨x,v,ax,xb,lx,xu,.inl H⟩
  have XE := completed ab DE (common_envelope DA DB M) I
  apply (RelationalTail.same_iff XA.1 XB.1 XA.2 XB.2).mpr
  apply JoinAudit.exact_enough XA.1 XB.1 XA.2 XB.2
  intro n
  obtain ⟨v,k,nk,l,u,E,Q,rfl⟩ := XE.1 n
  exact ⟨_,_,⟨k,nk,l,u,band_down (fun _ _ H=>.inl H) E,Q,rfl⟩,
    ⟨k,nk,l,u,band_down (fun _ _ H=>.inr H) E,Q,rfl⟩,rfl⟩

#print axioms thin
#print axioms completed
#print axioms same_completed
end UniformOrdinateCompletion
