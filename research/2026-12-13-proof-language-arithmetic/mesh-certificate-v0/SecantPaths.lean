import NamedSlope
import FixedSorted
set_option autoImplicit false
namespace SecantPaths
open ModulusZone RelationalTail WindowSlope SignedOrderCore PairArithmetic WindowAddition
open NamedGraph (Agree)
open EndpointMotion (add)
open MovingWindow (Near)
variable {D : Value → Prop} {G : Value → Value → Prop}
variable {X Y A B F : Family} {k : Int} {r s : Value}

private theorem cancel (a b : Int) : a+b-a=b := by
  rw [comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

private theorem norm (x y : Value) :
    (add x y).v*x.d-x.v*(add x y).d=(x.d*x.d)*y.v := by
  dsimp only [add,AdjacentSplice.plus]
  rw [distributeLeft,slide,timesComm y.d x.d,cancel,slide,timesComm]


private theorem one (x : Int) : x*1=x := by
  have e := next 0 x
  change 1*x=0*x+x at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  rw [timesComm];exact e


private theorem double (hk : 0<k) : 0<2*k := mulPos (positive 1) hk
private theorem bigger (hk : 0<k) : k<2*k := by
  have e := ltScale hk (show (1:Int)<2 from refl _)
  rw [one,timesComm k 2] at e
  exact e

private theorem roomL (x : Value) (hk : 0<k) :
    ∃ q, Sep (2*k) q x ∧ ¬Sep k q x := by
  let u : Value := ⟨-1,2*k,double hk⟩
  refine ⟨add x u,?_⟩
  have e : x.v*(add x u).d-(add x u).v*x.d=x.d*x.d := by
    rw [←diff (x.v*(add x u).d),norm]
    change -((x.d*x.d)*(-1))=_
    rw [timesNeg,one,Int.neg_neg]
  unfold RelationalTail.Sep
  rw [e,timesComm (add x u).d x.d]
  change x.d*(x.d*(2*k))≤(2*k)*(x.d*x.d) ∧ ¬x.d*(x.d*(2*k))≤k*(x.d*x.d)
  rw [←slide,timesComm (2*k) (x.d*x.d),timesComm k (x.d*x.d)]
  exact ⟨refl _,fun h => noLt h (ltScale (mulPos x.pos x.pos) (bigger hk))⟩

private theorem roomU (x : Value) (hk : 0<k) :
    ∃ q, Sep (2*k) x q ∧ ¬Sep k x q := by
  let u : Value := ⟨1,2*k,double hk⟩
  refine ⟨add x u,?_⟩
  have e : (add x u).v*x.d-x.v*(add x u).d=x.d*x.d := by
    rw [norm]
    exact one _
  unfold RelationalTail.Sep
  rw [e]
  change x.d*(x.d*(2*k))≤(2*k)*(x.d*x.d) ∧ ¬x.d*(x.d*(2*k))≤k*(x.d*x.d)
  rw [←slide,timesComm (2*k) (x.d*x.d),timesComm k (x.d*x.d)]
  exact ⟨refl _,fun h => noLt h (ltScale (mulPos x.pos x.pos) (bigger hk))⟩


-- A path may use a new width, stock and mesh on each observation.
-- Only local capture by every strict neighborhood is required.
def Follows (G : Value → Value → Prop) (X F : Family) :=
  ∀ r s, NamedSlope.Inside X r s → ∃ n, ∀ z, Late F n z →
    ∃ a b i w, le r a ∧ le b s ∧ lt a b ∧ window G a b i w ∧
      AdjacentSplice.Same (area a b z) w

def Captures (Y F : Family) :=
  ∀ l u, Lower Y l → Upper Y u → ∃ n, ∀ z, Late F n z → le l z ∧ le z u

theorem from_paths (h : NamedSlope.Trap G X Y) (t : Follows G X F) : Captures Y F := by
  intro l u ll uu
  obtain ⟨a,b,la,ub,g⟩ := h l u ll uu
  obtain ⟨n,v⟩ := t a b ⟨la,ub⟩
  refine ⟨n,?_⟩
  intro z hz
  obtain ⟨r,s,i,w,ar,sb,rs,f,e⟩ := v z hz
  have p : 0<AdjacentSplice.delta s r := (gap _ _).mp rs
  have d := mulPos s.pos r.pos
  have q := band (subband g ar sb) f
  have norm {v j : Value} (t : le (area r s v) (area r s j)) : le v j := by
    dsimp only [le,area] at t
    rw [slide (AdjacentSplice.delta s r) v.v,slide (AdjacentSplice.delta s r) j.v,
      switch v.v,switch j.v] at t
    exact unscale d (unscale p t)
  have tr {x y z : Value} (u : le x y) (v : le y z) : le x z := by
    have l' := scale z.pos u
    have r' := scale x.pos v
    rw [switch z.d x.v,timesComm z.d y.d,switch x.v y.d,switch z.d y.v,
      timesComm z.d x.d,switch y.v x.d] at l'
    rw [switch x.d z.v,timesComm x.d y.d,switch z.v y.d] at r'
    exact unscale y.pos (tri l' r')
  have left : le (area r s z) w := by unfold le; rw [show (area r s z).v*w.d=w.v*(area r s z).d from e];exact refl _
  have right : le w (area r s z) := by unfold le; rw [show (area r s z).v*w.d=w.v*(area r s z).d from e];exact refl _
  exact ⟨norm (tr q.1 right),norm (tr left q.2)⟩

theorem converge (sy : Supply Y) (cy : Cauchy Y) (t : Captures Y F) : Agree F Y := by
  have both (k : Int) (hk : 0<k) : ∃ n, ∀ z y, Late F n z → Late Y n y → Near k z y := by
    have h2 := double hk
    have h4 := double h2
    have h16 := double (double h4)
    obtain ⟨i,f⟩ := cy _ h16
    obtain ⟨j,g⟩ := cy _ h2
    obtain ⟨x,hx⟩ := sy (i+j)
    have xi := lower_cutoff (Nat.le_add_right _ _) hx
    have xj := lower_cutoff (Nat.le_add_left _ _) hx
    obtain ⟨l,d,q⟩ := roomL x h4
    obtain ⟨u,e,r⟩ := roomU x h4
    have ll : Lower Y l := ⟨_,h16,i,fun y b =>
      (RelationalTail.split d y).resolve_right (f _ _ xi b)⟩
    have uu : Upper Y u := ⟨_,h16,i,fun y b =>
      (RelationalTail.split e y).resolve_left (f _ _ b xi)⟩
    obtain ⟨m,h⟩ := t l u ll uu
    refine ⟨m+j,?_⟩
    intro z y hz hy
    obtain ⟨lz,zu⟩ := h z (lower_cutoff (Nat.le_add_right _ _) hz)
    have yj := lower_cutoff (Nat.le_add_left _ _) hy
    constructor
    · intro bad
      have b := (RelationalTail.split bad x).resolve_right (g _ _ yj xj)
      exact noLt lz (RelationalTail.pos h4 ((RelationalTail.split b l).resolve_right q))
    · intro bad
      have b := (RelationalTail.split bad x).resolve_left (g _ _ xj yj)
      exact noLt zu (RelationalTail.pos h4 ((RelationalTail.split b u).resolve_left r))
  constructor <;> intro k hk <;> obtain ⟨n,h⟩ := both k hk
  · exact ⟨n,fun _ _ a b => (h _ _ a b).2⟩
  · exact ⟨n,fun _ _ a b => (h _ _ b a).1⟩

theorem shrinking (sy : Supply Y) (cy : Cauchy Y) (h : NamedSlope.Trap G X Y)
    (s : Supply F) (t : Follows G X F) :
    Cauchy F ∧ ∀ p, (Lower F p ↔ Lower Y p) ∧ (Upper F p ↔ Upper Y p) := by
  have e := converge sy cy (from_paths h t)
  exact ⟨(NamedGraph.trans sy e ⟨e.2,e.1⟩).1,FixedSorted.both s sy e⟩

theorem aligned (sy : Supply Y) (cy : Cauchy Y) (h : NamedSlope.Trap G X Y)
    (i : ∀ r s, NamedSlope.Inside X r s → NamedSlope.Inside A r s)
    (j : ∀ r s, NamedSlope.Inside X r s → NamedSlope.Inside B r s)
    (s : Supply (NamedSlope.Quotients D G A B)) :
    Cauchy (NamedSlope.Quotients D G A B) ∧ ∀ p,
      (Lower (NamedSlope.Quotients D G A B) p ↔ Lower Y p) ∧
      (Upper (NamedSlope.Quotients D G A B) p ↔ Upper Y p) := by
  have e : Agree (NamedSlope.Quotients D G A B) Y := by
    apply converge sy cy
    intro l u q v
    obtain ⟨a,b,r,z,g⟩ := h l u q v
    exact NamedSlope.eventual g (i _ _ ⟨r,z⟩) (j _ _ ⟨r,z⟩)
  exact ⟨(NamedGraph.trans sy e ⟨e.2,e.1⟩).1,FixedSorted.both s sy e⟩

#print axioms from_paths
#print axioms converge
#print axioms shrinking
#print axioms aligned

theorem equivalent (sx : Supply X) (sy : Supply Y) (cy : Cauchy Y) (h : NamedSlope.Trap G X Y)
    (sa : Supply A) (sb : Supply B) (a : Agree A X) (b : Agree B X)
    (s : Supply (NamedSlope.Quotients D G A B)) :
    Cauchy (NamedSlope.Quotients D G A B) ∧ ∀ p,
      (Lower (NamedSlope.Quotients D G A B) p ↔ Lower Y p) ∧
      (Upper (NamedSlope.Quotients D G A B) p ↔ Upper Y p) := by
  have f := FixedSorted.both sa sx a
  have g := FixedSorted.both sb sx b
  exact aligned sy cy h (fun r t d => ⟨(f r).1.mpr d.1,(f t).2.mpr d.2⟩)
    (fun r t d => ⟨(g r).1.mpr d.1,(g t).2.mpr d.2⟩) s

#print axioms equivalent
end SecantPaths
