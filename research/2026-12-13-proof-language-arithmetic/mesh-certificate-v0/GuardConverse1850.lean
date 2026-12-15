import FiniteMarginCover1845
set_option autoImplicit false
namespace GuardConverse
open RationalProgram
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open PoleFixture (In Box)
open RelationalTail (Sep)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
variable {a b x y z w : Value} {n m k : Int}


private theorem reserve (h : 2*x.d≤n*x.v) (e : ¬Sep n y x) : y.d≤n*y.v := by
  apply order
  intro u
  have p := rightScale y.pos h
  have q := rightScale x.pos (weak u)
  rw [slide 2,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul] at p
  have g := orderJoin p (negOrder q)
  rw [timesComm y.d x.d,asc,inverse,Int.add_zero,timesComm x.d y.d,slide n,slide n,
    ←Int.sub_eq_add_neg,←timesSub] at g
  exact e g
private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have w := scale x.pos q
  apply unscale y.pos
  simp only [slide,switch,timesComm] at v w ⊢
  exact tri v w

private theorem both_true {l r : Bool} (e : (l && r) = true) : l=true ∧ r=true := by
  cases l <;> cases r <;> first | exact ⟨rfl,rfl⟩ | cases e

private theorem clash (x : Value) (p : x.d ≤ n*x.v) (q : x.d ≤ n*(-x.v)) : False := by
  rw [timesNeg] at q
  have r := tri p (tri (show n*x.v ≤ n*x.v from refl _) (negOrder q |> fun z => by rw [Int.neg_neg] at z; exact z))
  have z := negOrder (weak x.pos)
  rw [Int.neg_zero] at z
  exact noLt (tri r z) x.pos

theorem common {s : Tree} {f : Form} (h : scan f n m s a b = true) (p : 0<m)
    (B : ∀ x y, In a b x → In a b y → Near m x y → Near n (eval f x) (eval f y)) :
    (∀ x, In a b x → (eval f x).d ≤ n*(eval f x).v) ∨
    (∀ x, In a b x → (eval f x).d ≤ n*(-(eval f x).v)) := by
  induction s generalizing a b with
  | leaf =>
    obtain ⟨v,q⟩ := both_true h
    have w : ¬Sep m a b := of_decide_eq_true (p:=¬a.d*b.d≤m*(b.v*a.d-a.v*b.d)) v
    have U (x) (g : In a b x) := B a x ⟨refl _,trans g.1 g.2⟩ g
      ⟨fun r => w (CutMesh.right p g.2 r),fun r => noLt g.1 (RelationalTail.pos p r)⟩
    rcases of_decide_eq_true q with l|r
    · exact .inl fun x g=>reserve l (U x g).2
    exact .inr fun x g=>reserve (x:=OrientedCut.neg (eval f a)) (y:=OrientedCut.neg (eval f x)) r
      (mt OrientedCut.reflected.mp (U x g).1)
  | split c L R i j =>
    obtain ⟨o,q⟩ := both_true h
    obtain ⟨l,r⟩ := both_true q
    have e : le a c ∧ le c b := of_decide_eq_true (p:=a.v*c.d≤c.v*a.d ∧ c.v*b.d≤b.v*c.d) o
    have A := i l (fun x y u v=>B x y ⟨u.1,trans u.2 e.2⟩ ⟨v.1,trans v.2 e.2⟩)
    have D := j r (fun x y u v=>B x y ⟨trans e.1 u.1,u.2⟩ ⟨trans e.1 v.1,v.2⟩)
    have merge {P : Value → Prop} (s : ∀ x, In a c x → P x) (t : ∀ x, In c b x → P x) :
        ∀ x, In a b x → P x := by
      intro x g
      by_cases w : x.v*c.d<c.v*x.d
      · exact s x ⟨g.1,weak w⟩
      exact t x ⟨order w,g.2⟩
    rcases A with A|A <;> rcases D with D|D
    · exact .inl (merge A D)
    · exact False.elim (clash _ (A c ⟨e.1,refl _⟩) (D c ⟨refl _,e.2⟩))
    · exact False.elim (clash _ (D c ⟨refl _,e.2⟩) (A c ⟨e.1,refl _⟩))
    exact .inr (merge A D)
#print axioms common
open FiniteMarginCover
theorem collapse (ds : List Value) (ab : le a b) :
    (∃ cells, Covers cells a b ∧ ∀ c ∈ cells, Local (fun t => FiniteHornerModulus.eval t ds) c) ↔
    Local (fun t => FiniteHornerModulus.eval t ds) (a,b) := by
  constructor
  · rintro ⟨cells,C,H⟩
    obtain ⟨k,s,T⟩ := (QuotientPacket.guard_iff ds ab).mp (guard _ cells C H)
    obtain ⟨v,w⟩ := both_true T
    obtain ⟨q,t⟩ := both_true w
    have kp : 0<k := of_decide_eq_true q
    obtain ⟨d,e⟩ := modulus (sound v) kp
    rcases common t d e with A|A
    · left
      refine ⟨⟨1,k,kp⟩,positive 0,?_⟩
      intro x g
      have h := A x g
      rw [QuotientPacket.expression_eval,timesComm k] at h
      unfold le
      rw [Int.one_mul]
      exact h
    right
    refine ⟨⟨-1,k,kp⟩,by change (0:Int)< -(-1:Int); rw [Int.neg_neg]; exact positive 0,?_⟩
    intro x g
    have h := A x g
    rw [QuotientPacket.expression_eval,timesNeg,timesComm k] at h
    have r := negOrder h
    rw [Int.neg_neg] at r
    unfold le
    rw [RationalProgram.nt,Int.one_mul]
    exact r
  intro H
  refine ⟨[(a,b)],fun t g=>⟨(a,b),List.mem_cons_self,g⟩,?_⟩
  intro c e
  cases e with
  | head => exact H
  | tail _ e => exact False.elim (List.not_mem_nil e)
#print axioms collapse
end GuardConverse
