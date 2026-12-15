import LedgerInteriorSupport
set_option autoImplicit false
namespace LedgerPaddingSupport
open ModulusZone (Value)
open CoordinateStocks (Native)
open AdjacentSplice (Adj Sat Same same_trans joined ends)
open ArbitraryTag (Table)
open LedgerOverlayTrail (Board)
open LedgerPaddingTransport (spliceBoard)
open LedgerPaddingChains (Chain)
open WindowAddition (left right)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic

def HasTag (G : Value → Value → Prop) (a b : Value) :=
  ∃ x y, le a x ∧ le x b ∧ G x y

def Physical (G : Value → Value → Prop) (a b : Value) :=
  ∃ p : Native, Same (left p) a ∧ Same (right p) b ∧ Nonempty (Table (Sat G) p)

private theorem node_order (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)

private theorem oneNode (k : Nat) (h : k<1) : k=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

theorem admits_one_cell {G : Value → Value → Prop} {a b : Value}
    (h : HasTag G a b) :
    ∃ p : Native, p.last=1 ∧ Same (left p) a ∧ Same (right p) b ∧ Nonempty (Table (Sat G) p) := by
  obtain ⟨x,y,l,r,g⟩ := h
  let D := (a.d*b.d)*x.d
  let A := a.v*b.d*x.d
  let B := b.v*a.d*x.d
  let T := x.v*a.d*b.d
  have dp : 0<D := mulPos (mulPos a.pos b.pos) x.pos
  have atag : A≤T := by
    have t := rightScale b.pos l
    dsimp only [le,A,T] at t ⊢
    simp only [slide,timesComm,switch] at t ⊢
    exact t
  have btag : T≤B := by
    have t := rightScale a.pos r
    dsimp only [le,B,T] at t ⊢
    simp only [slide,timesComm,switch] at t ⊢
    exact t
  let p : Native := ⟨D,dp,1,fun i=>if i=0 then A else B,
    fun i hi=>by
      obtain rfl := oneNode i hi
      exact tri atag btag⟩
  have X : Same x ⟨T,D,dp⟩ := by
    change x.v*D=T*x.d
    dsimp only [D,T]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  have pa : Same (left p) a := by
    change A*a.d=a.v*D
    dsimp only [D,A]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  have pb : Same (right p) b := by
    change B*b.d=b.v*D
    dsimp only [D,B]
    apply anti <;> simp only [slide,timesComm,switch] <;> exact refl _
  exact ⟨p,rfl,pa,pb,⟨{
    S := y.d, pos := y.pos, h := B-A, tag := fun _=>T, val := fun _=>y.v
    inside := fun i hi=>by obtain rfl := oneNode i hi; exact ⟨atag,btag⟩
    mesh := fun i hi=>by obtain rfl := oneNode i hi; exact refl _
    valid := fun _ _=>⟨x,y,g,X,rfl⟩ }⟩⟩

/-- On a genuinely positive requested span, an admitted rational tag is
    both necessary and sufficient. Zero-width requests need not have tags. -/
theorem physical_iff {G : Value → Value → Prop} {a b : Value} (ab : lt a b) :
    Physical G a b ↔ HasTag G a b := by
  constructor
  · rintro ⟨p,pa,pb,⟨P⟩⟩
    have n : p.last≠0 := by
      intro z
      have t : Same (left p) (right p) := by
        change p.node 0*p.stock=p.node p.last*p.stock
        rw [z]
      have w := same_trans pa.symm (same_trans t pb)
      change a.v*b.d=b.v*a.d at w
      exact noLt (w.symm ▸ refl _) ab
    have pos := Nat.pos_of_ne_zero n
    let x : Value := ⟨P.tag 0,p.stock,p.stockPos⟩
    have l : le (left p) x := rightScale p.stockPos (P.inside 0 pos).1
    have r : le x (right p) := rightScale p.stockPos (tri (P.inside 0 pos).2 (node_order p pos (Nat.le_refl _)))
    obtain ⟨t,z,g,tx,_⟩ := P.valid 0 pos
    exact ⟨t,z,GaugeReplay.carryLe pa tx.symm l,GaugeReplay.carryLe tx.symm pb r,g⟩
  intro h
  obtain ⟨p,_,a,b,T⟩ := admits_one_cell h
  exact ⟨p,a,b,T⟩

def recode (A : Board) : Board :=
  ⟨Sat A.graph,A.grid,
    { A.table with valid := fun i h=>⟨_,_,A.table.valid i h,rfl,rfl⟩ }⟩

theorem recode_read (A : Board) : (recode A).total=A.total := rfl

private theorem aliases {p q : Native} (s : Adj p q) :
    Same (left (joined s)) (left p) ∧ Same (right (joined s)) (right q) := by
  constructor
  · change (joined s).node 0*p.stock=p.node 0*(p.stock*q.stock)
    rw [(ends s).1,slide,timesComm q.stock p.stock]
  change (joined s).node (joined s).last*q.stock=q.node q.last*(p.stock*q.stock)
  rw [(ends s).2,slide]

private theorem common_budget (x y : Int) : ∃ n, x≤n ∧ y≤n := by
  by_cases h : x≤y
  · exact ⟨y,h,refl _⟩
  exact ⟨x,refl _,order (fun t=>h (weak t))⟩

theorem left_extension (A : Board) (a : Value)
    (h : HasTag A.graph a (left A.grid)) :
    ∃ X u, Chain (recode A) X u ∧ Same (left X.grid) a ∧ Same (right X.grid) (right A.grid) := by
  obtain ⟨p,_,pa,pb,⟨P⟩⟩ := admits_one_cell h
  have s : Adj p (recode A).grid := pb
  obtain ⟨W,l,r⟩ := common_budget (P.h*A.grid.stock) ((recode A).table.h*p.stock)
  exact ⟨_,_,Chain.left (Chain.self (recode A)) s P W l r,
    same_trans (aliases s).1 pa,(aliases s).2⟩

theorem right_extension (A : Board) (b : Value)
    (h : HasTag A.graph (right A.grid) b) :
    ∃ X u, Chain (recode A) X u ∧ Same (left X.grid) (left A.grid) ∧ Same (right X.grid) b := by
  obtain ⟨p,_,pa,pb,⟨P⟩⟩ := admits_one_cell h
  have s : Adj (recode A).grid p := pa.symm
  obtain ⟨W,l,r⟩ := common_budget ((recode A).table.h*p.stock) (P.h*A.grid.stock)
  exact ⟨_,_,Chain.right (Chain.self (recode A)) s P W l r,
    (aliases s).1,same_trans (aliases s).2 pb⟩

theorem boundary_left {A : Board} {a : Value} (h : lt a (left A.grid))
    (e : ∃ y, A.graph (left A.grid) y) :
    ∃ X u, Chain (recode A) X u ∧ Same (left X.grid) a ∧ Same (right X.grid) (right A.grid) := by
  obtain ⟨y,g⟩ := e
  exact left_extension A a ⟨_,y,weak h,refl _,g⟩

theorem boundary_right {A : Board} {b : Value} (h : lt (right A.grid) b)
    (e : ∃ y, A.graph (right A.grid) y) :
    ∃ X u, Chain (recode A) X u ∧ Same (left X.grid) (left A.grid) ∧ Same (right X.grid) b := by
  obtain ⟨y,g⟩ := e
  exact right_extension A b ⟨_,y,refl _,weak h,g⟩

#print axioms admits_one_cell
#print axioms physical_iff
#print axioms recode_read
#print axioms left_extension
#print axioms right_extension
#print axioms boundary_left
#print axioms boundary_right
end LedgerPaddingSupport
