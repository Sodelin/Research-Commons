import LedgerPaddingSupport
set_option autoImplicit false
namespace LedgerPartitionSupport
open ModulusZone (Value)
open CoordinateStocks (Native)
open AdjacentSplice (Adj Sat Same same_trans joined ends splice nodes glue)
open ArbitraryTag (Table)
open LedgerPaddingSupport (HasTag admits_one_cell)
open WindowAddition (left right)
open WindowSlope (le)
open SignedOrderCore PairArithmetic

def vertex (p : Native) (i : Nat) : Value := ⟨p.node i,p.stock,p.stockPos⟩

def Covered (G : Value → Value → Prop) (q : Native) :=
  ∀ i, i<q.last → HasTag G (vertex q i) (vertex q (i+1))

def Realized (G : Value → Value → Prop) (q : Native) :=
  ∃ p : Native, p.last=q.last ∧
    (∀ i,i≤q.last → Same (vertex p i) (vertex q i)) ∧ Nonempty (Table (Sat G) p)

private theorem flatten_tag {G : Value → Value → Prop} {a b : Value}
    (t : Sat (Sat G) a b) : Sat G a b := by
  obtain ⟨u,v,⟨x,y,t,ux,vy⟩,ab,bb⟩ := t
  exact ⟨x,y,t,same_trans ux ab,same_trans vy bb⟩

private def flatten {G : Value → Value → Prop} {p : Native} (A : Table (Sat (Sat G)) p) :
    Table (Sat G) p :=
  { A with valid := fun i h => flatten_tag (A.valid i h) }

private theorem budget (x y : Int) : ∃ h,x≤h∧y≤h := by
  by_cases e : x≤y
  · exact ⟨y,e,refl _⟩
  exact ⟨x,refl _,order (fun f=>e (weak f))⟩

private theorem keep_left {p b : Native} (a : Adj p b) {i : Nat} (h : i≤p.last) :
    Same (vertex (joined a) i) (vertex p i) := by
  have e : (joined a).node i=p.node i*b.stock := by
    change glue p.last (fun j=>p.node j*b.stock) (fun j=>b.node j*p.stock) i=_
    cases Nat.eq_or_lt_of_le h with
    | inl z =>
      subst i
      rw [glue,if_neg (Nat.lt_irrefl _),Nat.sub_self]
      exact a.symm
    | inr t => rw [glue,if_pos t]
  change (joined a).node i*p.stock=p.node i*(p.stock*b.stock)
  rw [e,slide,timesComm b.stock p.stock]

private theorem keep_last {p b : Native} (a : Adj p b) :
    Same (right (joined a)) (right b) := by
  change (joined a).node (joined a).last*b.stock=b.node b.last*(p.stock*b.stock)
  rw [(ends a).2,slide]

private theorem seed (G : Value → Value → Prop) (q : Native) :
    ∃ p : Native, p.last=0 ∧ Same (vertex p 0) (vertex q 0) ∧ Nonempty (Table (Sat G) p) := by
  let p : Native := ⟨q.stock,q.stockPos,0,fun _=>q.node 0,
    fun i h=>False.elim (Nat.not_lt_zero i h)⟩
  exact ⟨p,rfl,rfl,⟨{
    S:=1, pos:=positive 0, h:=0, tag:=fun _=>0, val:=fun _=>0
    inside:=fun i h=>False.elim (Nat.not_lt_zero i h)
    mesh:=fun i h=>False.elim (Nat.not_lt_zero i h)
    valid:=fun i h=>False.elim (Nat.not_lt_zero i h) }⟩⟩

/-- Literal list of visited boundary positions is preserved up to rational
    alias, even at repeated nodes. Choosing one tag is local to each cell. -/
theorem construct {G : Value → Value → Prop} {q : Native} (h : Covered G q) : Realized G q := by
  have aux (n : Nat) (hq : n≤q.last) :
      ∃ p : Native, p.last=n ∧ (∀ i,i≤n → Same (vertex p i) (vertex q i)) ∧
        Nonempty (Table (Sat G) p) := by
    induction n with
    | zero =>
      obtain ⟨p,pl,s,T⟩ := seed G q
      exact ⟨p,pl,fun i x=>Nat.eq_zero_of_le_zero x ▸ s,T⟩
    | succ n ih =>
      obtain ⟨p,pl,hp,⟨A⟩⟩ := ih (Nat.le_of_lt hq)
      obtain ⟨b,bl,lf,rt,⟨B⟩⟩ := admits_one_cell (h n hq)
      have endp : Same (right p) (vertex q n) := by
        change Same (vertex p p.last) (vertex q n)
        rw [pl]
        exact hp n (Nat.le_refl _)
      have s : Adj p b := same_trans endp lf.symm
      obtain ⟨z,l,r⟩ := budget (A.h*b.stock) (B.h*p.stock)
      let p' := joined s
      have count : p'.last=n+1 := by
        change p.last+b.last=n+1
        rw [pl,bl]
      refine ⟨p',count,?_ ,⟨flatten (splice s A B z l r)⟩⟩
      intro i ii
      cases Nat.eq_or_lt_of_le ii with
      | inl e =>
        subst i
        have t := same_trans (keep_last s) rt
        change Same (vertex p' p'.last) (vertex q (n+1)) at t
        rw [count] at t
        exact t
      | inr t =>
        have u := Nat.le_of_lt_succ t
        have v : i≤p.last := pl.symm ▸ u
        exact same_trans (keep_left s v) (hp i u)
  exact aux q.last (Nat.le_refl _)

theorem extract {G : Value → Value → Prop} {q : Native} (h : Realized G q) : Covered G q := by
  obtain ⟨p,count,align,⟨P⟩⟩ := h
  intro i hi
  have ip : i<p.last := count.symm ▸ hi
  obtain ⟨x,y,g,tx,_⟩ := P.valid i ip
  let t : Value := ⟨P.tag i,p.stock,p.stockPos⟩
  have xt : Same x t := tx
  have a : le (vertex p i) t := rightScale p.stockPos (P.inside i ip).1
  have b : le t (vertex p (i+1)) := rightScale p.stockPos (P.inside i ip).2
  exact ⟨x,y,GaugeReplay.carryLe (align i (Nat.le_of_lt hi)) xt.symm a,
    GaugeReplay.carryLe xt.symm (align (i+1) hi) b,g⟩

theorem physical_partition_iff {G : Value → Value → Prop} {q : Native} :
    Realized G q ↔ Covered G q :=
  ⟨extract,construct⟩

#print axioms construct
#print axioms extract
#print axioms physical_partition_iff
end LedgerPartitionSupport
