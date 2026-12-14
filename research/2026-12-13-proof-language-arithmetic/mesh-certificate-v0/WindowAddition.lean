import SatLip
import JoinAddition
set_option autoImplicit false
namespace WindowAddition
open ModulusZone CoordinateStocks RelationalTail AdjacentSplice SignedOrderCore

def left (p : Native) : Value := ⟨p.node 0,p.stock,p.stockPos⟩
def right (p : Native) : Value := ⟨p.node p.last,p.stock,p.stockPos⟩

def window (G : Value → Value → Prop) (a b : Value) : Family :=
  fun n x => ∃ p : Native, Same (left p) a ∧ Same (right p) b ∧
    Output (Sat G) p (Int.ofNat n+1) x

theorem join_readings {G : Value → Value → Prop} {a b c x y : Value} {n : Nat}
    (l : window G a b n x) (r : window G b c n y) :
    window G a c n (RelationalTail.plus x y) := by
  obtain ⟨p,pa,pb,P⟩ := l
  obtain ⟨q,qb,qc,Q⟩ := r
  have sym {u v : Value} (h : Same u v) : Same v u := h.symm
  have adj : Adj p q := AdjacentSplice.same_trans pb (sym qb)
  have e := ends adj
  have first : Same (left (joined adj)) (left p) := by
    change (joined adj).node 0 * p.stock = p.node 0 * (p.stock*q.stock)
    rw [e.1, SignedOrderCore.slide (p.node 0) q.stock p.stock, PairArithmetic.timesComm q.stock p.stock]
  have last : Same (right (joined adj)) (right q) := by
    change (joined adj).node (joined adj).last * q.stock =
      q.node q.last * (p.stock*q.stock)
    rw [e.2, ←SignedOrderCore.slide]
  exact ⟨joined adj, AdjacentSplice.same_trans first pa, AdjacentSplice.same_trans last qc,
    raw_join adj (fun _ _ h => AdjacentSplice.stable h) P Q⟩

theorem cofinal_triples {G : Value → Value → Prop} {a b c : Value}
    (sl : ∀ n, ∃ x, window G a b n x) (sr : ∀ n, ∃ y, window G b c n y) :
    ∀ n, ∃ x y, Late (window G a b) n x ∧ Late (window G b c) n y ∧
      Late (window G a c) n (RelationalTail.plus x y) := by
  intro n
  obtain ⟨x,l⟩ := sl n
  obtain ⟨y,r⟩ := sr n
  exact ⟨x,y,⟨n,Nat.le_refl n,l⟩,⟨n,Nat.le_refl n,r⟩,⟨n,Nat.le_refl n,join_readings l r⟩⟩

theorem add_lower {G : Value → Value → Prop} {a b c : Value}
    (sl : ∀ n, ∃ x, window G a b n x) (sr : ∀ n, ∃ y, window G b c n y)
    (cl : Cauchy (window G a b)) (cr : Cauchy (window G b c))
    (cw : Cauchy (window G a c)) (p : Value) :
    Lower (window G a c) p ↔ ∃ q r, Lower (window G a b) q ∧
      Lower (window G b c) r ∧ RelationalTail.lt p (RelationalTail.plus q r) :=
  JoinAudit.exact_add cl cr cw (cofinal_triples sl sr) p

#print axioms join_readings
#print axioms cofinal_triples
#print axioms add_lower
end WindowAddition
