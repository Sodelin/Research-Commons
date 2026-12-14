import Strict
set_option autoImplicit false
namespace CanonicalContour
open QuarterArcBridge ContourSquare Strict

-- Executable stock, including the entire table of rescaled speed numerators.
-- No choice of witnesses from existential propositions. No division.
def table (d : Int) (x : Nat → Int) : Nat → Int × (Nat → Int)
  | 0 => (1, fun _ => 0)
  | n+1 =>
    let t := table d x n
    let D := den d (x n)
    (t.1*D, fun i => if i=n then 2*(d*d)*t.1 else t.2 i*D)

theorem table_spec (d : Int) (x : Nat → Int) (hd : 0<d) (n : Nat) :
    0<(table d x n).1 ∧
    ∀ i, i<n → SpeedReceipt d (table d x n).1 (x i) ((table d x n).2 i) := by
  induction n with
  | zero => exact ⟨by change (0:Int)<1; decide, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    have h := ContourArcBand.den_pos d (x n) hd
    rw [table]
    refine ⟨Int.mul_pos ih.1 h,?_⟩
    intro i hi
    dsimp only
    if e : i=n then
      subst i
      rw [if_pos rfl]
      exact ⟨Int.le_of_lt (Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos hd hd)) ih.1),
        by simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]⟩
    else
      obtain ⟨a,b⟩ := ih.2 i (by omega)
      rw [if_neg e]
      exact ⟨Int.mul_nonneg a (Int.le_of_lt h), by rw [←Int.mul_assoc,b,Int.mul_assoc]⟩

-- sample n returns the integer numerator and denominator of one specific
-- mirrored-square midpoint reading on n+1 equal cells, for positive n.
def sample (n : Int) : Int × Int :=
  let x := fun i : Nat => (i : Int)
  let m := (n+1).toNat
  let t := table (2*(n+1)) (center x) m
  (total (read x t.2) m, 2*(n+1)*t.1)

theorem realization {k n : Int} (hk : 0<k) (hn : k≤n) :
    Sq k (sample n).1 (sample n).2 := by
  have d : 0<n+1 := by omega
  let g : Grid k := ⟨fun i => (i:Int),(n+1).toNat,n+1,1,d,
    ⟨rfl,Int.toNat_of_nonneg (Int.le_of_lt d)⟩,
    fun i _ => by dsimp only; exact ⟨Int.ofNat_nonneg i,by omega,by omega⟩,
    by rw [Int.mul_one]; omega⟩
  let t := table (2*g.d) (center g.x) g.n
  have h := table_spec (2*g.d) (center g.x) (Int.mul_pos (by decide) g.hd) g.n
  exact ⟨g,t.1,read g.x t.2,h.1,fun i hi => pair _ _ _ _ _ g.hd (h.2 i hi),rfl,rfl⟩

def Tail (k v r : Int) : Prop := ∃ n, k≤n ∧ v=(sample n).1 ∧ r=(sample n).2

theorem supplied : Supply Tail := fun k _ => ⟨_,_,k,Int.le_refl _,rfl,rfl⟩
theorem sound : Sound Tail := by
  rintro k _ _ hk ⟨n,hn,rfl,rfl⟩
  exact sq_sound _ _ _ hk (realization hk hn)

theorem names (a b : Int) (hb : 0<b) :
    ((Lower Tail a b ↔ Lower Arc a b) ∧ (Upper Tail a b ↔ Upper Arc a b)) ∧
    ((Lower Tail a b ↔ Lower Sq a b) ∧ (Upper Tail a b ↔ Upper Sq a b)) := by
  obtain ⟨l,u⟩ := transfer supplied sound a b hb
  obtain ⟨⟨p,q⟩,⟨r,s⟩⟩ := endpoint_names a b hb
  exact ⟨⟨l.trans r.symm,u.trans s.symm⟩,⟨l.trans p.symm,u.trans q.symm⟩⟩

#print axioms table_spec
#print axioms realization
#print axioms names

-- The two readings need not use the same mesh, scale, stock or even shape.
-- The only shared parameter is the demanded accuracy. One-sided proof.
theorem gap {P Q : Family} (s : Sound P) (t : Sound Q)
    {k v r w d : Int} (hk : 0<k) (p : P k v r) (q : Q k w d) :
    k*(d*v-r*w)<2*(r*d) := by
  obtain ⟨hr,x,_,hi,wx⟩ := s _ _ _ hk p
  obtain ⟨hd,y,lo,_,wy⟩ := t _ _ _ hk q
  have h := Int.mul_le_mul_of_nonneg_left hi
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hk hd) y.pos))
  have l := Int.mul_le_mul_of_nonneg_left lo
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hk hr) x.pos))
  have c := Int.mul_le_mul_of_nonneg_left (cross x y)
    (Int.le_of_lt (Int.mul_pos hk (Int.mul_pos hr hd)))
  have a := Int.mul_lt_mul_of_pos_left wx (Int.mul_pos y.pos (Int.mul_pos hr hd))
  have b := Int.mul_lt_mul_of_pos_left wy (Int.mul_pos x.pos (Int.mul_pos hr hd))
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.mul_pos x.pos y.pos))
  rw [show 2*(r*d)=r*d+r*d by omega,Int.mul_add]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at a b c h l ⊢
  omega

def Close (m : Int) (a b : Int × Int) : Prop :=
  0<a.2 ∧ 0<b.2 ∧ m*(b.2*a.1-a.2*b.1)<a.2*b.2 ∧ m*(a.2*b.1-b.2*a.1)<a.2*b.2

theorem accuracy {P : Family} (s : Sound P)
    {m n v r : Int} (hm : 0<m) (hn : 2*m≤n) (p : P (2*m) v r) :
    Close m (sample n) (v,r) := by
  have k := Int.mul_pos (show (0:Int)<2 by decide) hm
  have h : Tail (2*m) (sample n).1 (sample n).2 := ⟨n,hn,rfl,rfl⟩
  have a := gap sound s k h p
  have b := gap s sound k p h
  rw [Int.mul_assoc] at a
  rw [Int.mul_assoc,Int.mul_comm r (sample n).2] at b
  exact ⟨(sound _ _ _ k h).1,(s _ _ _ k p).1,
      Int.lt_of_mul_lt_mul_left a (by decide),Int.lt_of_mul_lt_mul_left b (by decide)⟩

theorem cauchy {m n j : Int} (hm : 0<m) (hn : 2*m≤n) (hj : 2*m≤j) :
    Close m (sample n) (sample j) :=
  accuracy sound hm hn ⟨j,hj,rfl,rfl⟩

theorem unrelated {m n v r : Int} (hm : 0<m) (hn : 2*m≤n)
    (p : Arc (2*m) v r ∨ Sq (2*m) v r) : Close m (sample n) (v,r) :=
  p.elim (accuracy arc_sound hm hn) (accuracy sq_sound hm hn)

#print axioms gap
#print axioms accuracy
#print axioms cauchy
#print axioms unrelated
end CanonicalContour
