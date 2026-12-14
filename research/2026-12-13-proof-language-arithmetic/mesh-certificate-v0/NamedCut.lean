import Init
import Init.Omega
set_option autoImplicit false
namespace NamedCut

structure Sample where
  label : Nat
  value : Int

-- Payload is the proposed total, with signed lower and upper residuals.
structure Claim where
  total : Int
  lower : Int
  upper : Int

def plus (r s : Claim) : Claim :=
  ⟨r.total+s.total,r.lower+s.lower,r.upper+s.upper⟩

def values (xs : List Sample) : Int := (xs.map Sample.value).sum

def Receipt (I O : List Sample) (r : Claim) : Prop :=
  r.lower≤values O-values I-r.total ∧ values O-values I-r.total≤r.upper

private theorem values_append (a b : List Sample) :
    values (a++b)=values a+values b := by
  induction a with
  | nil => simp only [values,List.nil_append,List.map_nil,List.sum_nil,Int.zero_add]
  | cons x a ih =>
    change x.value+values (a++b)=x.value+values a+values b
    rw [ih,Int.add_assoc]

theorem atom (a b : Sample) (r : Claim)
    (lo : r.lower≤b.value-a.value-r.total)
    (hi : b.value-a.value-r.total≤r.upper) : Receipt [a] [b] r := by
  simpa only [Receipt,values,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    using (show r.lower≤b.value-a.value-r.total ∧ b.value-a.value-r.total≤r.upper from ⟨lo,hi⟩)

theorem wire (a : Sample) : Receipt [a] [a] ⟨0,0,0⟩ := by
  apply atom
  · change 0≤a.value-a.value-0; omega
  · change a.value-a.value-0≤0; omega

theorem join {I J O P : List Sample} {r s : Claim}
    (a : Receipt I O r) (b : Receipt J P s) : Receipt (I++J) (O++P) (plus r s) := by
  unfold Receipt at *
  rw [values_append,values_append]
  simp only [plus]
  obtain ⟨al,ah⟩ := a
  obtain ⟨bl,bh⟩ := b
  constructor <;> omega


-- A repeated named tape can be cut as a unit; there is no search for its members.
theorem cutTape (T I I' O O' : List Sample) {r : Claim}
    (a : Receipt (I++(T++I')) (O++(T++O')) r) : Receipt (I++I') (O++O') r := by
  unfold Receipt at *
  simp only [values_append] at a ⊢
  obtain ⟨l,u⟩ := a
  constructor <;> omega

theorem cut (sample : Sample) (I I' O O' : List Sample) {r : Claim}
    (a : Receipt (I++sample::I') (O++sample::O') r) : Receipt (I++I') (O++O') r :=
  cutTape [sample] I I' O O' a

theorem infer_chain (middle : List Sample) {I O : List Sample} {r s : Claim}
    (a : Receipt I middle r) (b : Receipt middle O s) :
    Receipt I O (plus r s) := by
  have m := join a b
  have h : Receipt (I++(middle++[])) ([]++(middle++O)) (plus r s) := by
    simpa only [List.append_nil,List.nil_append] using m
  have z := cutTape middle I [] [] O h
  simpa only [List.append_nil,List.nil_append] using z

theorem reverse {I O : List Sample} {r : Claim}
    (a : Receipt I O r) : Receipt O I ⟨-r.total,-r.upper,-r.lower⟩ := by
  unfold Receipt at a
  change -r.upper≤values I-values O-(-r.total) ∧ values I-values O-(-r.total)≤ -r.lower
  obtain ⟨l,u⟩ := a
  constructor <;> omega

-- Exact term tactics: these expand to the named rule and do not search for a match.
syntax "receipt_join(" term "," term ")" : term
macro_rules
  | `(receipt_join($a,$b)) => `(NamedCut.join $a $b)

syntax "receipt_cut(" term "," term "," term "," term "," term "," term ")" : term
macro_rules
  | `(receipt_cut($s,$i,$j,$o,$p,$a)) => `(NamedCut.cut $s $i $j $o $p $a)

def x₀ : Sample := ⟨0,0⟩
def x₁ : Sample := ⟨1,3⟩
def x₂ : Sample := ⟨1,7⟩
def x₃ : Sample := ⟨2,10⟩
def t₀ : Claim := ⟨3,0,0⟩
def t₁ : Claim := ⟨4,0,0⟩
def t₂ : Claim := ⟨3,0,0⟩

-- The rows are joined in a deliberately scrambled order. The two different
-- samples named 1 are cut separately, not decoded by label alone.
theorem explicit_scrambled_replay : Receipt [x₀] [x₃] (plus (plus t₂ t₀) t₁) := by
  have a : Receipt [x₀] [x₁] t₀ := atom _ _ _ (by decide) (by decide)
  have b : Receipt [x₁] [x₂] t₁ := atom _ _ _ (by decide) (by decide)
  have c : Receipt [x₂] [x₃] t₂ := atom _ _ _ (by decide) (by decide)
  have mixed := receipt_join(receipt_join(c,a),b)
  change Receipt [x₂,x₀,x₁] [x₃,x₁,x₂] (plus (plus t₂ t₀) t₁) at mixed
  have t := receipt_cut(x₂,[],[x₀,x₁],[x₃,x₁],[],mixed)
  exact receipt_cut(x₁,[x₀],[],[x₃],[],t)


theorem equal_label_not_equal_sample : x₁.label=x₂.label ∧ x₁≠x₂ := by
  constructor
  · rfl
  · intro bad
    have v := congrArg Sample.value bad
    change (3:Int)=7 at v
    omega

#print axioms equal_label_not_equal_sample
#print axioms cutTape
#print axioms atom
#print axioms join
#print axioms cut
#print axioms infer_chain
#print axioms explicit_scrambled_replay
end NamedCut
