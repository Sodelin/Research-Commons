import PowerCorrection
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- A physical suffix panel over any radix and positive divisor.
   Two rows jointly accepting a cheapest shared column agree on every
   column seen by any third row. Discard the row with more hits after
   recording just that pair's distance. Repeated columns are legal. -/
namespace FreeProofAction.SuffixPrune
open PowerPanel (distance diff tally Apart)
open SuffixPanel (seek choose total bits positive skip)
open SuffixSharp (Ready)
open SuffixRelabel (Label)
open RadixPhase (Letter)
variable {n k : Nat} {r d : Body} {j : Nat}

def Pair (p : Fin n → Bool) := ∃ a b, a≠b ∧ p a=true ∧ p b=true

-- Two linear searches per column suffice; never enumerate row pairs.
def two (p : Fin n → Bool) :
    {z : Option (Fin n × Fin n) // match z with
      | none => ¬Pair p
      | some (a,b) => a≠b ∧ p a=true ∧ p b=true} := by
  match seek (fun i=>p i=true) (fun _=>inferInstance) with
  | ⟨none,h⟩ => exact ⟨none,fun e=>e.elim (fun i g=>g.elim (fun _ t=>h i i.isLt t.2.1))⟩
  | ⟨some a,h⟩ =>
    match seek (fun i=>a≠i ∧ p i=true) (fun _=>inferInstance) with
    | ⟨some b,g⟩ => exact ⟨some (a,b),g.1.1,h.1,g.1.2⟩
    | ⟨none,g⟩ =>
      refine ⟨none,?_⟩
      rintro ⟨u,v,l,f,t⟩
      by_cases e : a=u
      · exact g v v.isLt ⟨fun z=>l (e.symm.trans z),t⟩
      exact g u u.isLt ⟨e,f⟩

def hasTwo (p : Fin n → Bool) : Decidable (Pair p) :=
  match two p with
  | ⟨none,h⟩ => .isFalse h
  | ⟨some (a,b),g⟩ => .isTrue ⟨a,b,g⟩

def rows (s : Ready r d j) (p : Fin k → List (Letter r))
    (f : Fin n → Label r d j) (a : Fin n) := bits s p (f a)

variable (s : Ready r d j) (p : Fin k → List (Letter r))
variable (f : Fin n → Label r d j)

def Twin (v : Fin n → Fin k → Bool) (a b : Fin n) :=
  a≠b ∧ ∀ c, c≠a → c≠b → ∀ i, v c i=true → v a i=v b i

theorem twin_swap (v : Fin n → Fin k → Bool) (a b : Fin n)
    (h : Twin v a b) : Twin v b a :=
  ⟨Ne.symm h.1,fun c l t i g=>(h.2 c t l i g).symm⟩

def pivot (f : Fin (n+2) → Label r d j) :
    {z : Fin (n+2) × Fin (n+2) // Twin (rows s p f) z.1 z.2} := by
  let v := rows s p f
  let col (i : Fin k) (a) := v a i
  match choose (fun i=>Pair (col i)) (fun i=>hasTwo (col i))
      (fun i=>(p i).length) k (Nat.le_refl _) with
  | ⟨none,g⟩ =>
    let a : Fin (n+2) := ⟨0,Nat.succ_pos _⟩
    let b : Fin (n+2) := ⟨1,Nat.succ_lt_succ (Nat.succ_pos _)⟩
    refine ⟨(a,b),fun e=>Nat.ne_of_lt Nat.zero_lt_one (congrArg Fin.val e),?_⟩
    intro c ca cb i h
    apply SuffixPanel.sameBool
    exact ⟨fun t=>False.elim (g i i.isLt ⟨c,a,ca,h,t⟩),
      fun t=>False.elim (g i i.isLt ⟨c,b,cb,h,t⟩)⟩
  | ⟨some i,g⟩ =>
    match two (col i) with
    | ⟨none,t⟩ => exact False.elim (t g.1)
    | ⟨some (a,b),t⟩ =>
      refine ⟨(a,b),t.1,?_⟩
      intro c ca cb u h
      apply SuffixPanel.sameBool
      have carry (x y : Fin (n+2)) (cx : c≠x) (l : v x i=true) (m : v y i=true)
          (z : v x u=true) : v y u=true :=
        (positive ..).mpr (SuffixPanel.locked s p (f x) (f y) i u
          ((positive ..).mp l) ((positive ..).mp m)
          (g.2 u u.isLt ⟨c,x,cx,h,z⟩) ((positive ..).mp z))
      exact ⟨carry a b ca t.2.1 t.2.2,carry b a cb t.2.2 t.2.1⟩

theorem balance (a b c : Fin k → Bool) (h : ∀ i, c i=true → a i=b i) :
    distance a c + tally b = distance b c + tally a := by
  have f (m) (l : m≤k) :
      total (diff a c) m l + total b m l = total (diff b c) m l + total a m l := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have e := ih (Nat.le_of_succ_le l)
      rw [total,total,total,total]
      cases t : c ⟨m,l⟩ with
      | false =>
        rw [diff,diff,t]
        have ss {x y z w : Nat} (v : x+y=z+w) : (x+1)+(y+1)=(z+1)+(w+1) := by
          rw [Nat.add_succ,Nat.add_succ,Nat.succ_add,Nat.succ_add,v];rfl
        cases g : a ⟨m,l⟩ <;> cases z : b ⟨m,l⟩ <;>
          first | exact e | exact congrArg Nat.succ e |
            exact (Nat.succ_add _ _).trans (congrArg Nat.succ e) |
            exact (congrArg Nat.succ e).trans (Nat.succ_add _ _).symm |
            exact ss e
      | true =>
        rw [diff,diff,t,h _ t]
        cases z : b ⟨m,l⟩
        · exact (Nat.succ_add _ _).trans ((congrArg Nat.succ e).trans (Nat.succ_add _ _).symm)
        exact congrArg Nat.succ e
  exact f _ _

#print axioms two
#print axioms hasTwo
#print axioms twin_swap
#print axioms pivot
#print axioms balance

theorem reverse (a b : Fin k → Bool) : distance a b=distance b a := by
  apply SuffixPanel.tally_eq _ _ _ _
  intro i _
  apply SuffixPanel.sameBool
  exact (PowerPanel.different ..).trans
    (Iff.trans ⟨Ne.symm,Ne.symm⟩ (PowerPanel.different ..).symm)

def Order (v : Fin n → Fin k → Bool) (a b : Fin n) :=
  Twin v a b ∧ tally (v a)≤tally (v b)

def prune (f : Fin (n+2) → Label r d j) :
    {z : Fin (n+2) × Fin (n+2) // Order (rows s p f) z.1 z.2} := by
  let z := pivot s p f
  let a := z.val.1
  let b := z.val.2
  let v := rows s p f
  if l : tally (v a)≤tally (v b) then exact ⟨(a,b),z.property,l⟩
  else exact ⟨(b,a),twin_swap _ _ _ z.property,Nat.le_of_not_le l⟩

def Gap (v : Fin n → Fin k → Bool) (h : Nat) :=
  ∀ a b, a≠b → h≤distance (v a) (v b)

private theorem cancel {a c : Nat} (b : Nat) (g : a+b≤c+b) : a≤c := by
  induction b with
  | zero => exact g
  | succ b ih => exact ih (Nat.le_of_succ_le_succ g)

theorem reduce (v : Fin (n+2) → Fin k → Bool) (a b : Fin (n+2))
    (l : Order v a b) (h : Nat) :
    Gap v h ↔ h≤distance (v a) (v b) ∧ Gap (fun i=>v (skip b i)) h := by
  constructor
  · intro g
    exact ⟨g a b l.1.1,fun u w e=>g _ _ (fun t=>e (SuffixPanel.inject t))⟩
  rintro ⟨z,g⟩
  have keep (x y : Fin (n+2)) (lx : x≠b) (ly : y≠b) (ne : x≠y) :
      h≤distance (v x) (v y) := by
    obtain ⟨i,t⟩ := SuffixPanel.present b x lx
    obtain ⟨u,e⟩ := SuffixPanel.present b y ly
    have f := g i u (fun r=>ne (t.symm.trans ((congrArg (skip b) r).trans e)))
    dsimp only at f
    rw [t,e] at f
    exact f
  have touch (x : Fin (n+2)) (lx : x≠b) : h≤distance (v b) (v x) := by
    by_cases xa : x=a
    · rw [xa,reverse];exact z
    apply Nat.le_trans (keep a x l.1.1 lx (Ne.symm xa))
    apply cancel (tally (v a))
    have e := balance _ _ _ (l.1.2 x xa lx)
    rw [←e]
    exact Nat.add_le_add (Nat.le_refl _) l.2
  intro x y ne
  by_cases xb : x=b
  · rw [xb]
    exact touch y (fun e=>ne (xb.trans e.symm))
  by_cases yb : y=b
  · rw [yb,reverse]
    exact touch x xb
  exact keep x y xb yb ne

-- k+1 sentinel for an empty or singleton label set. For at least two
-- labels, h≤score holds precisely when every pair is h apart.
def score : (n : Nat) → (Fin n → Label r d j) → Nat
  | 0,_ => k+1
  | 1,_ => k+1
  | n+2,f =>
    let z := (prune s p f).val
    let d := distance (rows s p f z.1) (rows s p f z.2)
    let q := score (n+1) (fun i=>f (skip z.2 i))
    if d≤q then d else q

theorem exact_score (h : Nat) :
    h≤score s p n f ↔ h≤k+1 ∧ Gap (rows s p f) h := by
  induction n with
  | zero => exact ⟨fun h=>⟨h,fun a=>nomatch a⟩,fun h=>h.1⟩
  | succ n ih =>
    cases n with
    | zero =>
      have one (a : Fin 1) : a.val=0 := Nat.le_zero.mp (Nat.le_of_lt_succ a.isLt)
      exact ⟨fun h=>⟨h,fun a b e=>False.elim (e (Fin.ext ((one a).trans (one b).symm)))⟩,
             fun h=>h.1⟩
    | succ n =>
      let z := prune s p f
      let a := z.val.1
      let b := z.val.2
      let u := distance (rows s p f a) (rows s p f b)
      let rest := fun i=>f (skip b i)
      let v := score s p (n+1) rest
      have lower : h≤(if u≤v then u else v) ↔ h≤u ∧ h≤v := by
        split
        · next g => exact ⟨fun t=>⟨t,Nat.le_trans t g⟩,fun t=>t.1⟩
        · next g => exact ⟨fun t=>⟨Nat.le_trans t (Nat.le_of_not_le g),t⟩,fun t=>t.2⟩
      rw [score]
      apply Iff.trans lower
      have r := reduce (rows s p f) a b z.property h
      constructor
      · rintro ⟨l,t⟩
        obtain ⟨q,g⟩ := (ih rest).mp t
        exact ⟨q,r.mpr ⟨l,g⟩⟩
      rintro ⟨q,g⟩
      obtain ⟨l,t⟩ := r.mp g
      exact ⟨l,(ih rest).mpr ⟨q,t⟩⟩

def minimum := score s p (SuffixCount.count r d 0 j) (fun i=>i)

theorem criterion (h : Nat) :
    h≤minimum s p ↔ h≤k+1 ∧ Apart s p h :=
  exact_score s p (fun i=>i) h

#print axioms reverse
#print axioms prune
#print axioms reduce
#print axioms score
#print axioms exact_score
#print axioms criterion

theorem nontrivial (a b : Label r d j) (ne : a≠b) :
    minimum s p≤k := by
  have z := ((criterion s p _).mp (Nat.le_refl _)).2 _ _ ne
  exact Nat.le_trans z (SuffixPanel.tally_le ..)

theorem exact_min (a b : Label r d j) (ne : a≠b) (h : Nat) :
    h≤minimum s p ↔ Apart s p h :=
  ⟨fun g=>((criterion s p _).mp g).2,
   fun g=>(criterion s p _).mpr
    ⟨Nat.le_succ_of_le (Nat.le_trans (g _ _ ne) (SuffixPanel.tally_le ..)),g⟩⟩

theorem correction (a b : Label r d j) (ne : a≠b) (t : Nat) :
    t+t+1≤minimum s p ↔ ∃ decode, PowerPanel.Correct s p t decode := by
  apply (exact_min s p a b ne _).trans
  exact ⟨fun h=>⟨_,PowerPanel.correct s p t h⟩,
    fun h=>h.elim (fun _ g=>PowerPanel.necessary s p t g)⟩

#print axioms nontrivial
#print axioms exact_min
#print axioms correction

-- Binary modulus 3: take the tight panel and repeat the omitted
-- state's singleton suffix twice. Both original edges have distance
-- three, but the pair of leaves is only two apart.
namespace Three
open SuffixPanel (owner panel separates compiled extra)
def ready := compiled .x (PrimeOrbit.body 2)
def root := owner ready (panel ready) (separates ready) rfl none
def left := owner ready (panel ready) (separates ready) rfl (some ⟨0,Nat.zero_lt_succ _⟩)
def right := owner ready (panel ready) (separates ready) rfl (some ⟨1,Nat.lt_succ_self _⟩)
def queries (i : Fin 4) :=
  if h : i.val < 2 then panel ready ⟨i.val,h⟩
  else extra ready (panel ready) (separates ready) rfl
def gap (a b : Label .x (PrimeOrbit.body 2) (SuffixSharp.depth .x (PrimeOrbit.body 2))) :=
  distance (bits ready queries a) (bits ready queries b)

#eval (gap root left,gap root right,gap left right,minimum ready queries)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem obstruction :
    SuffixPanel.parent ready (panel ready) (separates ready) rfl left = root ∧
    SuffixPanel.parent ready (panel ready) (separates ready) rfl right = root ∧
    gap root left=3 ∧ gap root right=3 ∧ gap left right=2 ∧ minimum ready queries=2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms obstruction
end Three
end FreeProofAction.SuffixPrune
