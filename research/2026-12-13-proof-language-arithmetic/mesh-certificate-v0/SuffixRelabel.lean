import SharpCompiler
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
/- Canonical transport between all ready depths. The implementation
   decodes a single residue and reclassifies it. No list of states,
   no search over offsets, no equality of the numeric labels assumed. -/
namespace FreeProofAction.SuffixRelabel
open ActionPrimes VisibleSuffix SuffixLayer SuffixCount SuffixSharp
open SuffixDecode (edge decode)
open SuffixCache (classify)
open RadixPhase (Letter Lead digit value run)
variable {r d x y : Body} {j k m : Nat}

abbrev Label (r d : Body) (k : Nat) := Fin (count r d 0 k)

def send (r d : Body) (j k : Nat) (i : Label r d j) : Label r d k :=
  classify r d 0 k (decode r d j i)

theorem natural (s : Ready r d j) (t : Ready r d k) (x : Body) :
    send r d j k (classify r d 0 j x) = classify r d 0 k x :=
  (complete t _ _).mp ((complete s _ _).mpr (decode_ok s _).2)

theorem identity (s : Ready r d j) (i : Label r d j) : send r d j j i=i :=
  (decode_ok s i).2

theorem compose (t : Ready r d k) (u : Ready r d m) (i : Label r d j) :
    send r d k m (send r d j k i)=send r d j m i :=
  natural t u (decode r d j i)

theorem back (s : Ready r d j) (t : Ready r d k) (i : Label r d j) :
    send r d k j (send r d j k i)=i := (compose t s i).trans (identity s i)

theorem bijective (s : Ready r d j) (t : Ready r d k) :
    (∀ i l, send r d j k i = send r d j k l → i=l) ∧
    (∀ a, ∃ i, send r d j k i=a) := by
  exact ⟨fun i l h=>(back s t i).symm.trans ((congrArg (send r d k j) h).trans (back s t l)),
    fun a=>⟨send r d k j a,back t s a⟩⟩

theorem step (s : Ready r d j) (t : Ready r d k) (c : Letter r) (i : Label r d j) :
    send r d j k (edge r d j c i)=edge r d k c (send r d j k i) :=
  (natural s t _).trans (move t c (decode r d j i)).symm

theorem chain (s : Ready r d j) (t : Ready r d k) (i : Label r d j) (w : List (Letter r)) :
    send r d j k (run (edge r d j) i w)=run (edge r d k) (send r d j k i) w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [run,step s t,ih];rfl

theorem initial (s : Ready r d j) (t : Ready r d k) :
    send r d j k (machine s).accept=(machine t).accept := natural s t .x

theorem mark (s : Ready r d j) (t : Ready r d k) (i : Label r d j) :
    send r d j k i=(machine t).accept ↔ i=(machine s).accept :=
  ⟨fun h=>(bijective s t).1 _ _ (h.trans (initial s t).symm),
   fun h=>(congrArg (send r d j k) h).trans (initial s t)⟩

-- Comparing all suffix tests *determines* the change of labels.
def SameTests (s : Ready r d j) (t : Ready r d k) (i : Label r d j) (a : Label r d k) :=
  ∀ w, run (machine s).edge i w = (machine s).accept ↔
       run (machine t).edge a w = (machine t).accept

theorem reads (s : Ready r d j) (i : Label r d j) (w : List (Letter r)) :
    run (machine s).edge i w = (machine s).accept ↔
      FactorsInto (.app d) (run digit (decode r d j i) w) := by
  have e := walk s (decode r d j i) w
  rw [(decode_ok s i).2] at e
  change run (edge r d j) i w = classify r d 0 j .x ↔ _
  rw [e]
  exact accepts s _

theorem unique (s : Ready r d j) (t : Ready r d k) (i : Label r d j) (a : Label r d k) :
    SameTests s t i a ↔ send r d j k i = a := by
  constructor
  · intro h
    have g : Future r d 0 (decode r d j i) (decode r d k a) :=
      fun w _=> (reads s i w).symm.trans ((h w).trans (reads t a w))
    exact ((complete t _ _).mp g).trans (decode_ok t a).2
  intro e w
  change run (edge r d j) i w = _ ↔ run (edge r d k) a w = _
  rw [←e,←chain s t]
  exact (mark s t _).symm

#print axioms send
#print axioms natural
#print axioms identity
#print axioms compose
#print axioms back
#print axioms bijective
#print axioms step
#print axioms chain
#print axioms initial
#print axioms mark
#print axioms reads
#print axioms unique

-- A finite condition for the unique label transfer. Every test up
-- to any width covering D suffices; neither depth is itself required
-- to meet that wider bound. The implementation does not enumerate them.
def UpTo (s : Ready r d j) (t : Ready r d k) (i : Label r d j) (a : Label r d k) (n : Nat) :=
  ∀ w, w.length ≤ n → (run (machine s).edge i w = (machine s).accept ↔
       run (machine t).edge a w = (machine t).accept)

theorem enough (h : SuffixMachine.Valid r d m) (x y : Body)
    (tests : ∀ w : List (Letter r), w.length ≤ m →
      (FactorsInto (.app d) (run digit x w) ↔ FactorsInto (.app d) (run digit y w))) :
    Future r d 0 x y := by
  have p := computed r d m
  have l := end_layer p h
  obtain ⟨s,g⟩ := slot (core r d m) (substituteArrow (span r d m) x)
  obtain ⟨b,f⟩ := s.property
  have vis := (interval_test p s g).mpr (prefix_trans_body ⟨b,congrArg Body.app f⟩ l)
  obtain ⟨w,e,u⟩ := vis
  have matchX := reflect_hit p w e u ((tests _ (Nat.le_of_eq e)).mp u)
  intro v _
  rcases Nat.le_total v.length m with k|k
  · exact tests v k
  exact forward p matchX v k

theorem bounded (s : Ready r d j) (t : Ready r d k) (i : Label r d j) (a : Label r d k)
    (h : SuffixMachine.Valid r d m) :
    UpTo s t i a m ↔ send r d j k i = a := by
  constructor
  · intro l
    have g := enough h (decode r d j i) (decode r d k a)
      (fun w p=> (reads s i w).symm.trans ((l w p).trans (reads t a w)))
    exact ((complete t _ _).mp g).trans (decode_ok t a).2
  exact fun e w _=> (unique s t i a).mpr e w

-- Canonical even if a proposed change of labels agrees only on
-- completions of one fixed positive prefix beyond an arbitrary cutoff.
theorem forced (s : Ready r d j) (t : Ready r d k) (a : Lead r) (p : List (Letter r))
    (b : Body) (f : Label r d j → Label r d k)
    (h : ∀ w, PrefixLE b (value a (w ++ p)) →
      f (classify r d 0 j (value a (w ++ p)))=classify r d 0 k (value a (w ++ p)))
    (i : Label r d j) : f i=send r d j k i := by
  obtain ⟨w,g,e⟩ := SuffixMachine.reach a p b d (decode r d j i)
  have z := (complete s _ _).mp e
  rw [(decode_ok s i).2] at z
  exact (congrArg f z).trans ((h w g).trans ((complete t _ _).mp e).symm)

theorem least_ready (r d : Body) : Ready r d (depth r d) :=
  necessary ((least ..).mp (Nat.le_refl _))

theorem old_ready (r d : Body) : Ready r d (SuffixStop.depth r d).val :=
  (least ..).mp (earlier r d) |> necessary

theorem wide_ready (r d : Body) : Ready r d (SuffixMachine.depth r d).val :=
  necessary (full_width (SuffixMachine.depth r d).property)

def toOld (r d : Body) := send r d (depth r d) (SuffixStop.depth r d).val
def fromOld (r d : Body) := send r d (SuffixStop.depth r d).val (depth r d)

theorem old_codec (r d : Body) :
    (∀ i, fromOld r d (toOld r d i)=i) ∧
    (∀ a, toOld r d (fromOld r d a)=a) ∧
    (∀ c i, toOld r d ((compile r d).edge c i)=(SuffixStop.compile r d).edge c (toOld r d i)) ∧
    (∀ i, toOld r d i = (SuffixStop.compile r d).accept ↔ i=(compile r d).accept) :=
  let s := least_ready r d
  let t := old_ready r d
  ⟨back s t,back t s,step s t,mark s t⟩

theorem wide_codec (r d : Body) :
    let j := depth r d
    let k := (SuffixMachine.depth r d).val
    (∀ i, send r d k j (send r d j k i)=i) ∧
    (∀ a, send r d j k (send r d k j a)=a) ∧
    (∀ c i, send r d j k ((compile r d).edge c i)=(SuffixDecode.compile r d).edge c (send r d j k i)) ∧
    (∀ i, send r d j k i = (SuffixDecode.compile r d).accept ↔ i=(compile r d).accept) :=
  let s := least_ready r d
  let t := wide_ready r d
  ⟨back s t,back t s,step s t,mark s t⟩

-- Also intertwine the first implementation, which scanned for
-- representatives and used the slower classifier.
theorem original (r d : Body) :
    let j := depth r d
    let k := (SuffixMachine.depth r d).val
    (∀ c i, send r d j k ((compile r d).edge c i)=(SuffixMachine.compile r d).edge c (send r d j k i)) ∧
    (∀ i, send r d j k i = (SuffixMachine.compile r d).accept ↔ i=(compile r d).accept) := by
  have w := wide_codec r d
  constructor
  · exact fun c i => (w.2.2.1 c i).trans (SuffixDecode.equal_edge (SuffixMachine.depth r d).property _ _)
  intro i
  have a : (SuffixDecode.compile r d).accept=(SuffixMachine.compile r d).accept := SuffixCache.fast ..
  exact ⟨fun h=>(w.2.2.2 i).mp (h.trans a.symm),fun h=>((w.2.2.2 i).mpr h).trans a⟩

#print axioms original
#print axioms enough
#print axioms bounded
#print axioms forced
#print axioms least_ready
#print axioms old_ready
#print axioms wide_ready
#print axioms old_codec
#print axioms wide_codec

-- Decimal 16 has a nonidentity involution. Base 14, divisor 20 has
-- a non-self-inverse permutation, so direction matters.
#eval let r := PrimeOrbit.body 8
      let d := PrimeOrbit.body 15
      let j := depth r d
      let k := (SuffixStop.depth r d).val
      (j,k,(List.finRange (count r d 0 j)).map (fun i=>(toOld r d i).val),
           (List.finRange (count r d 0 k)).map (fun i=>(fromOld r d i).val))
#eval let r := PrimeOrbit.body 12
      let d := PrimeOrbit.body 19
      let j := depth r d
      let k := (SuffixStop.depth r d).val
      (j,k,(List.finRange (count r d 0 j)).map (fun i=>(toOld r d i).val),
           (List.finRange (count r d 0 k)).map (fun i=>(fromOld r d i).val))
end FreeProofAction.SuffixRelabel

