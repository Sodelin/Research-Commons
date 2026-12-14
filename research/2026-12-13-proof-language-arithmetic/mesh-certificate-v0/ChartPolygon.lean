import ChartMeasure
import CleanCut
set_option autoImplicit false
namespace ChartChord
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Family Supply Below Cauchy Lower Upper lower_cutoff)
open CircleChart (Vertex)
open CircleSigned (Snap)
open EndpointMotion (add)
open MixedMesh (stage)

structure Address where
  site : Site
  code : Code site

inductive Path : Address → Address → Type where
  | edge (A B : Address) : Path A B
  | join {A B C : Address} : Path A B → Path B C → Path A C

-- Every adjacent pair uses literally the same rational vertex at its seam.
def Run (k : Int) : {A B : Address} → Path A B → Vertex → Vertex → Value → Prop
  | _,_,.edge A B,U,V,x =>
    Shot (effort k) A.code U ∧ Shot (effort k) B.code V ∧ Receipt (2*k) U V x
  | _,_,.join f g,U,V,x =>
    ∃ W y z, Run k f U W y ∧ Run k g W V z ∧ x = add y z

inductive Recode : {A B C D : Address} → Path A B → Path C D → Prop where
  | edge {A B C D : Address} : SameSite A.site C.site → SameSite B.site D.site →
      Recode (.edge A B) (.edge C D)
  | join {A B C D E F : Address} {f : Path A B} {g : Path B C} {f' : Path D E} {g' : Path E F} :
      Recode f f' → Recode g g' → Recode (f.join g) (f'.join g')

variable {A B C D : Address} {f : Path A B} {g : Path C D}
variable {U V U' V' : Vertex} {x y : Value} {k n m : Int}

theorem every (f : Path A B) (hk : 0<k)
    (e : Shot (effort k) A.code U) (h : Shot (effort k) B.code V) :
    ∃ x, Run k f U V x := by
  induction f generalizing U V with
  | edge A B =>
    obtain ⟨x,t⟩ := measure U V (mulPos (positive 1) hk)
    exact ⟨x,e,h,t⟩
  | @join A B C f g ih jh =>
    obtain ⟨W,s⟩ := supply B.code (effort_pos hk)
    obtain ⟨y,p⟩ := ih e s
    obtain ⟨z,q⟩ := jh s h
    exact ⟨_,W,y,z,p,q,rfl⟩

theorem refl_site (P : Site) : SameSite P P :=
  ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

theorem flip_site {P Q : Site} (h : SameSite P Q) : SameSite Q P :=
  ⟨fun _ => ⟨(h.1 _).1.symm,(h.1 _).2.symm⟩,fun _ => ⟨(h.2 _).1.symm,(h.2 _).2.symm⟩⟩

theorem identity (f : Path A B) : Recode f f := by
  induction f with
  | edge A B => exact .edge (refl_site _) (refl_site _)
  | join _ _ ih jh => exact .join ih jh

theorem reverse (t : Recode f g) : Recode g f := by
  induction t with
  | edge e h => exact .edge (flip_site e) (flip_site h)
  | join _ _ ih jh => exact .join ih jh

private theorem reduce (hk : 0<k) (h : k≤n) (s : Shot (effort n) A.code U) :
    Seen (effort k) A.site U := by
  obtain ⟨a,b⟩ := world (effort_pos (tri hk h)) s
  have t : effort k ≤ effort n := scale (positive 1) (scale (positive 7) (scale (positive 7) h))
  exact ⟨CircleSigned.trim (effort_pos hk) t a,CircleSigned.trim (effort_pos hk) t b⟩

theorem stable (t : Recode f g) (hk : 0<k) :
    ∃ r : Int, 0<r ∧ ∀ {n m : Int} {U V U' V' : Vertex} {x y : Value},
      r≤n → r≤m → Run n f U V x → Run m g U' V' y → ¬Sep k y x := by
  induction t generalizing k with
  | edge a b =>
    refine ⟨k,hk,?_⟩
    intro n m U V U' V' x y hn hm e h
    obtain ⟨u,v,w⟩ := e
    obtain ⟨p,q,l,z,j,r⟩ := h
    exact compare hk a (flip_site b) (reduce hk hn u) (reduce hk hn v)
      (reduce hk hm p) (reduce hk hm q) w.1
      ⟨l,z,j,mt (weaken (mulPos (positive 1) hk) (scale (positive 1) hm)) r⟩
  | join _ _ ih jh =>
    have hk' := mulPos (positive 1) hk
    obtain ⟨r,h,l⟩ := ih hk'
    obtain ⟨s,j,q⟩ := jh hk'
    have d : ∃ t : Int, 0<t ∧ r≤t ∧ s≤t := by
      by_cases p : r<s
      · exact ⟨s,j,weak p,refl _⟩
      exact ⟨r,h,refl _,order p⟩
    obtain ⟨t,a,b,c⟩ := d
    refine ⟨t,a,?_⟩
    intro n m U V U' V' x y hn hm e h
    obtain ⟨W,x₁,x₂,u,v,rfl⟩ := e
    obtain ⟨Z,y₁,y₂,p,o,rfl⟩ := h
    exact CircleCompletion.joinNear (l (tri b hn) (tri b hm) u p) (q (tri c hn) (tri c hm) v o)

#print axioms every
#print axioms identity
#print axioms reverse
#print axioms stable

-- All sums, or only literal closed realizations, or any supplied subfamily.
def sums (f : Path A B) : Family := fun n x => ∃ U V, Run (stage n) f U V x
def circuit (f : Path A A) : Family := fun n x => ∃ U, Run (stage n) f U U x
def Tracks (f : Path A B) (F : Family) :=
  Supply F ∧ ∀ n x, F n x → sums f n x

theorem all (f : Path A B) : Tracks f (sums f) := by
  refine ⟨?_,fun _ _ h => h⟩
  intro n
  obtain ⟨U,u⟩ := supply A.code (effort_pos (positive n))
  obtain ⟨V,v⟩ := supply B.code (effort_pos (positive n))
  obtain ⟨x,h⟩ := every f (positive n) u v
  exact ⟨x,n,Nat.le_refl _,U,V,h⟩

theorem closed (f : Path A A) : Tracks f (circuit f) := by
  constructor
  · intro n
    obtain ⟨U,u⟩ := supply A.code (effort_pos (positive n))
    obtain ⟨x,h⟩ := every f (positive n) u u
    exact ⟨x,n,Nat.le_refl _,U,h⟩
  rintro n x ⟨U,h⟩
  exact ⟨U,U,h⟩

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

variable {F G : Family}

theorem below (t : Recode f g) (e : Tracks f F) (h : Tracks g G) : Below F G := by
  intro k hk
  obtain ⟨r,p,q⟩ := stable t hk
  obtain ⟨i,rfl⟩ := oneRep p
  refine ⟨i,?_⟩
  rintro x y ⟨n,hn,a⟩ ⟨m,hm,b⟩
  obtain ⟨_,_,u⟩ := e.2 _ _ a
  obtain ⟨_,_,v⟩ := h.2 _ _ b
  exact q (stageLe hn) (stageLe hm) u v

theorem isCut (s : Tracks f F) : CutShape.IsCut F :=
  CleanCut.cut s.1 (below (identity f) s s)

private theorem upper_move {p : Value} (s : Supply F) (h : Below G F) (a : Upper F p) :
    Upper G p := by
  obtain ⟨k,t,n,l⟩ := a
  obtain ⟨m,g⟩ := h (2*k) (mulPos (positive 1) t)
  obtain ⟨x,w⟩ := s (n+m)
  exact ⟨2*k,mulPos (positive 1) t,m,fun y z =>
    (RelationalTail.split (l x (lower_cutoff (Nat.le_add_right _ _) w)) y).resolve_left
      (g y x z (lower_cutoff (Nat.le_add_left _ _) w))⟩

theorem tests (t : Recode f g) (e : Tracks f F) (h : Tracks g G) (p : Value) :
    (Lower F p ↔ Lower G p) ∧ (Upper F p ↔ Upper G p) := by
  have a := below t e h
  have b := below (reverse t) h e
  exact ⟨⟨RelationalTail.lower_transfer e.1 a,RelationalTail.lower_transfer h.1 b⟩,
    ⟨upper_move e.1 b,upper_move h.1 a⟩⟩

theorem polygon {f : Path A A} {g : Path B B} (t : Recode f g) :
    CutShape.IsCut (circuit f) ∧ CutShape.IsCut (circuit g) ∧
    ∀ p, (Lower (circuit f) p ↔ Lower (circuit g) p) ∧
      (Upper (circuit f) p ↔ Upper (circuit g) p) :=
  ⟨isCut (closed f),isCut (closed g),tests t (closed f) (closed g)⟩

theorem chord (a : SameSite A.site C.site) (b : SameSite B.site D.site) :
    CutShape.IsCut (sums (.edge A B)) ∧ CutShape.IsCut (sums (.edge C D)) ∧
    ∀ p, (Lower (sums (.edge A B)) p ↔ Lower (sums (.edge C D)) p) ∧
      (Upper (sums (.edge A B)) p ↔ Upper (sums (.edge C D)) p) :=
  ⟨isCut (all _),isCut (all _),tests (.edge a b) (all _) (all _)⟩

#print axioms all
#print axioms closed
#print axioms below
#print axioms isCut
#print axioms tests
#print axioms polygon
#print axioms chord
end ChartChord
