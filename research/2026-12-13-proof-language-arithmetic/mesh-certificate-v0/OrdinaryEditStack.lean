import OrdinaryNeutralLift
set_option autoImplicit false
namespace OrdinaryEditStack
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (Sum ordinary)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open MovingWindow (atom)
open ConservativeTags (translate)
open Spike.Stack (assoc symV ze)

def EqGraph (G H : Graph) := ∀ t v,G t v ↔ H t v

private theorem reflG (G : Graph) : EqGraph G G := fun _ _=>Iff.rfl
private theorem symG {G H : Graph} (e : EqGraph G H) : EqGraph H G := fun t v => (e t v).symm
private theorem transG {G H J : Graph} (e : EqGraph G H) (f : EqGraph H J) : EqGraph G J :=
  fun t v=>(e t v).trans (f t v)

theorem translate_congr {G H D E : Graph} (e : EqGraph G H) (f : EqGraph D E) :
    EqGraph (translate G D) (translate H E) := by
  intro t v
  constructor
  · rintro ⟨g,d,u,w,q⟩
    exact ⟨g,d,(e _ _).mp u,(f _ _).mp w,q⟩
  rintro ⟨g,d,u,w,q⟩
  exact ⟨g,d,(e _ _).mpr u,(f _ _).mpr w,q⟩

theorem regroup (G D E : Graph) : EqGraph (translate (translate G D) E) (translate G (translate D E)) := by
  intro t v
  constructor
  · rintro ⟨u,e,⟨g,d,g0,d0,p⟩,e0,q⟩
    refine ⟨g,add d e,g0,⟨d,e,d0,e0,rfl⟩,?_⟩
    rw [←assoc]
    exact same_trans q (GaugeReplay.carryAdd p rfl)
  rintro ⟨g,u,g0,⟨d,e,d0,e0,p⟩,q⟩
  refine ⟨add g d,e,⟨g,d,g0,d0,rfl⟩,e0,?_⟩
  rw [assoc]
  exact same_trans q (GaugeReplay.carryAdd rfl p)

theorem commute (G D E : Graph) : EqGraph (translate (translate G D) E) (translate (translate G E) D) := by
  apply transG (regroup G D E)
  apply transG _ (symG (regroup G E D))
  apply translate_congr (reflG G)
  intro t v
  constructor
  · rintro ⟨d,e,u,s,q⟩
    exact ⟨e,d,s,u,symV d e ▸ q⟩
  rintro ⟨d,e,u,s,q⟩
  exact ⟨e,d,s,u,symV d e ▸ q⟩

def applyStack : Graph → List Graph → Graph
  | G,[] => G
  | G,D::ds => applyStack (translate G D) ds

theorem stack_congr {G H : Graph} (e : EqGraph G H) (ds : List Graph) :
    EqGraph (applyStack G ds) (applyStack H ds) := by
  induction ds generalizing G H with
  | nil => exact e
  | cons x xs ih => exact ih (translate_congr e (reflG x))

theorem permutes {ds es : List Graph} (p : ds.Perm es) (G : Graph) :
    EqGraph (applyStack G ds) (applyStack G es) := by
  induction p generalizing G with
  | nil => exact reflG G
  | cons x _ h => exact h (translate G x)
  | swap x y xs => exact stack_congr (commute G y x) xs
  | trans _ _ h j => exact transG (h G) (j G)

def combined : List Graph → Graph
  | [] => fun _ v=>Same v (atom 0)
  | D::ds => translate D (combined ds)

private theorem stack_normal (G : Graph) (respect : ∀ t v u,Same v u → G t v → G t u)
    (ds : List Graph) : EqGraph (applyStack G ds) (translate G (combined ds)) := by
  induction ds generalizing G with
  | nil =>
    intro t v
    constructor
    · intro h
      exact ⟨v,atom 0,h,rfl,by rw [symV,ze];rfl⟩
    rintro ⟨g,w,p,n,q⟩
    have e : Same (add g w) g := by
      have l : Same (add g (atom 0)) g := by rw [symV,ze];rfl
      exact same_trans (GaugeReplay.carryAdd rfl n) l
    exact respect _ _ _ (same_trans q e).symm p
  | cons D ds ih =>
    apply transG (ih (translate G D) _) (regroup G D (combined ds))
    rintro t v u e ⟨g,d,p,q,h⟩
    exact ⟨g,d,p,q,same_trans e.symm h⟩

theorem flatten (G : Graph) (respect : ∀ t v u,Same v u → G t v → G t u)
    (ds : List Graph) : EqGraph (applyStack G ds) (translate G (combined ds)) :=
  stack_normal G respect ds

private theorem meshImp {G H : Graph} (f : ∀ t v,G t v → H t v)
    {k : Int} {x y v : Value} (m : Sum G k x y v) : Sum H k x y v := by
  induction m with
  | leaf a b c d g => exact .leaf a b c d (f _ _ g)
  | join _ _ a b => exact .join a b

theorem exact_mesh {ds es : List Graph} (p : ds.Perm es) (G : Graph) (a b v : Value) (n : Nat) :
    ordinary (applyStack G ds) a b n v ↔ ordinary (applyStack G es) a b n v := by
  have h := permutes p G
  exact ⟨meshImp (fun t v=>(h t v).mp),meshImp (fun t v=>(h t v).mpr)⟩

theorem support (G : Graph) (ds : List Graph)
    (zero : ∀ D,D∈ds → ∀ t,D t (atom 0)) (t : Value) :
    (∃ v,applyStack G ds t v) ↔ ∃ v,G t v := by
  induction ds generalizing G with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    apply (ih (translate G x) (fun _ m=>zero _ (.tail _ m))).trans
    constructor
    · rintro ⟨v,g,d,h,_,_⟩
      exact ⟨g,h⟩
    rintro ⟨v,h⟩
    exact ⟨add v (atom 0),v,atom 0,h,zero _ (.head _) _,rfl⟩

theorem combined_zero (ds : List Graph) (zero : ∀ D,D∈ds → ∀ t,D t (atom 0)) (t : Value) :
    combined ds t (atom 0) := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    exact ⟨atom 0,atom 0,zero _ (.head _) t,ih (fun _ m=>zero _ (.tail _ m)),rfl⟩

theorem exact_flat_mesh (G : Graph) (respect : ∀ t v u,Same v u → G t v → G t u)
    (ds : List Graph) (a b v : Value) (n : Nat) :
    ordinary (applyStack G ds) a b n v ↔ ordinary (translate G (combined ds)) a b n v := by
  have h := flatten G respect ds
  exact ⟨meshImp (fun t v=>(h t v).mp),meshImp (fun t v=>(h t v).mpr)⟩

#print axioms support
#print axioms combined_zero
#print axioms exact_flat_mesh
#print axioms regroup
#print axioms commute
#print axioms permutes
#print axioms flatten
#print axioms exact_mesh
end OrdinaryEditStack

