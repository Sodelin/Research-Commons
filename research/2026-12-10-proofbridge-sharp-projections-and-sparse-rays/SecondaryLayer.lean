import Std
namespace SecondaryLayer

abbrev E := Nat × Nat × Int
def ht (heights : List (Nat × Int)) (u : Nat) : Int :=
  ((heights.find? (fun p => p.1==u)).map Prod.snd).getD 0

inductive Walk (edge : List E) (start : Nat) : Nat → Int → Prop where
  | nil : Walk edge start start 0
  | snoc {u v : Nat} {w k : Int} : Walk edge start u w → (u,v,k) ∈ edge →
      Walk edge start v (w+k)

theorem upper (es : List E) (H : List (Nat × Int)) (s t : Nat) (w : Int)
    (h : ∀ e ∈ es, e.2.2 + ht H e.1 ≤ ht H e.2.1)
    (hw : Walk es s t w) : w + ht H s ≤ ht H t := by
  induction hw with
  | nil => simp
  | @snoc u v w k _ edge ih =>
    have he := h (u,v,k) edge
    change k + ht H u ≤ ht H v at he
    omega

def edges0 : List E := [(0,0,0),(0,8,2),(2,13,0),(8,36,-1),(13,69,0),(36,136,-1),(69,8,3),(136,429,-1),(136,274,2),(274,36,-1),(429,2,0),(136,1033,-1)]
def heights0 : List (Nat × Int) := [(0,0),(2,-1),(8,2),(13,-1),(36,1),(69,-1),(136,0),(274,2),(429,-1),(1033,-1)]
def edges1 : List E := [(0,0,0),(0,16,2),(4,26,0),(5,27,0),(16,72,-1),(17,73,-1),(26,138,0),(27,139,0),(26,142,3),(52,27,0),(72,272,-1),(73,273,-1),(138,16,3),(139,17,3),(142,540,2),(272,858,-1),(273,859,-1),(272,548,2),(273,549,2),(540,598,-1),(548,72,-1),(549,73,-1),(598,1024,-1),(650,1204,-1),(858,4,0),(859,5,0),(908,650,3),(1024,908,2),(1204,1496,-1),(1496,52,0),(273,2067,-1)]
def heights1 : List (Nat × Int) := [(0,0),(4,-1),(5,5),(16,2),(17,8),(26,-1),(27,5),(52,5),(72,1),(73,7),(138,-1),(139,5),(142,2),(272,0),(273,6),(540,4),(548,2),(549,8),(598,3),(650,7),(858,-1),(859,5),(908,4),(1024,2),(1204,6),(1496,5),(2067,5)]


theorem finite_checks :
    edges0.length=12 ∧ edges1.length=31 ∧
    edges0.all (fun (u,v,w) => decide (w+ht heights0 u≤ht heights0 v)) = true ∧
    edges1.all (fun (u,v,w) => decide (w+ht heights1 u≤ht heights1 v)) = true ∧
    ht heights0 0 = 0 ∧ ht heights0 1033 = -1 ∧
    ht heights1 0 = 0 ∧ ht heights1 2067 = 5 := by decide

theorem zero_layer_upper (w : Int) (h : Walk edges0 0 1033 w) : w ≤ -1 := by
  have he : ∀ e ∈ edges0, e.2.2+ht heights0 e.1≤ht heights0 e.2.1 := by
    intro e he
    have hb := List.all_eq_true.mp finite_checks.2.2.1 e he
    exact of_decide_eq_true hb
  have h' := upper edges0 heights0 0 1033 w he h
  simpa [ht,heights0] using h'

theorem one_layer_upper (w : Int) (h : Walk edges1 0 2067 w) : w ≤ 5 := by
  have he : ∀ e ∈ edges1, e.2.2+ht heights1 e.1≤ht heights1 e.2.1 := by
    intro e he
    have hb := List.all_eq_true.mp finite_checks.2.2.2.1 e he
    exact of_decide_eq_true hb
  have h' := upper edges1 heights1 0 2067 w he h
  simpa [ht,heights1] using h'

#print axioms finite_checks
#print axioms zero_layer_upper
#print axioms one_layer_upper
end SecondaryLayer
