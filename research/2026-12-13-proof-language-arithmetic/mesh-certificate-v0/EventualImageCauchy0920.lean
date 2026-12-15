import CompletedLocalGauge
set_option autoImplicit false
namespace EventualImageCauchy0920
open ModulusZone (Value)
open RelationalTail (Family Cauchy Late lower_cutoff)
open ArbitraryTag (Lip)
open NamedGraph (image)
open CutHost (Point)

variable {F : Family} {G : Value → Value → Prop} {S : Value → Prop}

theorem eventual {L : Int} (h : Cauchy F) (lip : Lip (fun x y=> S x ∧ G x y) L)
    (located : ∃ n, ∀ x, Late F n x → S x) : Cauchy (image G F) := by
  obtain ⟨n,s⟩ := located
  intro k hk
  obtain ⟨m,t⟩ := h _ (NamedGraph.request_pos k L)
  refine ⟨n+m,?_⟩
  rintro u v ⟨i,hi,x,fx,gx⟩ ⟨j,hj,y,fy,gy⟩ bad
  have x0 := show Late F (n+m) x from ⟨i,hi,fx⟩
  have y0 := show Late F (n+m) y from ⟨j,hj,fy⟩
  have sx := s x (lower_cutoff (Nat.le_add_right n m) x0)
  have sy := s y (lower_cutoff (Nat.le_add_right n m) y0)
  have xm := lower_cutoff (Nat.le_add_left m n) x0
  have ym := lower_cutoff (Nat.le_add_left m n) y0
  exact (NamedGraph.reflect lip hk ⟨sx,gx⟩ ⟨sy,gy⟩ bad).elim (t _ _ xm ym) (t _ _ ym xm)

#print axioms eventual
end EventualImageCauchy0920
