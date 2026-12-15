import MasonExpressionSubstitution1745
set_option autoImplicit false
namespace CoefficientPole.MasonExpressionRewire
open MasonFiniteLattice (Row EqCoeff)
open MasonExpressionNF (Expr Clauses merge dnf cnf eval)
open MasonClauseAssociateSupport (RowClass RowCover ClauseCover)
open MasonClauseClasses (DMatch CMatch)
open MasonExpressionSubstitution
open MasonFiniteDistributivity (gcd_recode)

theorem row_trans {A B C : List Row} (P : RowCover A B) (Q : RowCover B C) : RowCover A C := by
  intro a H
  obtain ⟨b,J,E⟩ := P a H
  obtain ⟨c,K,F⟩ := Q b J
  exact ⟨c,K,fun k=>(E k).trans (F k)⟩

theorem clause_trans {A B C : Clauses} (P : ClauseCover A B) (Q : ClauseCover B C) :
    ClauseCover A C := by
  intro a H
  obtain ⟨b,J,E,F⟩ := P a H
  obtain ⟨c,K,G,I⟩ := Q b J
  exact ⟨c,K,row_trans E G,row_trans I F⟩

theorem row_swap (A B : List Row) : RowCover (A++B) (B++A) := by
  intro p H
  cases List.mem_append.mp H with
  | inl L => exact ⟨p,List.mem_append.mpr (.inr L),fun _=>rfl⟩
  | inr R => exact ⟨p,List.mem_append.mpr (.inl R),fun _=>rfl⟩

theorem append_swap (A B : Clauses) : ClauseCover (A++B) (B++A) := by
  intro p H
  cases List.mem_append.mp H with
  | inl L => exact ⟨p,List.mem_append.mpr (.inr L),row_refl p,row_refl p⟩
  | inr R => exact ⟨p,List.mem_append.mpr (.inl R),row_refl p,row_refl p⟩

theorem merge_swap (A B : Clauses) : ClauseCover (merge A B) (merge B A) := by
  intro p H
  obtain ⟨a,I,b,J,E⟩ := (merge_mem A B p).mp H
  exact ⟨b++a,(merge_mem B A _).mpr ⟨b,J,a,I,rfl⟩,
    E.symm ▸ row_swap a b,E.symm ▸ row_swap b a⟩

/-- Swap any subset of binary children while independently replacing any
    atom by its equal positive associate. No common clause order or tree
    path matching is required once a node is swapped. -/
inductive Rewire : Expr→Expr→Prop where
  | subst {A B} : Subst A B → Rewire A B
  | meet {A B C D} : Rewire A C → Rewire B D → Rewire (.meet A B) (.meet C D)
  | join {A B C D} : Rewire A C → Rewire B D → Rewire (.join A B) (.join C D)
  | swapMeet {A B C D} : Rewire A C → Rewire B D → Rewire (.meet A B) (.meet D C)
  | swapJoin {A B C D} : Rewire A C → Rewire B D → Rewire (.join A B) (.join D C)

theorem flipRewire {A B : Expr} (H : Rewire A B) : Rewire B A := by
  induction H with
  | subst H => exact .subst (flip H)
  | meet _ _ i j => exact .meet i j
  | join _ _ i j => exact .join i j
  | swapMeet _ _ i j => exact .swapMeet j i
  | swapJoin _ _ i j => exact .swapJoin j i

theorem dRewire {A B : Expr} (H : Rewire A B) : ClauseCover (dnf A) (dnf B) := by
  induction H with
  | subst H => exact dCover H
  | meet _ _ i j => exact clause_merge i j
  | join _ _ i j => exact clause_append i j
  | swapMeet _ _ i j => exact clause_trans (clause_merge i j) (merge_swap _ _)
  | swapJoin _ _ i j => exact clause_trans (clause_append i j) (append_swap _ _)

theorem cRewire {A B : Expr} (H : Rewire A B) : ClauseCover (cnf A) (cnf B) := by
  induction H with
  | subst H => exact cCover H
  | meet _ _ i j => exact clause_append i j
  | join _ _ i j => exact clause_merge i j
  | swapMeet _ _ i j => exact clause_trans (clause_append i j) (append_swap _ _)
  | swapJoin _ _ i j => exact clause_trans (clause_merge i j) (merge_swap _ _)

theorem dMatchUnique {A B : Expr} (H : Rewire A B) (a : List Row) (P : a∈MasonClauseAntichain.pruneD (dnf A)) :
    ∃ b,b∈MasonClauseAntichain.pruneD (dnf B) ∧ DMatch a b ∧
      ∀ c,c∈MasonClauseAntichain.pruneD (dnf B) → DMatch a c → b=c :=
  MasonClauseAssociateSupport.dUnique (dRewire H) (dRewire (flipRewire H)) a P

theorem cMatchUnique {A B : Expr} (H : Rewire A B) (a : List Row) (P : a∈MasonClauseAntichain.pruneC (cnf A)) :
    ∃ b,b∈MasonClauseAntichain.pruneC (cnf B) ∧ CMatch a b ∧
      ∀ c,c∈MasonClauseAntichain.pruneC (cnf B) → CMatch a c → b=c :=
  MasonClauseAssociateSupport.cUnique (cRewire H) (cRewire (flipRewire H)) a P

#print axioms merge_swap
#print axioms flipRewire
#print axioms dRewire
#print axioms cRewire
#print axioms dMatchUnique
#print axioms cMatchUnique
end CoefficientPole.MasonExpressionRewire
