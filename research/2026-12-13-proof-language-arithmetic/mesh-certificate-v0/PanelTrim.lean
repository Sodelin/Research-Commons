import PanelFresh
set_option autoImplicit false
namespace FreeProofAction.PanelDesign
open SuffixPanel (seek allCheck total remove_one erase bits)
open PowerPanel (tally diff different Apart)
variable {n k j : Nat} {r d : Body}
abbrev Mask (k : Nat) := Fin k → Bool
def Included (c q : Mask k) := ∀ i,c i=true → q i=true
def Alike (c q a b : Mask k) := ∀ i,c i≠true → q i=true → a i=b i

theorem bump (q : Mask k) (i : Fin k) (h : q i≠true) :
    ∃ w : Mask k, Included q w ∧ w i=true ∧ tally w=tally q+1 := by
  let w (u) := if u=i then true else q u
  have y : w i=true := if_pos rfl
  refine ⟨w,?_,y,remove_one w q i y ?_ _ _ i.isLt⟩
  · intro u g
    unfold w
    split
    · rfl
    exact g
  intro u
  unfold erase w
  split
  · next e => subst u;cases g : q i with
              | false => rfl
              | true => exact False.elim (h g)
  rfl

theorem once (c : Mask k) (v : Fin n → Mask k) :
    ∃ q, Included c q ∧ tally q≤tally c+(n-1) ∧
      ∀ a b, Alike c q (v a) (v b) → ∀ i,c i≠true → v a i=v b i := by
  induction n with
  | zero => exact ⟨c,fun _ g=>g,Nat.le_refl _,fun a=>nomatch a⟩
  | succ n ih =>
    let last : Fin (n+1) := ⟨n,Nat.lt_succ_self _⟩
    let old (i : Fin n) : Fin (n+1) := ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
    obtain ⟨q,t,l,u⟩ := ih (fun i=>v (old i))
    have lift (w : Mask k) (iw : Included q w) (cost : tally w≤tally c+n)
        (g : ∀ a, Alike c w (v last) (v (old a)) → ∀ i,c i≠true → v last i=v (old a) i) :
        Included c w ∧ tally w≤tally c+((n+1)-1) ∧
        ∀ a b, Alike c w (v a) (v b) → ∀ i,c i≠true → v a i=v b i := by
      refine ⟨fun i e=>iw i (t i e),cost,?_⟩
      have decomp (a : Fin (n+1)) : a=last ∨ ∃ y,a=old y := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a.isLt) with e|e
        · exact .inl (Fin.ext e)
        exact .inr ⟨⟨a.val,e⟩,rfl⟩
      intro a b e i h
      rcases decomp a with rfl'|⟨a,rfl'⟩ <;> rcases decomp b with h'|⟨b,h'⟩ <;>
        rw [rfl',h'] at e ⊢
      · exact g _ e i h
      · exact (g _ (fun i l t=>(e i l t).symm) i h).symm
      exact u _ _ (fun i l t=>e i l (iw i t)) i h
    let bad (a : Fin n) := Alike c q (v last) (v (old a)) ∧
        ∃ i,c i≠true ∧ v last i≠v (old a) i
    have test (a) : Decidable (bad a) := by
      letI : Decidable (Alike c q (v last) (v (old a))) :=
        allCheck _ (fun i=>by infer_instance)
      letI : Decidable (∃ i,c i≠true ∧ v last i≠v (old a) i) :=
        resultTest (finite _ _ (fun _=>by infer_instance))
      unfold bad;infer_instance
    cases seek bad test with
    | mk o h =>
      cases o with
      | none =>
        refine ⟨q,lift q (fun i e=>e) (Nat.le_trans l (Nat.add_le_add_left (Nat.sub_le _ _) _)) ?_⟩
        intro a e i z
        exact Decidable.byContradiction (fun b=>h a a.isLt ⟨e,i,z,b⟩)
      | some a =>
        obtain ⟨e,i,z,ne⟩ := h.1
        obtain ⟨w,b,y,f⟩ := bump q i (fun t=>ne (e i z t))
        refine ⟨w,lift w b ?_ ?_⟩
        · rw [f]
          have p : n-1+1=n := by cases n with
                                 | zero => exact nomatch a
                                 | succ n => rfl
          exact Nat.le_trans (Nat.succ_le_succ l) (Nat.le_of_eq
            ((Nat.add_assoc ..).trans (congrArg (Nat.add (tally c)) p)))
        intro m h
        have t' := u a m (fun j a' k'=>(e j a' k').symm.trans (h j a' (b j k'))) i z
        exact False.elim (ne ((h _ z y).trans t'.symm))

#print axioms bump
#print axioms once

def keep (c q : Mask k) (i : Fin k) := if c i then q i else false
theorem picked (c q : Mask k) (i : Fin k) : keep c q i=true ↔ c i=true ∧ q i=true := by
  unfold keep
  split
  · next e => exact ⟨fun h=>⟨e,h⟩,fun h=>h.2⟩
  · next e => exact ⟨(fun h=>nomatch h),fun h=>False.elim (e h.1)⟩

theorem strict (c q w : Mask k) (g : Included c q) (i : Fin k)
    (hc : c i≠true) (hq : q i=true) (hw : w i=true) :
    tally (keep c w)<tally (keep q w) := by
  have e := remove_one (keep q w) (erase (keep q w) i) i ((picked ..).mpr ⟨hq,hw⟩)
    (fun _=>rfl) k (Nat.le_refl _) i.isLt
  change _ < total (keep q w) k _
  rw [e]
  apply Nat.succ_le_succ
  apply PowerPanel.mono
  intro j f
  obtain ⟨a,b⟩ := (picked ..).mp f
  rw [erase,if_neg (show j≠i from fun t=>hc (t ▸ a))]
  exact (picked ..).mpr ⟨g j a,b⟩

theorem empty (k) : tally (fun _ : Fin k=>false)=0 := by
  have t (m) (l : m≤k) : total (fun _ : Fin k=>false) m l=0 := by
    induction m with
    | zero => rfl
    | succ m ih => exact ih _
  exact t _ _

-- Simultaneous truncation of every pairwise distance, preserving
-- full distances below h. Independent of suffix semantics.
theorem truncate (v : Fin n → Mask k) (h : Nat) :
    ∃ c : Mask k, tally c≤h*(n-1) ∧ ∀ a b,
      h≤tally (keep c (diff (v a) (v b))) ∨
        ∀ i,c i≠true → v a i=v b i := by
  induction h with
  | zero =>
    exact ⟨fun _=>false,by rw [empty]; exact Nat.zero_le _,fun _ _=>.inl (Nat.zero_le _)⟩
  | succ h ih =>
    obtain ⟨c,l,t⟩ := ih
    obtain ⟨q,e,u,w⟩ := once c v
    refine ⟨q,?_,?_⟩
    · rw [Nat.succ_mul]; exact Nat.le_trans u (Nat.add_le_add_right l _)
    intro a b
    letI : Decidable (Alike c q (v a) (v b)) := allCheck _ (fun _=>by infer_instance)
    by_cases m : Alike c q (v a) (v b)
    · exact .inr (fun i j=>w a b m i (fun z=>j (e i z)))
    cases seek (fun i=>c i≠true ∧ q i=true ∧ v a i≠v b i) (fun _=>by infer_instance) with
    | mk o g =>
      cases o with
      | none => exact False.elim (m (fun i j z=>Decidable.byContradiction (fun y=>g i i.isLt ⟨j,z,y⟩)))
      | some i =>
        obtain ⟨j,z,y⟩ := g.1
        rcases t a b with r|r
        · exact .inl (Nat.lt_of_le_of_lt r (strict c q _ e i j z ((different ..).mpr y)))
        exact False.elim (y (r i j))

#print axioms strict
#print axioms truncate

def push (f : Fin n → Fin k) (i : Fin k) (a : Fin (n+1)) : Fin k :=
  if l : a.val<n then f ⟨a.val,l⟩ else i

theorem push_tally (f : Fin n → Fin k) (i : Fin k) (w : Mask k) :
    tally (fun a=>w (push f i a))=if w i then tally (fun a=>w (f a))+1
      else tally (fun a=>w (f a)) := by
  have p (t : Nat) (l : t≤n) (u : t≤n+1) :
      total (fun a=>w (push f i a)) t u=total (fun a=>w (f a)) t l := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [total,total,ih _ _,push,dif_pos (show t<n from l)]
  unfold tally
  rw [total,p _ (Nat.le_refl _),push,dif_neg (Nat.lt_irrefl _)]

theorem compress (c : Mask k) (m) (l : m≤k) :
    ∃ n, n=total c m l ∧ ∃ f : Fin n → Fin k, (∀ i,(f i).val<m) ∧
     (∀ a b,f a=f b → a=b) ∧ ∀ w : Mask k,
        tally (fun i=>w (f i))=total (keep c w) m l := by
  induction m with
  | zero =>
    exact ⟨0,rfl,(fun i=>nomatch i),(fun i=>nomatch i),(fun i=>nomatch i),fun _=>rfl⟩
  | succ m ih =>
    obtain ⟨n,e,f,y,u,t⟩ := ih (Nat.le_of_succ_le l)
    let i : Fin k := ⟨m,l⟩
    by_cases h : c i=true
    · refine ⟨n+1,by rw [total,if_pos h,← e],push f i,?_,?_,?_⟩
      · intro a
        rw [push];split
        · exact Nat.lt_succ_of_lt (y _)
        exact Nat.lt_succ_self _
      · intro a b g
        have z (a : Fin (n+1)) (j : ¬a.val<n) : a.val=n :=
          Nat.le_antisymm (Nat.le_of_lt_succ a.isLt) (Nat.le_of_not_gt j)
        rw [push,push] at g
        split at g <;> split at g
        · exact Fin.ext (congrArg (fun x : Fin n=>x.val) (u _ _ g))
        · exact False.elim (Nat.ne_of_lt (y _) (congrArg Fin.val g))
        · exact False.elim (Nat.ne_of_lt (y _) (congrArg Fin.val g.symm))
        · next ha hb => exact Fin.ext ((z a ha).trans (z b hb).symm)
      intro w
      rw [push_tally,t,total,keep,if_pos h]
    refine ⟨n,by rw [total,if_neg h,e],f,fun i=>Nat.lt_succ_of_lt (y i),u,?_⟩
    intro w
    rw [t,total,keep,if_neg h]
    rfl

open SuffixSharp (Ready)
open SuffixCount (count)
open RadixPhase (Letter)
variable (s : Ready r d j)
theorem cutoff (h : Nat) (p : Fin k → List (Letter r)) (v : UniquePlan s p h) :
    ∃ n, n≤h*(count r d 0 j-1) ∧ ∃ q : Fin n → List (Letter r),UniquePlan s q h := by
  obtain ⟨c,l,t⟩ := truncate (bits s p) h
  obtain ⟨n,e,f,_,u,w⟩ := compress c k (Nat.le_refl _)
  refine ⟨n,Nat.le_trans (Nat.le_of_eq e) l,fun i=>p (f i),
    fun a b g=>u a b (v.1 _ _ g),?_⟩
  intro a b ne
  change h≤tally (fun i=>diff (bits s p a) (bits s p b) (f i))
  rw [w]
  rcases t a b with g|g
  · exact g
  apply Nat.le_trans (v.2 _ _ ne)
  apply PowerPanel.mono
  intro i y
  apply (picked ..).mpr
  exact ⟨Decidable.byContradiction (fun z=>(different ..).mp y (g i z)),y⟩

#print axioms push_tally
#print axioms compress
#print axioms cutoff
end FreeProofAction.PanelDesign
