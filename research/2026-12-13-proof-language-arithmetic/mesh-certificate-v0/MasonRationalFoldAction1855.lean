import MasonRationalFoldFactor1850
set_option autoImplicit false
namespace CoefficientPole.MasonRationalFoldAction
open MasonGeneralRationalABC (Row)
open MasonGeneralRationalAlias (RowSame)
open MasonRationalLatticeAbsorption (G L Normal Same norm normSame normalized_unique join_normal recode)
open MasonRationalCommonFactor (times mulD)
open MasonRationalFoldFactor (g l gcdScale lcmScale lcmExact)
open MasonRationalLcmFold (unit)
open MasonLiteralRationalLcm (QDiv fromStocked)
open IntegerRowArithmetic (product_eval eval_identifies)

theorem lNormal (xs : List Row) : Normal (l xs) := by
  cases xs with
  | nil => exact .inr ⟨0,by decide,by decide,by decide⟩
  | cons x xs => exact join_normal x (l xs)

def assocTimes (a b c : Row) : Same (times a (times b c)) (times (times a b) c) := by
  have H := eval_identifies (times a (times b c)).num (times (times a b) c).num
    (fun x=>by simp only [times,product_eval,Int.mul_assoc])
  let P := StockEuclideanTransfer.self (times a (times b c)).num
  let Q := StockEuclideanTransfer.self (times (times a b) c).num
  let R : MasonStripScale.Rel (times a (times b c)).num (times (times a b) c).num :=
    ⟨1,1,by decide,by decide,fun k=>congrArg (fun x=>1*x) (H k)⟩
  exact ⟨fromStocked (MasonStripScale.move R P),
    fromStocked (MasonStripScale.move (MasonStripScale.flip R) Q)⟩

def actionSame (a b c : Row) :
    Same (norm (times (times a b) c)) (norm (times a (norm (times b c)))) :=
  let B := normSame (times b c)
  let P : Same (times a (times b c)) (times a (norm (times b c))) :=
    ⟨mulD a B.forward,mulD a B.backward⟩
  let A := normSame (times (times a b) c)
  let C := assocTimes a b c
  (⟨A.backward,A.forward⟩ : Same _ _).chain
    ((⟨C.backward,C.forward⟩ : Same _ _).chain (P.chain (normSame _)))

theorem normalAction (a b c : Row) :
    RowSame (norm (times (times a b) c)) (norm (times a (norm (times b c)))) :=
  normalized_unique (MasonRationalGcdFold.monicOrZero ..) (MasonRationalGcdFold.monicOrZero ..)
    (actionSame a b c)

def mapG (a b : Row→Row) (E : ∀ p, Same (a p) (b p)) :
    (xs : List Row) → Same (g (xs.map a)) (g (xs.map b))
  | [] => ⟨MasonRationalLatticeAbsorption.self _,MasonRationalLatticeAbsorption.self _⟩
  | p::ps => MasonRationalLatticeAbsorption.meetCongr (E p) (mapG a b E ps)

def mapL (a b : Row→Row) (E : ∀ p, Same (a p) (b p)) :
    (xs : List Row) → Same (l (xs.map a)) (l (xs.map b))
  | [] => ⟨MasonRationalLatticeAbsorption.self _,MasonRationalLatticeAbsorption.self _⟩
  | p::ps => MasonRationalLatticeAbsorption.joinCongr (E p) (mapL a b E ps)

theorem gcdCompose (a b : Row) (xs : List Row) :
    RowSame (g (xs.map (fun x => times a (times b x))))
      (norm (times a (norm (times b (g xs))))) := by
  obtain ⟨B⟩ := gcdScale (times a b) xs
  have C := mapG _ _ (assocTimes a b) xs
  exact normalized_unique (MasonRationalGcdFold.foldMonicOrZero _) (MasonRationalGcdFold.monicOrZero ..)
    (C.chain (B.chain ((normSame _).chain (actionSame a b (g xs)))))

theorem lcmCompose (a b : Row) (xs : List Row) :
    (xs ≠ [] ∨ Nonempty (QDiv (times a b) unit)) →
    RowSame (l (xs.map (fun x => times a (times b x))))
      (norm (times a (norm (times b (l xs))))) := by
  intro H
  obtain ⟨B⟩ := (lcmExact (times a b) xs).mpr H
  have C := mapL _ _ (assocTimes a b) xs
  exact normalized_unique (lNormal _) (MasonRationalGcdFold.monicOrZero ..)
    (C.chain (B.chain ((normSame _).chain (actionSame a b (l xs)))))

#print axioms normalAction
#print axioms gcdCompose
#print axioms lcmCompose
end CoefficientPole.MasonRationalFoldAction
