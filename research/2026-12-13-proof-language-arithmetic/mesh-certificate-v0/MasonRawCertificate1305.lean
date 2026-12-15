import MasonNonlinearFixture1300
set_option autoImplicit false
namespace CoefficientPole.MasonRawCertificate
open IntegerRowArithmetic PolynomialPowerWronskian
open ActualFactorInventory CompletedFactorInventory MasonCertificateCheck
open StockPolynomialPacking (Bezout)
open ListDegree (coefficients lastDegree last_exact)

structure RawBezout where
  stock : Int
  u : List Int
  v : List Int

def buildBezout (p q : List Int) (b : RawBezout) : Option (Bezout p q) :=
  if h : b.stock≠0 then
    if e : sameRows (plus (product p b.u) (product q b.v)) [b.stock]=true then
      some ⟨b.stock,h,b.u,b.v,(sameRows_exact _ _).mp e⟩
    else none
  else none

inductive Side where | left | right | sum
structure RawFactor where
  f : List Int
  order : Nat
  owner : Side
  quotient : List Int

def source (a b c : List Int) : Side → List Int
  | .left => a
  | .right => b
  | .sum => c

private theorem owns (a b c : List Int) (r : RawFactor)
    (ok : sameRows (timesPower r.f r.quotient (r.order+1)) (source a b c r.owner)=true) :
    (∃ p, ∀ k,coefficients (timesPower r.f p (r.order+1)) k=coefficients a k) ∨
    (∃ p, ∀ k,coefficients (timesPower r.f p (r.order+1)) k=coefficients b k) ∨
    (∃ p, ∀ k,coefficients (timesPower r.f p (r.order+1)) k=coefficients c k) := by
  have h := (sameRows_exact _ _).mp ok
  cases r with
  | mk f n s q =>
    cases s with
    | left => exact .inl ⟨q,h⟩
    | right => exact .inr (.inl ⟨q,h⟩)
    | sum => exact .inr (.inr ⟨q,h⟩)

def buildItem (a b c : List Int) (r : RawFactor) : Option (Item a b c) :=
  match h : lastDegree r.f with
  | none => none
  | some d =>
    if e : sameRows (timesPower r.f r.quotient (r.order+1)) (source a b c r.owner)=true then
      some ⟨r.f,r.order,d,(last_exact _ _).mp h,owns a b c r e⟩
    else none

inductive RawTree where
  | leaf (f : RawFactor)
  | fork (l r : RawTree) (w : RawBezout)

def buildTree (a b c : List Int) : RawTree → Option (Σ f, Inventory a b c f)
  | .leaf r => (buildItem a b c r).map (fun i=>⟨power i.f i.order,.leaf i⟩)
  | .fork l r w0 =>
    match buildTree a b c l,buildTree a b c r with
    | some ⟨p,u⟩,some ⟨q,v⟩ =>
      (buildBezout p q w0).map (fun w=>⟨product p q,.fork u v w⟩)
    | _,_ => none

structure Output (a b c : List Int) where
  leftDegree : Nat
  rightDegree : Nat
  sumDegree : Nat
  radicalDegree : Nat
  da : IntegerDegree.Degree (coefficients a) leftDegree
  db : IntegerDegree.Degree (coefficients b) rightDegree
  dc : IntegerDegree.Degree (coefficients c) sumDegree
  bound : leftDegree<radicalDegree ∧ rightDegree<radicalDegree ∧ sumDegree<radicalDegree

/-- No proof-valued arguments: verify the supplied finite data, or reject.
    The left polynomial must be nonconstant in this entry point. -/
def verify (a b c : List Int) (t : RawTree) (be : RawBezout) (stock : Int) :
    Option (Output a b c) :=
  match da : lastDegree a, db : lastDegree b, dc : lastDegree c with
  | some (i+1), some j, some k =>
    match buildTree a b c t, buildBezout a b be with
    | some ⟨_,tr⟩,some w =>
      if live : stock≠0 then
        if h : checkRelations tr stock=true then
          let pa := (last_exact _ _).mp da
          let pb := (last_exact _ _).mp db
          let pc := (last_exact _ _).mp dc
          some ⟨i+1,j,k,radical tr,pa,pb,pc,checked_degrees tr w pa pb pc live h⟩
        else none
      else none
    | _,_ => none
  | _,_,_ => none

def readings {a b c : List Int} (o : Output a b c) : Nat × Nat × Nat × Nat :=
  (o.leftDegree,o.rightDegree,o.sumDegree,o.radicalDegree)

private def fixture : RawTree :=
  .fork (.fork (.leaf ⟨[-1,0,1],1,.left,[1]⟩) (.leaf ⟨[0,1],1,.right,[4]⟩)
    ⟨1,[-1],[0,1]⟩) (.leaf ⟨[1,0,1],1,.sum,[1]⟩) ⟨2,[0,1],[2,0,-1]⟩

theorem fixture_accepts :
    (verify [1,0,-2,0,1] [0,0,4] [1,0,2,0,1] fixture ⟨4,[4],[2,0,-1]⟩ 4).map readings =
      some (4,2,4,5) := rfl

theorem fixture_rejects :
    (verify [1,0,-2,0,1] [0,0,4] [1,0,2,0,1] fixture ⟨4,[4],[3,0,-1]⟩ 4).isSome=false := rfl

#print axioms buildBezout
#print axioms buildItem
#print axioms buildTree
#print axioms verify
#print axioms fixture_accepts
#print axioms fixture_rejects
end CoefficientPole.MasonRawCertificate
