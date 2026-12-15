import AffineRootPanel2240
set_option autoImplicit false
namespace CoefficientPole.RootPanelRecode2240
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RelationalTail (Family)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open BernsteinLocalMargin2140 (namedImage)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedRootPanel2235 (Panel stock)
open PolynomialDecisionNamed2200 (NamedRoot)
open AdjacentSplice (Same)

theorem transport {p q : Row} (S : ∀ x, Same (read p x) (read q x))
    (a b : Value) (X : Family) (H : RootAt p a b X) : RootAt q a b X := by
  refine ⟨H.1,?_⟩
  constructor
  · intro k K
    obtain ⟨n,N⟩ := H.2.1 k K
    refine ⟨n,?_⟩
    rintro _ z ⟨i,I,x,W,C,rfl⟩ Z E
    exact N (read p x) z ⟨i,I,x,W,C,rfl⟩ Z (GaugeReplay.carrySep rfl (S x).symm E)
  · intro k K
    obtain ⟨n,N⟩ := H.2.2 k K
    refine ⟨n,?_⟩
    rintro z _ Z ⟨i,I,x,W,C,rfl⟩ E
    exact N z (read p x) Z ⟨i,I,x,W,C,rfl⟩ (GaugeReplay.carrySep (S x).symm rfl E)

theorem existsIff {p q : Row} (S : ∀ x, Same (read p x) (read q x)) (a b : Value) :
    NamedRoot p a b ↔ NamedRoot q a b := by
  exact ⟨fun ⟨X,C,H⟩ => ⟨X,(transport S a b X ⟨C,H⟩).1,(transport S a b X ⟨C,H⟩).2⟩,
    fun ⟨X,C,H⟩ => ⟨X,(transport (fun x => (S x).symm) a b X ⟨C,H⟩).1,
      (transport (fun x => (S x).symm) a b X ⟨C,H⟩).2⟩⟩

def recode {p q : Row} (S : ∀ x, Same (read p x) (read q x)) {a b : Value}
    (T : Panel p a b) : Panel q a b :=
  match T with
  | .empty W N => .empty W (fun H => N ((existsIff S _ _).mpr H))
  | .isolated W H => .isolated W (by
      obtain ⟨X,R,U⟩ := H
      exact ⟨X,transport S _ _ X R,fun Y D => U Y (transport (fun x => (S x).symm) _ _ Y D)⟩)
  | .split A M B U V N L R =>
    .split A M B (fun H => U ((MasonSupportZero.zeroRecode (S _)).mpr H))
      (fun H => V ((MasonSupportZero.zeroRecode (S _)).mpr H))
      (fun H => N ((existsIff S _ _).mpr H)) (recode S L) (recode S R)

theorem stockEq {p q : Row} (S : ∀ x, Same (read p x) (read q x)) {a b : Value}
    (T : Panel p a b) : stock (recode S T)=stock T := by
  induction T with
  | empty => rfl
  | isolated => rfl
  | split _ _ _ _ _ _ _ _ L R => simp only [recode,stock,L,R]

open ListDegree (lastDegree last_exact)
open BernsteinRawQuadratic (row)

theorem rawCoeffs (c l : Int) (N : l≠0) :
    RawExactDegree.compact [c,l,0]=[c,l] := by
  have D : lastDegree [c,l,0]=some 1 := (last_exact _ _).mpr
    ⟨(by intro i I; cases i with
        | zero => omega
        | succ i =>
          cases i with
          | zero => omega
          | succ i => cases i <;> rfl),
      N⟩
  unfold RawExactDegree.compact
  rw [D]
  rfl

theorem canonicalRead (p : Row) (c l : Int) (N : l≠0)
    (H : (CompactEagerFTC.compact p).num=[c,l]) (x : Value) :
    Same (read (row c l 0 (CompactEagerFTC.compact p).den (CompactEagerFTC.positive p)) x) (read p x) := by
  let d := CompactEagerFTC.compact p
  let r := row c l 0 d.den (CompactEagerFTC.positive p)
  have J (k : Row) (K : 0<k.den) (U : k.num=[c,l]) :
      RawExactDegree.row (row c l 0 k.den K)=k := by
    cases k with
    | mk n z live =>
      change n=[c,l] at U
      subst n
      simp only [RawExactDegree.row,row,rawCoeffs c l N]
  have E : RawExactDegree.row r = d := J d (CompactEagerFTC.positive p) H
  have G := RawExactDegree.sameRead r x
  rw [E] at G
  exact AdjacentSplice.same_trans G.symm (CompactEagerFTC.sameRead p x)

def compileAffine (p : Row) (c l : Int) (N : l≠0) (H : (CompactEagerFTC.compact p).num=[c,l])
    (a b : Value) (O : WindowSlope.le a b) : Panel p a b :=
  recode (canonicalRead p c l N H) (AffineRootPanel2240.compile c l _ (CompactEagerFTC.positive p) N a b O)

theorem affineCount (p : Row) (c l : Int) (N : l≠0) (H : (CompactEagerFTC.compact p).num=[c,l])
    (a b : Value) (O : WindowSlope.le a b) :
    stock (compileAffine p c l N H a b O)=1 ↔ PoleFixture.In a b (AffineRootPanel2240.candidate c l N) := by
  unfold compileAffine
  rw [stockEq]
  exact (AffineRootPanel2240.output _ _ _ _ _ _ _ _).1

def dispatch (p : Row) (a b : Value) (O : WindowSlope.le a b) : Option (Panel p a b) :=
  match H : (CompactEagerFTC.compact p).num with
  | [c,l] => if N : l≠0 then some (compileAffine p c l N H a b O) else none
  | _ => none

theorem recognizes (p : Row) (a b : Value) (O : WindowSlope.le a b) (c l : Int)
    (N : l≠0) (H : (CompactEagerFTC.compact p).num=[c,l]) :
    dispatch p a b O=some (compileAffine p c l N H a b O) := by
  unfold dispatch
  split
  · rename_i c' l' E
    have J := E.symm.trans H
    simp only [List.cons.injEq] at J
    obtain ⟨rfl,rfl,_⟩ := J
    rw [dif_pos N]
  · rename_i J
    exact (J c l H).elim

private def demo : Row := ⟨[3,-6,0,0],-5,by decide⟩
private def half : Value := ⟨1,2,by decide⟩
theorem tests :
    (dispatch demo (atom 0) half (by decide)).map stock = some 1 ∧
    (dispatch demo (atom 0) (atom 0) (by decide)).map stock = some 0 := by decide

#print axioms recognizes
#print axioms tests
#print axioms transport
#print axioms recode
#print axioms stockEq
#print axioms affineCount
end CoefficientPole.RootPanelRecode2240
