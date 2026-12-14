import TurnChord
set_option autoImplicit false
namespace TurnPair
open SignedOrderCore PairArithmetic
open CircleChart (sq sqGap Vertex Coincide UnitVertex nn)
variable {a b c d : Int} {p q r s : Raw}

open ModulusZone (Value)
open CircleChart (vertex X Y)
open SimplePole (mag)

def east : Raw := (1,0)
def quarter : Raw := (1,1)
def west : Raw := (0,1)
def westPoint : Vertex := ⟨(-1,0),1,positive 0⟩
def chart (t : Value) : Raw := (t.d,t.v)

theorem finite (t : Value) :
    read (chart t) (by change 0<t.d*t.d+t.v*t.v;rw [comm];exact SimplePole.pos t) =
    vertex 0 t := by
  have y : t.d*t.v+t.v*t.d=Y t := by
    rw [timesComm t.v,Y,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  have m : norm (chart t)=mag t := comm _ _
  unfold read vertex
  congr 1
  · exact Prod.ext rfl y

theorem vertical (h : 0<norm (0,b)) : Coincide (read (0,b) h) westPoint := by
  apply (faithful (q:=west) h (positive 0)).mpr
  change 0*1=b*0
  rw [zeroTimes,Int.mul_zero]

theorem shift (u v : Int) : compose (u,v) (bar quarter)=(u+v,v-u) := by
  dsimp only [compose,bar,quarter]
  rw [timesNeg,timesNeg,timesComm u 1,timesComm v 1,Int.one_mul,Int.one_mul,
    Int.sub_eq_add_neg,Int.neg_neg,comm (-u)];rfl

def decode (A : Vertex) : Raw :=
  if A.den + A.num.1=0 then west else (A.den+A.num.1,A.num.2)

theorem decode_pos (A : Vertex) : 0<norm (decode A) := by
  unfold decode
  by_cases e : A.den+A.num.1=0
  · rw [if_pos e];exact positive 0
  rw [if_neg e]
  exact (valid _).mpr (fun t => e (congrArg Prod.fst t))

private theorem zero_sq (h : b*b=0) : b=0 := by
  by_cases e : b=0
  · exact e
  have t := (valid (b,0)).mpr (fun f => e (congrArg Prod.fst f))
  change 0<b*b+0*0 at t
  rw [h,zeroTimes,Int.add_zero] at t
  exact False.elim (noLt (refl _) t)

theorem onto (A : Vertex) (e : UnitVertex A) :
    Coincide A (read (decode A) (decode_pos A)) := by
  have h := CircleChart.factor e
  rcases A with ⟨⟨a,b⟩,d,p⟩
  change sq a+sq b=sq d at e
  change (d+a)*(d+a)-b*b=2*a*(d+a) ∧ b*b+(d+a)*(d+a)=2*d*(d+a) at h
  dsimp only [Coincide,read,decode,norm,sq,compose]
  by_cases z : d+a=0
  · rw [if_pos z]
    have an : a= -d := by
      have t := congrArg (fun x => x+ -d) z
      dsimp only at t
      rw [comm d,asc,PairArithmetic.inverse,Int.add_zero,comm 0,Int.add_zero] at t
      exact t
    have bn : b=0 := by
      have t := h.2
      rw [z,zeroTimes,Int.mul_zero,Int.add_zero] at t
      exact zero_sq t
    change a*1=(-1)*d ∧ b*1=0*d
    rw [an,bn,timesComm (-d),Int.one_mul,timesComm (-1),timesNeg,timesComm d 1,
        Int.one_mul,zeroTimes,zeroTimes]
    exact ⟨rfl,rfl⟩
  rw [if_neg z]
  dsimp only
  have two (x : Int) : x+x=2*x := by rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  rw [comm ((d+a)*(d+a)),h.1,h.2,timesComm b (d+a),two]
  constructor <;> apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

-- In the existing polygon ledger a credit is four times a length.
theorem credit (h : 0<norm p) (g : 0<norm q) (l : Value) :
    CircleChart.Bottom (read p h) (read q g) l ↔
      0≤l.v ∧ sq l.v*(norm p*norm q) ≤ 64*sq (det p q)*sq l.d := by
  unfold CircleChart.Bottom
  rw [chord h g]
  change (0≤l.v ∧ sq l.v*sq (norm q*norm p) ≤
    16*(4*sq (det p q)*(norm p*norm q))*sq l.d) ↔ _
  rw [timesComm (norm q),show (64:Int)=16*4 from rfl]
  constructor
  · intro e
    refine ⟨e.1,unscale (mulPos h g) ?_⟩
    have w := e.2
    simp only [sq,slide,switch,timesComm] at w ⊢
    exact w
  intro e
  refine ⟨e.1,?_⟩
  have w := scale (mulPos h g) e.2
  simp only [sq,slide,switch,timesComm] at w ⊢
  exact w

theorem fixture :
    compose quarter quarter=(0,2) ∧
    Coincide (read (compose quarter quarter) (positive 3)) westPoint ∧
    compose (compose quarter quarter) (compose quarter quarter)=(-4,0) ∧
    Same (compose (compose quarter quarter) (compose quarter quarter)) east ∧
    compose (-1,1) (bar quarter)=(0,2) :=
  ⟨rfl,⟨rfl,rfl⟩,rfl,rfl,rfl⟩

#print axioms finite
#print axioms vertical
#print axioms shift
#print axioms decode_pos
#print axioms onto
#print axioms credit
#print axioms fixture
#eval compose quarter quarter
#eval compose (compose quarter quarter) (compose quarter quarter)
#eval decode westPoint
end TurnPair
