import TriangleMargin
import Slit
set_option autoImplicit false
namespace Polygon
open GaussianCleared TriangleResidual DirectContourSums
-- Adapted from TriangleSupply.actual: accept any common multiple.
theorem common (n : Nat) (a h k : G) (B : Int) (hn : 0<n) (hb : 0≤B)
    (q : normSq (quartic h k)≤B*B) (c : normSq (cubic h k)≤B*B)
    (sep : protectedGrid n a h k) (R : Int) (hr : 0<R) (dv : ledger n a h k ∣ R) :
    let H := book (hz n a h k) R (twice h)
    let V := book (vz n a h k) R (twice k)
    let J := book (jz n a h k) R (twice (sub k h))
    0<R ∧ ∀ im : Bool,
      -(2*(R*B))≤((n:Int)*n)*boundary n H V J im ∧
      ((n:Int)*n)*boundary n H V J im≤2*(R*B) := by
  have ph : stock n (hz n a h k) ∣ R := Int.dvd_trans (Int.dvd_mul_right _ _) dv
  have pv : stock n (vz n a h k) ∣ R := Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_left _ _)) dv
  have pj : stock n (jz n a h k) ∣ R := Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_left _ _) (Int.dvd_mul_left _ _)) dv
  have sh (i j : Nat) (hij : i+j<n) : Clear n (hz n a h k i j) :=
    sep (2*i+1) (2*j) (by omega) (by omega) (by omega)
  have sv (i j : Nat) (hij : i+j<n) : Clear n (vz n a h k i j) :=
    sep (2*i) (2*j+1) (by omega) (by omega) (by omega)
  have sj (i j : Nat) (hij : i+j<n) : Clear n (jz n a h k i j) :=
    sep (2*i+1) (2*j+1) (by omega) (by omega) (by omega)
  refine ⟨hr,fun im => contour n R B h k _ _ _ (by omega) hr hb q c ?_ ?_ im⟩
  · intro j i hj hi
    refine ⟨jz n a h k i j,?_⟩
    unfold validBlock
    obtain ⟨l,r,u,v⟩ := places n i j a h k
    rw [l,r,u,v]
    exact ⟨sh _ _ (by omega),sh _ _ (by omega),sv _ _ (by omega),sv _ _ (by omega),
      book_spec _ (by omega) (by omega) (sh _ _ (by omega)) ph,
      book_spec _ (by omega) (by omega) (sh _ _ (by omega)) ph,
      book_spec _ (by omega) (by omega) (sv _ _ (by omega)) pv,
      book_spec _ (by omega) (by omega) (sv _ _ (by omega)) pv⟩
  · intro j hj
    let i := n-j-1
    refine ⟨jz n a h k i j,?_⟩
    unfold validTip
    obtain ⟨l,_,u,_⟩ := places n i j a h k
    rw [l,u]
    exact ⟨sh _ _ (by omega),sv _ _ (by omega),sj _ _ (by omega),
      book_spec _ (by omega) (by omega) (sh _ _ (by omega)) ph,
      book_spec _ (by omega) (by omega) (sv _ _ (by omega)) pv,
      book_spec _ (by omega) (by omega) (sj _ _ (by omega)) pj⟩



def z (n i : Nat) (a b : G) := add (sc (2*(n:Int)-(2*i+1)) a) (sc (2*i+1) b)
def cell (R : Int) (n i : Nat) (a b : G) :=
  mul (mul (R/normSq (z n i a b),0) (twice (sub b a))) (conj (z n i a b))
def line (R : Int) (n : Nat) (im : Bool) (a b : G) :=
  total (fun i => part im (cell R n i a b)) n

theorem reversal (R : Int) (n i : Nat) (a b : G) (hi : i<n) :
    cell R n (n-i-1) b a = neg (cell R n i a b) := by
  have e : z n (n-i-1) b a=z n i a b := by
    unfold z
    rw [show (2:Int)*((n-i-1:Nat):Int)+1=2*n-(2*i+1) by omega,
      show 2*(n:Int)-(2*n-(2*i+1))=2*i+1 by omega]
    exact Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  unfold cell
  rw [e]
  generalize z n i a b = p
  generalize R/normSq p = r
  apply Prod.ext <;>
    simp only [mul,neg,twice,sub,add,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul] <;> omega

theorem flip (f : Nat → Int) (n : Nat) :
    total (fun i => f (n-i-1)) n=total f n := by
  have gen (m : Nat) (h : m≤n) :
      total (fun i => f (n-i-1)) m + total f (n-m)=total f n := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      have t := ih (by omega)
      rw [show n-m=n-m-1+1 by omega,total] at t
      rw [total,show n-(m+1)=n-m-1 by omega]
      omega
  simpa [total] using gen n (Nat.le_refl _)

theorem alt (R : Int) (n : Nat) (im : Bool) : Slit.Alt (line R n im) := by
  intro a b
  unfold line
  rw [←flip (fun i => part im (cell R n i b a)) n]
  have e := total_eq (fun i => part im (cell R n (n-i-1) b a))
      (fun i => (-1)*part im (cell R n i a b)) n (by
        intro i hi
        dsimp only
        rw [reversal _ _ _ _ _ hi]
        cases im <;> simp [part,neg])
  rw [scale_total,Int.neg_mul,Int.one_mul] at e
  exact (Int.neg_neg _).symm.trans (congrArg Neg.neg e).symm

theorem zh (n i : Nat) (a b c : G) :
    z n i a b=hz n a (sub b a) (sub c a) i 0 := by
  apply Prod.ext <;> simp only [z,hz,port,sc,add,sub,Int.natCast_zero,Int.mul_zero,Int.zero_mul,
    Int.sub_mul,Int.mul_sub] <;> omega

theorem zv (n i : Nat) (a b c : G) :
    z n i a c=vz n a (sub b a) (sub c a) 0 i := by
  apply Prod.ext <;> simp only [z,vz,port,sc,add,sub,Int.natCast_zero,Int.mul_zero,Int.zero_mul,
    Int.sub_mul,Int.mul_sub] <;> omega

theorem zj (n i : Nat) (a b c : G) (hi : i<n) :
    z n i b c=jz n a (sub b a) (sub c a) (n-i-1) i := by
  unfold jz
  rw [show (2:Int)*((n-i-1:Nat):Int)+1=2*n-(2*i+1) by omega]
  apply Prod.ext <;> simp only [z,port,sc,add,sub,Int.mul_sub,Int.sub_mul] <;> omega

theorem glue (R : Int) (n : Nat) (a b c : G) (im : Bool) :
    Slit.face (line R n im) (a,b,c) =
    boundary n (book (hz n a (sub b a) (sub c a)) R (twice (sub b a)))
      (book (vz n a (sub b a) (sub c a)) R (twice (sub c a)))
      (book (jz n a (sub b a) (sub c a)) R (twice (sub (sub c a) (sub b a)))) im := by
  have eq : sub (sub c a) (sub b a)=sub c b := by apply Prod.ext <;> simp only [sub] <;> omega
  simp only [Slit.face,boundary]
  rw [alt R n im c a,←Int.sub_eq_add_neg,eq]
  unfold line
  congr 1
  · congr 1
    · apply total_eq
      intro i _
      simp only [cell,book,zh n i a b c]
    · apply total_eq
      intro i hi
      simp only [cell,book,zj n i a b c hi]
  · apply total_eq
    intro i _
    simp only [cell,book,zv n i a b c]

def Size (l : List Slit.Face) (D : Int) :=
  ∀ f ∈ l, ∃ q : G, normSq q≤D ∧ 0<dot q f.1 ∧ 0<dot q f.2.1 ∧ 0<dot q f.2.2

theorem chooseD (l : List Slit.Face) (h : ∀ f ∈ l, Slit.Safe f) : ∃ D : Int, 0<D ∧ Size l D := by
  induction l with
  | nil => exact ⟨1,by decide,by simp [Size]⟩
  | cons f l ih =>
    obtain ⟨u,v,a,b,c⟩ := h f List.mem_cons_self
    obtain ⟨D,p,s⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have t := nonneg (u,v)
    refine ⟨D+normSq (u,v),by omega,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|j
    · exact ⟨(u,v),by omega,a,b,c⟩
    · obtain ⟨q,r,y,z,w⟩ := s g j
      exact ⟨q,by omega,y,z,w⟩

def clean (n : Nat) (D : Int) (a b c : G) :=
  protectedGrid n (sc D a) (sub (sc D b) (sc D a)) (sub (sc D c) (sc D a))

theorem clean_of (n : Nat) (D : Int) (hd : 0<D) (a b c q : G) (s : normSq q≤D)
    (x : 0<dot q a) (y : 0<dot q b) (z : 0<dot q c) : clean n D a b c := by
  have inc (p : G) (j : 0<dot q p) : D≤dot q (sc D p) := by
    have k := Int.mul_le_mul_of_nonneg_left (show 1≤dot q p by omega) (Int.le_of_lt hd)
    rw [Int.mul_one] at k
    simpa only [dot,sc,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using k
  have red (p r : G) : add p (sub r p)=r := by apply Prod.ext <;> simp only [add,sub] <;> omega
  have t := Int.mul_le_mul_of_nonneg_left (show 1≤D+D by omega) (show 0≤D+D by omega)
  rw [Int.mul_one] at t
  exact margin _ _ _ _ q D hd (by omega) (inc _ x) (by rw [red]; exact inc _ y) (by rw [red];exact inc _ z)

def U (D : Int) (f : Slit.Face) := sub (sc D f.2.1) (sc D f.1)
def V (D : Int) (f : Slit.Face) := sub (sc D f.2.2) (sc D f.1)
def cost (D : Int) (f : Slit.Face) := budget (U D f) (V D f)
def factorF (D : Int) (n : Nat) (f : Slit.Face) := ledger n (sc D f.1) (U D f) (V D f)
def q (D R : Int) (n : Nat) (im : Bool) : Slit.Charge :=
  fun a b => line R n im (sc D a) (sc D b)

theorem chooseB (l : List Slit.Face) (D : Int) : ∃ B : Int, 0<B ∧ ∀ f ∈ l, cost D f≤B := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons f l ih =>
    obtain ⟨B,h,j⟩ := ih
    refine ⟨max B (cost D f),by omega,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|k
    · omega
    · have := j t k;omega

theorem chooseR (l : List Slit.Face) (D : Int) (n : Nat) :
    ∃ R : Int, 0<R ∧ ∀ f ∈ l, factorF D n f ∣ R := by
  induction l with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons f l ih =>
    obtain ⟨R,h,j⟩ := ih
    have p : 0<factorF D n f := Int.mul_pos (stock_pos _ _) (Int.mul_pos (stock_pos _ _) (stock_pos _ _))
    refine ⟨_,Int.mul_pos p h,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|k
    · exact Int.dvd_mul_right _ _
    · exact Int.dvd_trans (j t k) (Int.dvd_mul_left _ _)

def scaled (D R : Int) (n : Nat) (im : Bool) : Slit.Charge :=
  fun a b => ((n:Int)*n)*q D R n im a b

theorem bound {D R B : Int} {n : Nat} (f : Slit.Face) (hn : 0<n) (hr : 0<R) (hb : 0<B)
    (sep : clean n D f.1 f.2.1 f.2.2) (bc : cost D f≤B) (r : factorF D n f ∣ R) (im : Bool) :
    -(2*(R*B))≤Slit.face (scaled D R n im) f ∧ Slit.face (scaled D R n im) f≤2*(R*B) := by
  have t := Int.mul_le_mul_of_nonneg_right (show 1≤B by omega) (Int.le_of_lt hb)
  rw [Int.one_mul] at t
  have j := nonneg (quartic (U D f) (V D f))
  have m := nonneg (cubic (U D f) (V D f))
  unfold cost budget at bc
  have h := (common n (sc D f.1) (U D f) (V D f) B hn (Int.le_of_lt hb) (by omega) (by omega)
    sep R hr r).2 im
  change _ ≤ _ ∧ _ ≤ _
  have eq : Slit.face (scaled D R n im) f =
      ((n:Int)*n)*Slit.face (line R n im) (sc D f.1,sc D f.2.1,sc D f.2.2) := by
    simp only [Slit.face,scaled,q,Int.mul_add]
  rw [eq,glue]
  exact h

theorem scaled_path (D R : Int) (n : Nat) (im : Bool) (x : Nat → G) (m : Nat) :
    Slit.path (scaled D R n im) x m=((n:Int)*n)*Slit.path (q D R n im) x m := by
  induction m with
  | zero => simp [Slit.path]
  | succ m ih => rw [Slit.path,Slit.path,ih,Int.mul_add];rfl


def borders (x : Nat → G) : Nat → List Slit.Face
  | 0 => [(Slit.N,Slit.W,Slit.W),(Slit.W,Slit.S,Slit.S),(Slit.S,Slit.E,Slit.E),(Slit.E,Slit.N,Slit.N)]
  | m+1 => (x m,x (m+1),x (m+1)) :: borders x m

def Realized (D R : Int) (n : Nat) (a b : G) := ∀ i, i<n →
  let p := sc D a
  let t := sc D b
  Clear n (z n i p t) ∧ pay R (z n i p t) (twice (sub t p)) (cell R n i p t)

theorem borders_safe {x : Nat → G} {m : Nat}
    (guard : ∀ i, i<m → Slit.Edge (x i) (x (i+1))) : ∀ f ∈ borders x m, Slit.Safe f := by
  induction m with
  | zero =>
    intro f hf
    simp only [borders,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact ⟨-1,1,by decide,by decide,by decide⟩
    · exact ⟨-1,-1,by decide,by decide,by decide⟩
    · exact ⟨1,-1,by decide,by decide,by decide⟩
    · exact ⟨1,1,by decide,by decide,by decide⟩
  | succ m ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · obtain ⟨u,v,b,c⟩ := guard m (by omega)
      exact ⟨u,v,b,c,c⟩
    · exact ih (fun i j => guard i (by omega)) f h

theorem first {D R : Int} {n : Nat} (f : Slit.Face)
    (sep : clean n D f.1 f.2.1 f.2.2) (r : factorF D n f ∣ R) :
    Realized D R n f.1 f.2.1 := by
  intro i hi
  dsimp only
  have h : Clear n (hz n (sc D f.1) (U D f) (V D f) i 0) :=
    sep (2*i+1) (2*(0:Nat)) (by omega) (by omega) (by omega)
  have d : stock n (hz n (sc D f.1) (U D f) (V D f)) ∣ R :=
    Int.dvd_trans (Int.dvd_mul_right _ _) r
  unfold cell
  rw [zh n i _ _ (sc D f.2.2)]
  exact ⟨h,book_spec _ hi (by omega) h d⟩

theorem polygon {x : Nat → G} {m : Nat} (closed : x m=x 0)
    (guard : ∀ i, i<m → Slit.Edge (x i) (x (i+1))) :
    ∃ D B : Int, 0<D ∧ 0<B ∧ ∀ n : Nat, 0<n → ∃ R : Int, 0<R ∧
      (∀ f ∈ Slit.ledger x m, factorF D n f ∣ R) ∧
      (∀ f ∈ borders x m, Realized D R n f.1 f.2.1) ∧
      ∀ im : Bool,
      let Q := q D R n im
      let gap := Slit.path Q x m - Slit.path Slit.hit x m * Slit.period Q
      let cap := 3*(m:Int)*(2*(R*B));
      -cap≤((n:Int)*n)*gap ∧ ((n:Int)*n)*gap≤cap := by
  let all := Slit.ledger x m ++ borders x m
  obtain ⟨D,hd,s⟩ := chooseD all (by
    intro f hf
    exact (List.mem_append.mp hf).elim (Slit.guards guard f) (borders_safe guard f))
  obtain ⟨B,hb,c⟩ := chooseB (Slit.ledger x m) D
  refine ⟨D,B,hd,hb,?_⟩
  intro n hn
  obtain ⟨R,hr,r⟩ := chooseR all D n
  refine ⟨R,hr,fun f hf => r f (List.mem_append.mpr (.inl hf)),?_,?_⟩
  · intro f hf
    have t : f ∈ all := List.mem_append.mpr (.inr hf)
    obtain ⟨p,y,w,z,v⟩ := s f t
    exact first f (clean_of n D hd _ _ _ p y w z v) (r f t)
  intro im
  have a : Slit.Alt (scaled D R n im) := by
    intro u v
    unfold scaled q
    rw [alt R n im (sc D u) (sc D v),Int.mul_neg]
  have j := Slit.loop_bound closed guard a (Int.le_of_lt (Int.mul_pos (show (0:Int)<2 by decide)
    (Int.mul_pos hr hb))) (by
      intro f hf _
      have t : f ∈ all := List.mem_append.mpr (.inl hf)
      obtain ⟨p,y,w,z,v⟩ := s f t
      exact bound f hn hr hb (clean_of n D hd _ _ _ p y w z v) (c f hf) (r f t) im)
  have e : Slit.period (scaled D R n im)=((n:Int)*n)*Slit.period (q D R n im) := by
    simp only [Slit.period,scaled,Int.mul_add]
  dsimp only at j ⊢
  rw [scaled_path,e,Int.mul_left_comm (Slit.path Slit.hit x m),←Int.mul_sub] at j
  exact j

#print axioms glue
#print axioms alt
#print axioms polygon
end Polygon
