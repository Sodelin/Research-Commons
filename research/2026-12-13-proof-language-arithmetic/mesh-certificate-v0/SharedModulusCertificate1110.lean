import Init.Omega
set_option autoImplicit false
namespace SharedModulusCertificate1110

private theorem sub_pair (x y a : Int) : (y-a)-(x-a)=y-x := by
  rw [Int.sub_sub,Int.add_comm a (x-a),Int.sub_add_cancel]

private theorem sub_chain (a b c : Int) : (a-b)+(b-c)=a-c := by
  calc
    (a-b)+(b-c) = ((a-b)+b)+(-c) := by rw [Int.sub_eq_add_neg (a:=b),Int.add_assoc]
    _ = a-c := by rw [Int.sub_add_cancel,Int.sub_eq_add_neg]

def Glued (m n a b x : Int) := m ∣ (x-a) ∧ n ∣ (x-b)

theorem compatible {d u v a b x : Int} (h : Glued (d*u) (d*v) a b x) : d ∣ (b-a) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  refine ⟨u*p-v*q,?_⟩
  rw [Int.mul_sub,←Int.mul_assoc,←Int.mul_assoc,←hp,←hq]
  simp only [Int.sub_eq_add_neg,Int.neg_add,Int.neg_neg]
  calc
    b + -a = (b + -a) + (x + -x) := by rw [Int.add_right_neg,Int.add_zero]
    _ = _ := by ac_rfl

theorem witness {d u v s t a b k : Int} (e : u*s+v*t=1) (h : b-a=d*k) :
    Glued (d*u) (d*v) a b (a+(d*u)*(s*k)) := by
  constructor
  · exact ⟨s*k, by omega⟩
  · refine ⟨-(t*k),?_⟩
    have E : d*k=(d*u)*(s*k)+(d*v)*(t*k) := by
      calc
        d*k = d*((u*s+v*t)*k) := by rw [e,Int.one_mul]
        _ = _ := by
          rw [Int.add_mul,Int.mul_add]
          congr 1 <;> ac_rfl
    rw [Int.mul_neg]
    omega

private theorem common_multiple {d u v s t z : Int} (hd : d≠0) (e : u*s+v*t=1)
    (a : d*u ∣ z) (b : d*v ∣ z) : d*u*v ∣ z := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  have uv : u*p=v*q := Int.eq_of_mul_eq_mul_left hd (by
    rw [←Int.mul_assoc,←Int.mul_assoc,←hp,←hq])
  have P : p=v*(q*s+p*t) := by
    calc
      p = (u*s+v*t)*p := by rw [e,Int.one_mul]
      _ = (u*p)*s+(v*p)*t := by rw [Int.add_mul]; congr 1 <;> ac_rfl
      _ = _ := by rw [uv,Int.mul_add]; congr 1 <;> ac_rfl
  refine ⟨q*s+p*t,?_⟩
  calc
    z = (d*u)*p := hp
    _ = (d*u)*(v*(q*s+p*t)) := congrArg (fun z=>d*u*z) P
    _ = _ := by ac_rfl

/-- The two local congruences glue iff their shared overlap agrees. The
    witness is explicit, and the whole solution fiber is one residue class.
    Bezout is input data here, not a choice-selected inverse. -/
theorem glued_iff {d u v s t a b : Int} (hd : d≠0) (e : u*s+v*t=1) :
    (d ∣ (b-a)) ↔ ∃ x, Glued (d*u) (d*v) a b x ∧
      ∀ y, Glued (d*u) (d*v) a b y ↔ (d*u*v ∣ (y-x)) := by
  constructor
  · rintro ⟨k,K⟩
    let x := a+(d*u)*(s*k)
    have X : Glued (d*u) (d*v) a b x := witness e K
    refine ⟨x,X,fun y=>⟨?_,?_⟩⟩
    · intro Y
      have A := Int.dvd_sub Y.1 X.1
      have B := Int.dvd_sub Y.2 X.2
      have da : (y-a)-(x-a)=y-x := sub_pair x y a
      have db : (y-b)-(x-b)=y-x := sub_pair x y b
      exact common_multiple hd e (da ▸ A) (db ▸ B)
    · rintro ⟨q,Q⟩
      have A : d*u ∣ (y-x) := ⟨v*q,by rw [Q]; ac_rfl⟩
      have B : d*v ∣ (y-x) := ⟨u*q,by rw [Q]; ac_rfl⟩
      have da : (y-x)+(x-a)=y-a := sub_chain y x a
      have db : (y-x)+(x-b)=y-b := sub_chain y x b
      exact ⟨da ▸ Int.dvd_add A X.1,db ▸ Int.dvd_add B X.2⟩
  · rintro ⟨x,h,_⟩
    exact compatible h

theorem incompatible_example : ¬ ∃ x, Glued 6 10 1 0 x := by
  rintro ⟨x,X⟩
  have e : (2:Int) ∣ (0-1) := compatible (d:=2) (u:=3) (v:=5) X
  exact (by decide : ¬ (2:Int) ∣ (0-1)) e

theorem compatible_example : ∃ x, Glued 6 10 2 8 x ∧
    ∀ y, Glued 6 10 2 8 y ↔ (30 ∣ (y-x)) :=
  (glued_iff (d:=2) (u:=3) (v:=5) (s:=2) (t:=-1) (a:=2) (b:=8) (by decide) (by decide)).mp
    (by decide)

#print axioms incompatible_example
#print axioms compatible_example
#print axioms compatible
#print axioms witness
#print axioms glued_iff
end SharedModulusCertificate1110
