import PairedSlopes
set_option autoImplicit false
namespace PairedSlopes

def light (z : Int × Int) : Int × Int := (z.1+z.2,z.1-z.2)
def componentMul (a b : Int × Int) : Int × Int := (a.1*b.1,a.2*b.2)

theorem light_injective {x y : Int × Int} (h : light x=light y) : x=y := by
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  change x.1+x.2=y.1+y.2 at a
  change x.1-x.2=y.1-y.2 at b
  exact Prod.ext (by omega) (by omega)

theorem light_mul (x y : Int × Int) :
    light (mulSplit x y)=componentMul (light x) (light y) := by
  apply Prod.ext
  · change x.1*y.1+x.2*y.2+(x.1*y.2+x.2*y.1)=(x.1+x.2)*(y.1+y.2)
    simp only [Int.add_mul,Int.mul_add]
    omega
  · change x.1*y.1+x.2*y.2-(x.1*y.2+x.2*y.1)=(x.1-x.2)*(y.1-y.2)
    simp only [Int.sub_mul,Int.mul_sub]
    omega

theorem light_range (u v : Int) : (∃ z, light z=(u,v)) ↔ u%2=v%2 := by
  constructor
  · intro ⟨z,h⟩
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    change z.1+z.2=u at a
    change z.1-z.2=v at b
    omega
  · intro h
    refine ⟨((u+v)/2,(u-v)/2),Prod.ext ?_ ?_⟩ <;> simp only [light] <;> omega

theorem light_zero_channel (x : Int × Int) :
    (∃ y : Int × Int, y≠(0,0) ∧ mulSplit x y=(0,0)) ↔
      (light x).1=0 ∨ (light x).2=0 := by
  constructor
  · intro ⟨y,hy,m⟩
    by_cases h₁ : (light x).1=0
    · exact Or.inl h₁
    by_cases h₂ : (light x).2=0
    · exact Or.inr h₂
    exfalso
    have z := light_mul x y
    rw [m] at z
    have a := congrArg Prod.fst z.symm
    have b := congrArg Prod.snd z.symm
    change (light x).1*(light y).1=0 at a
    change (light x).2*(light y).2=0 at b
    apply hy
    apply light_injective
    exact Prod.ext ((Int.mul_eq_zero.mp a).resolve_left h₁)
      ((Int.mul_eq_zero.mp b).resolve_left h₂)
  · intro h
    rcases h with h|h
    · refine ⟨(1,1),by decide, light_injective ?_⟩
      rw [light_mul]
      change ((light x).1*2,(light x).2*0)=((0,0) : Int × Int)
      simp [h]
    · refine ⟨(1,-1),by decide, light_injective ?_⟩
      rw [light_mul]
      change ((light x).1*0,(light x).2*2)=((0,0) : Int × Int)
      simp [h]

#print axioms light_range
#print axioms light_zero_channel
end PairedSlopes
