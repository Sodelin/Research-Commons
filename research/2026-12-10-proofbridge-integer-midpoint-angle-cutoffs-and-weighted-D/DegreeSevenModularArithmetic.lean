import Lean
namespace ProofBridge.Mod71DegreeSeven
set_option maxRecDepth 8192

def add (a b : List Nat) : List Nat :=
  (List.range (max a.length b.length)).map fun i => ((a[i]?.getD 0)+(b[i]?.getD 0)) % 71

def mul (a b : List Nat) : List Nat :=
  (List.range (a.length+b.length-1)).map fun j =>
    (List.range (j+1)).foldl (fun s i => (s+(a[i]?.getD 0)*(b[j-i]?.getD 0))%71) 0

def trim (a : List Nat) : List Nat := ((a.reverse.dropWhile (· == 0)).reverse)

def f : List Nat := [43,25,42,14,57,47,4]
def r2 : List Nat := [69,40,5,42,35,56]
def r3 : List Nat := [54,13,17,29,12,21]

theorem modular_coprime_certificate_2 :
    trim (add (mul f [6,6,53,70,50]) (mul r2 [22,5,40,60,25,37])) = [1] := by decide
theorem modular_coprime_certificate_3 :
    trim (add (mul f [42,11,2,51,2]) (mul r3 [31,59,9,41,1,3])) = [1] := by decide

#print axioms modular_coprime_certificate_2
#print axioms modular_coprime_certificate_3
end ProofBridge.Mod71DegreeSeven
