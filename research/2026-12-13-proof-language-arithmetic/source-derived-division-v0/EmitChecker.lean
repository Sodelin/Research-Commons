import SourceDiv

namespace SourceDiv

def Port.js : Port → String
  | .n => "n" | .d => "d" | .q => "q" | .r => "r"

def Term.js : Term → String
  | .lit n => toString n ++ "n"
  | .get p => p.js
  | .add a b => "(" ++ a.js ++ " + " ++ b.js ++ ")"
  | .mul a b => "(" ++ a.js ++ " * " ++ b.js ++ ")"

def Atom.js : Atom → String
  | .less a b => "(" ++ a.js ++ " < " ++ b.js ++ ")"
  | .equal a b => "(" ++ a.js ++ " === " ++ b.js ++ ")"

def generatedJS : String :=
  "// Generated from SourceDiv.source by EmitChecker.lean. Inputs must be nonnegative BigInts.\n" ++
  "export function check(n, d, q, r) {\n  return " ++
  String.intercalate " && " (source.lower.map Atom.js) ++ ";\n}\n"

end SourceDiv

def main : IO Unit := IO.print SourceDiv.generatedJS
