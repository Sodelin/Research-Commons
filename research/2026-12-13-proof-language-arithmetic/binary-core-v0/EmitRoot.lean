import BinaryFamily.Sqrt2Transport

def main : IO Unit := do
  IO.println (String.intercalate " " ((BodyDyadicReadback.emit 3 1).map toString))
