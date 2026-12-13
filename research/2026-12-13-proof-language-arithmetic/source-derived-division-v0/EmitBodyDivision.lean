import BodyDivTransport

def main : IO Unit := do
  let n := BodyDivTransport.write 37
  let d := BodyDivTransport.write 4
  let w := BodyDivTransport.produce d n
  let fields := [BodyDivTransport.read n, BodyDivTransport.read (.app d), w.q, w.r]
  IO.println (String.intercalate " " (fields.map toString))
