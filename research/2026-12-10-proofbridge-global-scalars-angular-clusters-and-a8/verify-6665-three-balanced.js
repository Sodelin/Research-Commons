"use strict";
function assert(x, details) { if (!x) throw Error(JSON.stringify(details)); }
function run(tiedMiddle) {
  const n = tiedMiddle ? 3 : 4, A = 0, C = 1, D = tiedMiddle ? 1 : 2, B = n - 1;
  const delta = Array(n).fill(0);
  delta[A]++; delta[B]++; delta[C]--; delta[D]--;
  const P = [];
  for (let h = 1; h < n; h++) for (let a = 0; a < h; a++) for (let b = a; b < h; b++) {
    const v = Array(n).fill(0);
    v[a]++; v[b]++; v[h]--;
    P.push({ a, b, h, v });
  }
  const out = [0, 0, 0]; // signed-count compatible, rank-one accepted, rank-two impossible-mass
  for (const p of P) for (const q of P) for (const r of P) for (const s of P) {
    const row = [p, q, r, s];
    const d = p.v.map((v, i) => v + s.v[i] - q.v[i] - r.v[i]);
    if (![1, -1].some(e => d.every((v, i) => v === e * delta[i]))) continue;
    out[0]++;
    // Write the four intercepts c+[-1,-z,z,1], with 0<z<1.
    // The common factor ±1 multiplying all four signed splits is irrelevant
    // to the equation that their projected tier moment is zero.
    const E = p.v.map((v, i) => [d[i], q.v[i] - r.v[i], v - s.v[i]]);
    let chosen = null;
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      const [a,b,c] = E[i], [f,g,h] = E[j], det = a*g-b*f;
      if (det) chosen = [c*g-b*h, a*h-c*f, det];
    }
    if (chosen) {
      const [c,z,det] = chosen;
      if (!(z * det > 0 && Math.abs(z) < Math.abs(det))) continue;
      if (!E.every(([a,b,h]) => c*a+z*b===h*det)) continue;
      // Explicit strict-weight contradictions, not just duplicate roots.
      const has = (a,b,h) => row.some(t => t.a===a && t.b===b && t.h===h);
      assert(!tiedMiddle &&
        ((has(A,A,D) && has(C,C,D)) || (has(A,C,B) && has(A,A,B))), row);
      out[2]++;
    } else {
      if (E.some(([a,b,c]) => E.some(([f,g,h]) => a*h!==c*f || b*h!==c*g))) continue;
      const counts = P.map(u => row.filter(v => u===v).length).filter(Boolean).sort();
      assert(counts.length===2 && counts[0]===1 && counts[1]===3, row);
      const Q = P.filter(u => row.includes(u));
      assert([1,-1].some(e => Q[0].v.every((a,i)=>a-Q[1].v[i]===e*delta[i])), row);
      out[1]++;
    }
  }
  const expected = tiedMiddle ? [32,8,0] : [356,24,4];
  console.log(JSON.stringify({ tiedMiddle, out }));
  assert(out.every((x,i)=>x===expected[i]),out);
}
run(false);
run(true);
