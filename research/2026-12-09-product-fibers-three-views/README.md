# One factor-pair relation, three views of the signed gap

Research Commons, December 9, 2026. Derived from Nolan's proposal to treat residues, square bands and the factor-defect count as views of one set. Elementary hand derivation and finite cross-check; no claim of novelty, Lean verification, or asymptotic sign.

Fix nonzero integer h and count pairs n,n+h with both entries greater than one. For two composites label the ordered factorizations n=pq, n+h=rs by their unique *least positive prime divisors* p,r; this forces q>=p and s>=r but alone does not ensure they are least. On the double-semiprime part, imposing q,s prime and q>=p, s>=r does ensure the labeling, including squares. There is no coprimality assumption for general h. The shared relation is rs-pq=h.

Fix p,r and let g=gcd(p,r). No solutions exist if g does not divide h. Otherwise find q0 in [0,r/g) solving (p/g)q0= -h/g modulo r/g, and put s0=(p q0+h)/r. The lattice of solutions is q=q0+(r/g)t and s=s0+(p/g)t for integer t. Consequently n runs in one residue class mod pr/g. Bounds n in a fixed interval and q>=p, s>=r intersect to a single exact integer interval of t. Bounds on q-p and s-r impose further linear inequalities on the same t. Replacing p,r by prime powers gives the same congruence law for incidence counting, though those markers do not uniquely label products.

These are the three views:
- Residues describe which t are allowed by divisibility, and how cofactor divisibility at additional primes further splits the progression.
- Near-square bands use pq=((p+q)/2)^2-((q-p)/2)^2 for odd factors. Factor gaps q-p, s-r are affine functions on exactly the same progression. In particular for h=2, a common square center is impossible because two integer squares cannot differ by 2.
- Factor defects mark the same points by Omega(pqrs)-2, counting multiplicity. In a sieve where each arm has at most two factors, the only negative points of the score 3-Omega(pqrs) are those with two semiprimes, exactly the points labeled by the ordered prime cofactors above. Other quadrants must still be counted to prove positivity. See [factor-defect certificate](https://github.com/Sodelin/Research-Commons/blob/804bb84677d2677e459ca92f5951152bb0a1b4d9/research/2026-12-09-whole-product-factor-defect-certificates/README.md).

Example: for h=2, p=5 and r=7, q=1+7t and s=1+5t. At t=6 both cofactors are prime: n=215 and n+2=217. The exact rule lets us restrict where to look; it does not ensure the cofactors are jointly prime. In particular no single progression estimate for primes supplies the joint count.

## Independent finite cross-check

On n in [50000,100000] with all factors of n and n+2 greater than 46, direct least-prime-factor classification gave 180 double-semiprime centers. The fiber enumeration below gave exactly the same set. It found 2,024 nonempty ordered p,r fibers admitting 6,143 total t values before imposing prime cofactors. This cross-check is not a speed comparison or evidence of a positive asymptotic sign.

```js
const lo=50000,hi=100000,z=46,h=2;
const a=new Uint32Array(hi+h+1);
for(let p=2;p<a.length;p++) if(!a[p])
  for(let j=p;j<a.length;j+=p) if(!a[j]) a[j]=p;
const is=x=>x>=2&&a[x]===x;
const ps=[];
for(let p=z+1;p*p<=hi+h;p++) if(is(p)) ps.push(p);
const direct=new Set(),fib=new Set(); let cand=0,nonempty=0;
for(let n=lo;n<=hi;n++){
  const p=a[n],r=a[n+h];
  if(p>z&&r>z&&p<n&&r<n+h&&is(n/p)&&is((n+h)/r)) direct.add(n);
}
for(const p of ps) for(const r of ps){
  if(p===r) continue;
  let q0=0; while((p*q0+h)%r!==0) q0++;
  const s0=(p*q0+h)/r;
  const l=Math.max(Math.ceil((p-q0)/r),Math.ceil((r-s0)/p),Math.ceil((lo-p*q0)/(p*r)));
  const u=Math.floor((hi-p*q0)/(p*r));
  if(u>=l) nonempty++;
  for(let t=l;t<=u;t++){
    cand++;
    const q=q0+r*t,s=s0+p*t,n=p*q;
    if(is(q)&&is(s)){
      if(fib.has(n)) throw Error("duplicate");
      fib.add(n);
    }
  }
}
if(direct.size!==fib.size || [...direct].some(n=>!fib.has(n))) throw Error("mismatch");
console.log(direct.size,fib.size,nonempty,cand);
```
