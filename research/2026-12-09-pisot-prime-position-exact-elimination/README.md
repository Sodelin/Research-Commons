# Exact elimination for prime-position comparisons

Nolan Downard / Research Commons, December 9, 2026. Hand identities and executed exact arithmetic controls. This is a follow-up to the [Pisot prime-position consequence](../2026-12-09-pisot-substitution-consequences-aligned-prime-comparison/README.md); the two-letter exact identity below does not require the Best–Peres conjecture proof or its mismatch bound.

## What the check does

For two equal-length outputs, compare their **indices**, without reordering prime positions. For a single-symbol count only mismatching positions that are prime can change the answer. For length-\(\ell\) factors, only the prime start indices whose windows touch a mismatch can matter. If \(D\) is the set of differing indices, it is enough to inspect starts in
\[
\mathbb P\ \cap\! \bigcup_{d\in D} [d-\ell+1,d],
\]
clipped to valid starts. Crossing off all other starts is exact, even if the primes are replaced by another query set. If the candidate set is empty, the two counts agree exactly; otherwise compute the local differences there. This is a comparison of counts, not a way to enumerate primes or infer either individual count.

A depth-two Fibonacci example is `abaab` versus `ababa`. At indices \(0,1,2\) they agree and only \(3,4\) differ. Of those latter positions only 3 is prime.

## Exact stronger case: all two-letter unit companions

Put \(\sigma_a(A)=A^aB,\ \sigma_a(B)=A\) for an integer \(a\ge1\). Then
\(\sigma_a(AB)=A^a BA\) and \(\sigma_a(BA)=A^a AB\).
Inductively, the words \(\sigma_a^k(AB)\) and \(\sigma_a^k(BA)\) have an identical prefix and opposite final two letters, with **no other mismatch**, for every \(k\ge0\). The induction substitutes at the previous power: increase the common prefix by \(\sigma_a^k(A^a)\) and exchange the two previous tails. This includes Fibonacci but is not special to \(a=1\).

In arbitrary seed words related by one adjacent swap, the unchanged suffix begins at the same position. Thus one swap in the seed yields just two adjacent candidate disagreement indices after inflation. Under a fixed nonempty letterwise output encoding, the two letters become one block of length \(|\tau(A)|+|\tau(B)|\), so discard every start that does not touch that block. For anagrams connected by \(J\) swaps, take the union of these explicitly computable candidate intervals over the swap path; that union may include cancellations, but misses no true disagreement. Prefix lengths are computed by the substitution length recurrence, with no expansion. Consequently the absolute factor-count difference over any selection of indices is bounded by \(2J\ell\) without recoding, or \(J(\ell+|\tau(A)|+|\tau(B)|-1)\) with recoding, **independent of the number of inflation steps**. This strengthening is specific to the displayed two-letter family; general Pisot substitutions need not have only two differing letters.

## An exact prototype for other substitutions

Represent a block by its seed letter and remaining inflation depth. Cache its exact integer length. Put both words on stacks of blocks, always looking at the two fronts. Identical front blocks are skipped in one step. If unequal, expand a nonleaf (favor the longer block); when both are individual output symbols, record the mismatch. This is exact because the unread stacks always describe the remaining suffixes at one common index. It is a prototype, not a general complexity theorem: differently described blocks can be equal without being recognized at the front, and highly mismatched inputs may still require many operations. Once a difference list exists, the relevant short prime windows can be merged and checked with an ordinary primality test or sieve.

Executed outputs: brute expansion of 108 small cases (two rules, three anagram pairs, depths 0–8, with and without output recoding) matched the prototype exactly. The Fibonacci depth-40 example of length 433,494,437 took 266 loop steps and returned only indices 433,494,435 and 433,494,436; both are composite. Depth 60 took 396 steps for 6,557,470,319,842 output positions. The depth-30 Tribonacci transposition, by contrast, took 444,947 steps for 181,997,601 positions and found 41,472 mismatches. Operation counts are not elapsed-time or universal asymptotic claims.

Core hosted JavaScript:

```js
function zipper(rules, output, A, B, k, cap=1000000) {
 const tab=new Map, code=(s,d)=>s+'@'+d;
 function mk(s,d){const key=code(s,d); if(tab.has(key)) return tab.get(key);
  const child=d<0?null:d===0?[...output[s]].map(t=>mk(t,-1)):[...rules[s]].map(t=>mk(t,d-1));
  const size=child?child.reduce((a,t)=>a+t.size,0n):1n, tok={s,d,size,child,key};tab.set(key,tok);return tok;}
 const aa=[...A].reverse().map(s=>mk(s,k)),bb=[...B].reverse().map(s=>mk(s,k));
 let pos=0n, steps=0,splits=0, skips=0;const diff=[];
 function split(q){const t=q.pop(); if(!t.child)throw Error('leaf');for(let i=t.child.length-1;i>=0;i--)q.push(t.child[i]);splits++}
 while(aa.length&&bb.length) {if(++steps>cap)return {cap,partial:true,steps,splits,skips,pos:String(pos),mismatches:diff.length}; const a=aa.at(-1),b=bb.at(-1);
  if(a.key===b.key){pos+=a.size;aa.pop();bb.pop();skips++;continue;}
  if(!a.child&&!b.child){diff.push([String(pos),a.s,b.s]);pos++;aa.pop();bb.pop();continue;}
  if(a.child&&(!b.child||a.size>=b.size))split(aa);else split(bb);
 }
 if(aa.length||bb.length)throw Error('unequal lengths');return {len:String(pos),steps,splits,skips,mismatches:diff.length,diff};
}
```
