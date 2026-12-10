# The other sparse quarter ray attains the rounded bound

Nolan Downard and Dot, December 10, 2026. For T={0,1,2,4,5}, z=(p0,p4,p5)=(0,-2,1), all integers m>=1 satisfy N(mz)=ceil((15m-4)/4). The [sparse fan certificate](https://github.com/Sodelin/Research-Commons/blob/10a8b9623d972e04943f2e737ce24e30d929d9c0/research/2026-12-10-proofbridge-local-error-and-sparse-fans/cycles/README.md) already verifies the global affine bound from (q,den,k)=((8,-16,-17),4,-4); at mz its numerator is 15m-4.

The attaining base words on m=1,2,3,4 are:

| m | Rows | Word |
| ---: | ---: | --- |
| 1 | 3 | 54 s 24 s 21 |
| 2 | 7 | 24 21 24 20 51 54 04 |
| 3 | 11 | 24 21 24 20 51 24 04 50 54 24 01 |
| 4 | 14 | 24 21 24 20 24 50 21 04 54 51 24 04 51 24 |

Every base visits state 17. The tight return A=24 50 21 04 54 51 24 04 51 s 24 01 adds (2,-6,4) at cost 11. The tight return B=24 20 adds (-1,-1,0) at cost two. The combined return ABB adds (0,-8,4)=4z at cost 15. Pump it at the base's first departure from state 17. Together with the lower bound this proves every m in the four residues, with no exceptions. This differs from S's quarter ray, where a linkage obstruction prevents attaining the rounded bound at every m=2 mod 4 and at the single early index 3.

The sparse sweep replay verified the four base paths and both return words' endpoints, displacements, costs, and zero-slack condition for the returns. A separate exact integer test checked literal one-cycle geometries at every m=1,...,128. The new Lean file checks the exact four prefixes and suffixes at the pump anchor, the pump increment, and a general splicing lemma for any number of repeats on the stated 30-edge subtable. It does not prove that the subtable represents the whole sweep or that the sweep represents simple geometry. The [standalone JS replay](verify-second-ray.js) regenerates all 909 edges of the T graph, checks the global dual and the used transitions, and independently verifies the geometry for 128 literal words. Running it with --emit regenerates the small subtable and its four splits in stable order.

