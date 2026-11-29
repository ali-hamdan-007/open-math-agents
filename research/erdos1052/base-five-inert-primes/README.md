# Two repeated primes in Erdős 1052

## Checked statements

Let n be unitary perfect. Let S consist exactly of the odd primes whose squares divide n, assume |S|=2, and suppose each odd prime of valuation one in n is different from 2 modulo 3.

* **RepeatedComponent.for_unitary.** For an odd prime b∈S with 3∤b, suppose f=v_b(n) is even. Every odd prime q≡2 (mod 3) dividing bᶠ+1 satisfies q∤f. Taking b=5 gives the no-overlap result for the exponent e=v₅(n).
* **RepeatedComponent.reciprocal_five.** With the same n and S, let b∈S be prime, b≠3, with even f=v_b(n). If 5 divides bᶠ+1, then 5∤f and b modulo 25 belongs to {7,18}. This implication itself forces 5∈S.

Lean 4.33.1 accepted both in Generic.lean with the axioms propext, Classical.choice and Quot.sound. The SHA-256 of the checked source is 4686676b4fb918dc512e50627e999d34e1c369d1dd20e33f2cd7a58969b16658.

The odd prime divisors of bᶠ+1 divide n. Every such prime congruent to 2 modulo 3 belongs to S and differs from b, so there is at most one, q. If f=qd, Frobenius gives q | bᵈ+1. The numerator and denominator of V=(bᶠ+1)/(bᵈ+1) are 2 modulo 12, hence V≡1 (mod 6). Lifting the exponent gives v_q(V)=1. Then V/q is odd and 2 modulo 3, so it has an inert prime factor. That factor must equal q, which contradicts v_q(V)=1. For q=5 the same uniqueness applied to (bᶠ+1)/2 gives 25 | bᶠ+1. Reducing the exponent modulo 20 gives the two claimed residues of b.

## Replay

With Lean 4.33.1 and Lake on PATH, use a formal-conjectures checkout pinned at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with its dependencies and Mathlib cache installed. Use an open-math-agents checkout containing the four ancestor reductions, for example the tree at 44777e946122b39c3918cafb7ca17e07e31057e4 in the author's fork. Place Generic.lean, replay.sh and cycle.py together, then run

```sh
bash replay.sh /path/to/formal-conjectures /path/to/open-math-agents
```

The script builds the 1052 statement, stages the four upstream ancestor modules in a temporary directory (reusing prepared modules when the source matches; set REBUILD=1 to recompile all four), and runs the proof and finite arithmetic checks. In an existing OMA-prepared formal-conjectures checkout with the imported modules already built, `lake env lean /absolute/path/to/Generic.lean` suffices. generic3.log records the successful kernel run against the prepared imports.

## What a two-way cycle would imply

The following deduction is by hand. Assume distinct odd repeated primes 5 and b, where b≡2 (mod 3), e=v₅(n) and f=v_b(n) are even, and both b | 5ᵉ+1 and 5 | bᶠ+1. The checked corollaries give b∤e, 5∤f and b≡7 or 18 (mod 25). In both residues b²≡−1 (mod 25). Because 25 | bᶠ+1, the order four of b modulo 25 gives f≡2 (mod 4).

Moreover b modulo 5 is 2 or 3, a quadratic nonresidue. Since 5≡1 (mod 4), quadratic reciprocity yields (5/b)=(b/5)=−1. Write m=ord_b(5). By Euler's criterion, both e and (b−1)/2 give −1 as an exponent of 5 modulo b. Each exponent is therefore congruent to m/2 modulo m. Their 2-adic valuations agree, giving **v₂(b−1)=1+v₂(e)**.

| Exponent class | Necessary class of b |
| --- | --- |
| e≡2 (mod 4) | 293 or 557 modulo 600 |
| e≡4 (mod 8) | 857 or 1193 modulo 1200 |
| v₂(e)=t≥18 | b≡1+2ᵗ⁺¹ (mod 2ᵗ⁺²), together with b≡2 (mod 3) and b≡7 or 18 (mod 25) |

The prime b=1493 with e=746 and f=2 satisfies the two seed divisibilities, 25 | bᶠ+1, both exponent nondivisibilities and all of the displayed class conditions. Its odd exponent part e/2=373 is prime and exceeds every low-branch forbidden divisor. It fails the independent base-5 Wieferich condition: 5¹⁴⁹²≡771882 (mod 1493²). Thus this example establishes compatibility only for the stated residue and cycle conditions. It gives neither a unitary perfect number nor a model satisfying every H1 conclusion. No cycle satisfying the Wieferich and full unitary-perfect conditions has been established here. The open uniform bounds on the binary exponent in the parent's H2–H4 also remain.

## Attribution and scope

[Billy Lubanski's PR 66348](https://github.com/lefttosolve2/open-math-agents/pull/66348) states the full H1 classification and reports a separate pinned-checker proof, including the Wieferich and finite exclusion claims. The merged reduction assumes H1 in its main theorem. The primitive-subexponent idea and original base-5 classification are credited to the author. The public reduction and PR description do not state q∤e or the reciprocal modulo-25 corollary. Generic.lean proves those consequences and uses Adam Carter's imported unitary-divisor propagation lemmas. It does not prove the complete registered H1 or the remaining exponent bounds.
