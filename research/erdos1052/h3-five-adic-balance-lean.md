# Exact 5-adic balance for Erdős 1052 H3

For the step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3`, write $e_q=v_q(n)$ and let $T$ be the prime divisors of $n$ other than 2 and 5. If $n$ is unitary perfect, $5\mid n$ and $a=v_2(n)$ is a positive multiple of 8, then

$$
e_5=\sum_{q\in T}v_5(1+q^{e_q}).
$$

Apply $v_5$ to the unitary-perfect equation $2n=\prod_{q\mid n}(1+q^{e_q})$, with the product over primes. The omitted factors $1+2^a$ and $1+5^{e_5}$ are congruent to 2 and 1 modulo 5, respectively. In the target, $5^2\mid n$ gives $e_5\ge2$. Also $e_5$ is even because $3\nmid n$ and an odd $e_5$ would give $3\mid1+5^{e_5}\mid2n$.

| Divisibility | Necessary and sufficient condition for $q\in T$ |
| --- | --- |
| $5\mid1+q^{e_q}$ | Either $q\equiv4\pmod{5}$ and $e_q$ is odd, or $q\equiv2,3\pmod{5}$ and $e_q\equiv2\pmod{4}$. |
| $25\mid1+q^{e_q}$ | The first row holds and either $5\mid e_q$ or $q\bmod25\in\{7,18,24\}$. |

Euler's theorem reduces the first row to exponents modulo 4 and the second to exponents modulo 20. Lean checks the resulting finite tables. When no individual component contains 25, each term of the sum is 0 or 1, so exactly $e_5$ distinct primes supply 5. When a component contains 25, other primes may also supply 5. The uniform upper bound on $a$ remains open in this argument.

The source proves the exact sum, both rows of the table, and the general fact that a prime square dividing a product divides one factor or has its prime dividing two distinct factors. The evenness and exact count above then follow as indicated. [Lean source](Erdos1052H3FiveAdicBalance.lean)

## Reproduction

Use a Formal Conjectures checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Lean 4.33.1 and Mathlib cache. Run the following Bash commands from the root of this research fork with `OMA_FC` set to that checkout.

~~~bash
research_root=$(pwd -P)
cd "$OMA_FC"
mkdir -p OMAReductions
for step in R1 R1.H2.R1; do
  stem="Erdos1052.erdos_1052.$step"
  source_file="$research_root/reductions/$stem.lean"
  module_file="OMAReductions/R_${stem//./_}.lean"
  cmp -s "$source_file" "$module_file" || cp "$source_file" "$module_file"
done
if ! grep -q 'name = "OMAReductions"' lakefile.toml; then
  printf '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n' >> lakefile.toml
fi
lake build OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1
lake env lean "$research_root/research/erdos1052/Erdos1052H3FiveAdicBalance.lean"
~~~

The reproduction above exited with status 0. Lean issued a module-docstring style warning for the research file and reported the following axioms.

~~~text
'Erdos1052FiveSources.square_dvd_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052FiveSources.five_dvd_component_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052FiveSources.twentyfive_dvd_component_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052FiveSources.five_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~
