# Large Sieve Bound for Green's Open Problem 44 (Lean 4)

A standalone Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of the large sieve affirmative case of **Ben Green's Open Problem 44** (`Green44.green_44.variants.less_than_sqrt` from [`FormalConjectures/GreensOpenProblems/44.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/44.lean)):

> If $2 \le p_0 < p_1 < \dots < p_{999}$ are primes with $p_{999}^2 < N$ and we remove $\lfloor p_i / 2 \rfloor$ residue classes modulo each $p_i$ from $\{1, \dots, N\}$, then the remaining set $R$ satisfies $10 |R| \le N$.

## Proof Overview

We give a self-contained formalization of **Gallagher's (1967) elementary large sieve** specialized to prime denominators:

1. **Lower bound per prime**: For $S(t) = \sum_{n \in R} e^{2\pi i n t}$, discrete root-of-unity orthogonality mod $p_i$ and Cauchy–Schwarz on the remaining $p_i - \lfloor p_i/2 \rfloor$ residue classes yield $\sum_{a=1}^{p_i - 1} |S(a/p_i)|^2 \ge \frac{1}{2}|R|^2$, giving $500 |R|^2 \le \sum_{i, a} |S(a/p_i)|^2$.
2. **Gallagher Sobolev inequality**: The Farey fractions $a/p_i$ are $1/N$-separated inside $[1/(2N), 1 - 1/(2N)]$. Applying the fundamental theorem of calculus and AM-GM to $|S(t)|^2$ over the disjoint intervals $[a/p_i - 1/(2N), a/p_i + 1/(2N)] \subseteq [0, 1]$ and evaluating the exact $[0, 1]$ Parseval integrals for $S$ and $S'$ gives $\sum_{i,a} |S(a/p_i)|^2 \le (1 + 4\pi) N |R|$.
3. **Conclusion**: $500 |R|^2 \le (1 + 4\pi) N |R| < 50 N |R| \implies 10 |R| \le N$.

## Verification

- `lake build`
- `lake env leanchecker Solution`
- Standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound` (zero `sorry`, zero `native_decide`).

## References

- P. X. Gallagher, *The large sieve*, Mathematika **14**(1) (1967), 14–20, [doi:10.1112/S0025579300007968](https://doi.org/10.1112/S0025579300007968).
- P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. **6** (1980), 89–115, [doi:10.1016/S0167-5060(08)70697-6](https://doi.org/10.1016/S0167-5060(08)70697-6).
- B. Green, *100 Open Problems* (2024), Problem 44.

## License

Apache License 2.0. Statement adapted from `google-deepmind/formal-conjectures` (Copyright The Formal Conjectures Authors).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
