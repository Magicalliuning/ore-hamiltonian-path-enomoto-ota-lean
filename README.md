# Ore's Theorem: $k = 1$ Case of the Enomoto–Ota Conjecture (Lean 4)

Unconditional pure-Mathlib Lean 4 formalization of `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one` from `google-deepmind/formal-conjectures`:

> Every finite simple graph $G$ on $n \ge 1$ vertices satisfying Ore's degree-sum condition $\sigma_2(G) \ge n$ admits a Hamiltonian path starting at any prescribed vertex.

## Proof Summary

- For $n = 1, 2$, direct case analysis yields the path partition.
- For $n \ge 3$, we prove Ore's (1960) Hamiltonian cycle theorem by strong induction on the number of missing edges $\binom{n}{2} - |E(G)|$: adding a non-edge $uw$ yields a Hamiltonian cycle in $G + uw$, which rotates to a Hamiltonian path from $u$ to $w$ in $G$; pigeonhole on the neighbor sets of $u$ and $w$ along the path finds a crossover index $i$, and reversing the suffix $[i+1, n-1]$ closes a Hamiltonian cycle in $G$.
- Rotating the resulting Hamiltonian cycle to begin at $v(0)$ gives the desired `IsEndvertexPathPartition`.

## Verification

```bash
lake build
./scripts/verify-comparator.sh
```
