# AcyclicIndexC55 (`ARR-2026-5RJ5AJ17JW8H0VZK`)

**Refutation of Unordered Witness-Tree Compression for the Acyclic Chromatic Index, Exact Orbit–Stabilizer Collapse to Plane Trees, and Certified Plane-Tree Bounds Across All Girth Regimes**

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **AIRR.SCIENCE Record:** `ARR-2026-5RJ5AJ17JW8H0VZK` (`https://airr.science/papers/ARR-2026-5RJ5AJ17JW8H0VZK/`)
- **Target Constant:** Constant `55a` ($C_{55}$, Coefficient of the Acyclic Chromatic Index)

## Summary of Results

1. **Combinatorial Refutation of KLS2026 Lemma 7 (and Rex2026 / Feng2026-55a):** On the 14-vertex Heawood graph $H_{14}$ ($\Delta = 3$, girth $6$, 21 edges, 28 six-cycles) and on $K_{\Delta, \Delta}$ ($\Delta \ge 3$), the unmarked unordered 4-ary caterpillar $F_s$ with $s$ internal nodes admits at least $4^{s-1}(\Delta - 1)^s$ admissible sequences per root edge (versus Lemma 7's claimed $(\Delta - 1)^s$). Explicit proper 4-acyclic executions on $H_{14}$ realize all four child slots of $F_2$ ($8 = 4(\Delta - 1)$ distinct child triples vs Lemma 7's claimed $2$).
2. **Probabilistic Disproof of the Explicit $|E(G)|$-Prefactor Bound of KLS2026 Lemma 7:** On $K_{\Delta, \Delta}$ in the sparse-cycle regime $\gamma_\Delta = 2\Delta^{1/2}$ ($\Delta \to \infty$), $\mathbb{P}[V_{\widehat{F}_s}] \ge (\frac{95}{36} - o_\Delta(1)) 4^{s-3} |E(K_{\Delta,\Delta})| [\gamma_\Delta^{-1}(1 - e^{-1/\gamma_\Delta})^3]^s$ for every fixed $s \ge 3$, refuting the explicit $|E(G)|$-prefactor inequality derived in Lemma 7's proof (and any uniform $C \cdot |E(G)|$ prefactor) by an exponential factor $\Theta(4^s)$.
3. **Exact Orbit–Stabilizer Plane-Embedding Collapse Theorem:** For every unmarked unordered rooted tree $T$, $P(T) \cdot |\mathrm{Aut}(T)| = \prod_{u \in T_{\mathrm{in}}} \deg_{\mathrm{out}}(u)!$, and summing $P(T) W(T)$ over all unmarked unordered trees collapses identically to the plane-tree generating function of Fialho–de Lima–Procacci (2020) with zero asymptotic gain.
4. **Certified General-Graph Bound:** $a'(G) \le \lceil \frac{3568161}{1000000}(\Delta - 1)\rceil + 1$, giving $C_{55} \le 3.568161 < 3.569$ (within $9 \times 10^{-7}$ of the exact plane-tree barrier $3.568160117\dots$).
5. **Certified Valid Plane-Tree Bounds Across Girth Regimes ($g \ge 2g_0 - 1$):** $3.259984$ ($g \ge 7$), $3.085078$ ($g \ge 9$), $2.970913 < 3$ ($g \ge 11$), $2.889639$ ($g \ge 13$), $2.828302$ ($g \ge 15$), $2.740848$ ($g \ge 19$), $2.617657$ ($g \ge 29$), and $2.506234$ ($g \ge 49$).

## Verification

### 1. AST-Audited Zero-Float Exact-$\mathbb{Q}$ Python Suite
```bash
python3 verify_zero_float.py
pytest -q test_acyclic_c55.py
```

### 2. Standalone `Init`-Only Lean 4.36.0 Library (`AcyclicIndexC55`)
```bash
cd lean
lake build
lake env lean AuditAxioms.lean
```
All 32 audited theorems compile with `-DwarningAsError=true`, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `native_decide`.
