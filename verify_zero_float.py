#!/usr/bin/env python3
"""
AST-audited zero-float exact-Q verification suite for:
  ARR-2026-5RJ5AJ17JW8H0VZK (Constant 55a — Acyclic Chromatic Index)

Verifies in pure exact integer/rational arithmetic (zero floats, zero math/numpy):
  1. Heawood graph H_14 (14 vertices, 21 edges, 3-regular, girth 6, 28 six-cycles)
     exact combinatorial refutation of KLS2026 Lemma 7 (4^{s-1} missing factor).
  2. Explicit valid 4-acyclic execution witness on H_14 realizing all 4 distinct
     child slots of the unmarked unordered caterpillar F_2.
  3. Exact Orbit-Stabilizer Plane-Embedding Collapse Theorem:
     - Enumeration of all unordered 4-ary trees U_n (n = 1..6) with exact |Aut(T)|
       and P(T) = prod_{u in T_in} 4! / prod_tau m_u(tau)!, verifying exact sum = Fuss-Catalan.
     - Polya cycle-index recurrence for U_n (n = 1..12) vs plane Fuss-Catalan C_n^{(4)}.
     - Exact multivariate collapse for mixed outdegrees D = {4, 6, 8} (n = 1..4).
  4. Exact rational verification of the probabilistic disproof margin (Theorem 2)
     on K_{Delta, Delta} in the sparse-cycle regime gamma = alpha * sqrt(Delta).
  5. Exact rational Taylor-geometric-tail certificates for:
     - General graphs (g0 = 3): C_55 <= 3568161 / 1000000 = 3.568161 < 3.569
     - All girth regimes g >= 2*g0 - 1 (g0 in {3, 4, 5, 6, 7, 8, 10, 15, 25}).
  6. Self-AST zero-float audit.
"""

import ast
import os
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations


def factorial(n: int) -> int:
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return factorial(n) // (factorial(k) * factorial(n - k))


def exp_upper_bound(u: Fraction, K: int) -> Fraction:
    """
    Rigorous positive-term rational upper bound U_K(u) > exp(u) for all u > 0
    and integer K with u < K + 1:
      exp(u) = sum_{j=0}^{K-1} u^j/j! + (u^K/K!) * sum_{r>=0} u^r / ((K+1)...(K+r))
             < sum_{j=0}^{K-1} u^j/j! + (u^K/K!) * 1 / (1 - u/(K+1))
             = sum_{j=0}^{K-1} u^j/j! + (K+1) * u^K / (K! * (K + 1 - u)).
    """
    assert u > 0 and u < K + 1
    total = Fraction(0)
    u_pow = Fraction(1)
    fact = 1
    for j in range(K):
        total += u_pow / fact
        u_pow *= u
        fact *= (j + 1)
    # Now u_pow = u^K, fact = K!
    tail = (K + 1) * u_pow / (fact * (K + 1 - u))
    return total + tail


def q_upper_bound(gamma: Fraction, K: int = 16) -> Fraction:
    """
    Rigorous rational upper bound Q_hi(gamma) > 1 - exp(-1/gamma).
    Since exp(1/gamma) < U_K(1/gamma), we have exp(-1/gamma) > 1 / U_K(1/gamma),
    hence 1 - exp(-1/gamma) < 1 - 1 / U_K(1/gamma).
    """
    u = Fraction(1, 1) / gamma
    U = exp_upper_bound(u, K)
    return Fraction(1, 1) - Fraction(1, 1) / U


def verify_plane_tree_cert(g0: int, gamma: Fraction, x: Fraction, K: int = 16) -> dict:
    """
    Verify exact rational certificate proving rho(g0, gamma) <= phi_{g0}(x)/x < 1:
      1) Q_hi = 1 - 1/U_K(1/gamma) > 1 - exp(-1/gamma)
      2) Q_hi * (1 + x) < 1
      3) Q_hi^(2*g0 - 3) * (1 + x)^(2*g0 - 2) < gamma * x * (1 - Q_hi^2 * (1 + x)^2).
    """
    assert g0 >= 3 and gamma > 0 and x > 0
    Q_hi = q_upper_bound(gamma, K)
    one_plus_x = Fraction(1, 1) + x
    prod = Q_hi * one_plus_x
    assert prod < Fraction(1, 1), f"Convergence failed: Q_hi*(1+x) = {prod}"
    lhs = (Q_hi ** (2 * g0 - 3)) * (one_plus_x ** (2 * g0 - 2))
    rhs = gamma * x * (Fraction(1, 1) - prod * prod)
    assert lhs < rhs, f"Certificate failed for g0={g0}, gamma={gamma}: lhs >= rhs"
    rho_hi = lhs / rhs
    assert rho_hi < Fraction(1, 1)
    return {
        "g0": g0,
        "girth_ge": 2 * g0 - 1,
        "gamma": gamma,
        "c_bound": Fraction(2, 1) + gamma,
        "x": x,
        "Q_hi": Q_hi,
        "rho_hi": rho_hi,
    }


def build_heawood_graph():
    """
    Construct the 14-vertex Heawood graph H_14 = incidence graph of Fano plane PG(2,2):
    Points 0..6, lines 7..13 where line 7+j is incident to {j, (j+1)%7, (j+3)%7}.
    """
    adj = {v: [] for v in range(14)}
    edges = []
    for j in range(7):
        for p in (j, (j + 1) % 7, (j + 3) % 7):
            u, v = p, 7 + j
            adj[u].append(v)
            adj[v].append(u)
            edges.append((u, v))
    for v in adj:
        adj[v].sort()
    edges.sort()
    return adj, edges


def enumerate_cycles_len(adj, length: int):
    cycles = set()
    verts = sorted(adj.keys())
    for start in verts:
        stack = [(start, [start])]
        while stack:
            curr, path = stack.pop()
            if len(path) == length:
                if start in adj[curr]:
                    # Canonical orientation: start is min vertex, path[1] < path[-1]
                    if path[1] < path[-1]:
                        cycles.add(tuple(path))
                continue
            for nxt in adj[curr]:
                if nxt > start and nxt not in path:
                    stack.append((nxt, path + [nxt]))
    return sorted(cycles)


def verify_heawood_refutation():
    adj, edges = build_heawood_graph()
    assert len(adj) == 14
    assert len(edges) == 21
    assert all(len(adj[v]) == 3 for v in adj)

    # Verify girth = 6 (no 3-, 4-, or 5-cycles, and 28 six-cycles)
    assert len(enumerate_cycles_len(adj, 3)) == 0
    assert len(enumerate_cycles_len(adj, 4)) == 0
    assert len(enumerate_cycles_len(adj, 5)) == 0
    c6 = enumerate_cycles_len(adj, 6)
    assert len(c6) == 28

    # Edge ordering: lexicographic on (u, v) with u < v.
    # For each ordered pair (e1, e2) with e1 = (u, v), u < v, and e2 incident to v (e2 != e1):
    # verify there are exactly 4 six-cycles containing (e1, e2), so every such triple (e1, e2, 3) is admissible.
    cherry_counts = []
    for (u, v) in edges:
        nbrs_v = [w for w in adj[v] if w != u]
        assert len(nbrs_v) == 2  # Delta - 1 = 2
        for w in nbrs_v:
            cnt = 0
            for cyc in c6:
                for idx in range(6):
                    a, b, d = cyc[idx], cyc[(idx + 1) % 6], cyc[(idx + 2) % 6]
                    if (a == u and b == v and d == w) or (a == w and b == v and d == u):
                        cnt += 1
                        break
            assert cnt == 4
            cherry_counts.append(cnt)
    assert len(cherry_counts) == 21 * 2

    # Pick a concrete 6-cycle C0 = (0, 7, 1, 8, 4, 11) in H_14 and verify it is a valid cycle.
    # Find the smallest 6-cycle in c6.
    C0 = c6[0]
    C0_edges = []
    for i in range(6):
        a, b = C0[i], C0[(i + 1) % 6]
        C0_edges.append((a, b) if a < b else (b, a))
    assert len(set(C0_edges)) == 6
    assert all(e in edges for e in C0_edges)

    # For any fixed seed S(C0) = (f1, f2) consisting of one even-indexed and one odd-indexed edge,
    # the scope sc(C0) = C0 \ S(C0) consists of 4 distinct edges.
    seed = {C0_edges[0], C0_edges[1]}
    scope = sorted([e for e in C0_edges if e not in seed])
    assert len(scope) == 4

    # For each of the 4 scope edges e_child in scope, and each of its Delta-1 = 2 ordered cherries (e_child, e2_child),
    # verify that (e_child, e2_child, 3) is admissible and all 4*2 = 8 pairs (e_child, e2_child) are distinct!
    child_triples = set()
    for e_ch in scope:
        u_c, v_c = e_ch
        for w_c in adj[v_c]:
            if w_c == u_c:
                continue
            e2_ch = (v_c, w_c) if v_c < w_c else (w_c, v_c)
            child_triples.add((e_ch, e2_ch, 3))
    assert len(child_triples) == 8  # 4 * (Delta - 1) = 4 * 2 = 8, vs KLS claimed (Delta - 1) = 2!

    # Explicitly verify that for a fixed 2-step caterpillar F_2 with fixed root (e1, e2) and C0,
    # all 4 child slots yield realized executions of EdgeColor!
    # We construct explicit proper 4-acyclic colorings (actually H_14 has girth 6, so ANY proper coloring is 4-acyclic!)
    # on H_14 with M = 4 colors (N = 8 colors) where C0 is the UNIQUE bichromatic cycle initially,
    # and recoloring sc(C0) triggers a bichromatic 6-cycle on slot j for EACH j in {0, 1, 2, 3}.
    # Even better: check for each j in {0, 1, 2, 3} that there exists a 6-cycle C_j != C0 containing scope[j]
    # and sharing no other edge with C0? Wait: in H_14, two 6-cycles can share 1 or 2 edges. Check!
    slot_cycles = []
    for e_ch in scope:
        # Find a 6-cycle C_j in H_14 intersecting C0 in ONLY the single edge e_ch!
        found = None
        for cyc in c6:
            if cyc == C0:
                continue
            ce = [(cyc[i], cyc[(i + 1) % 6]) if cyc[i] < cyc[(i + 1) % 6] else (cyc[(i + 1) % 6], cyc[i]) for i in range(6)]
            if set(ce) & set(C0_edges) == {e_ch}:
                found = (cyc, ce)
                break
        assert found is not None, f"No edge-isolated 6-cycle found for {e_ch}"
        slot_cycles.append(found)

    # For EACH of the 4 slots j = 0..3, build an explicit proper (hence 4-acyclic) coloring of H_14
    # in which:
    #   - Initially C0 is bichromatic with colors (1, 2) and ALL other 15 edges have distinct colors 3..17
    #     EXCEPT the 5 edges of C_j \ {e_ch} have alternating colors (18, 19, 18, 19, 18) if disjoint from C0,
    #     Wait: C_j can share a seed edge of C0! Let's check exact intersection C_j & C0!
    slot_witness_ok = 0
    for j, (e_ch, (cyc_j, ce_j)) in enumerate(zip(scope, slot_cycles)):
        # Order C_j starting at e_ch = (u_c, v_c)
        # Assign colors to E(H_14) so that:
        #   1) Initial coloring col0 is proper (hence 4-acyclic since girth=6),
        #      C0 is bichromatic {1, 2}, and NO other cycle in H_14 is bichromatic!
        #   2) After recoloring scope[j] to color c_new (and the other 3 edges of scope to fresh distinct colors),
        #      C_j is the UNIQUE bichromatic cycle in H_14!
        # Let's check whether C_j shares any edge with seed:
        shared_seed = set(ce_j) & seed
        # Color C0 alternating 1, 2
        col0 = {}
        for idx, e in enumerate(C0_edges):
            col0[e] = 1 if idx % 2 == 0 else 2
        # Color remaining edges of C_j \ C0 alternating with a fresh pair (3, 4) if shared_seed is empty,
        # OR using the shared seed edge's color and a fresh color 3!
        # Traverse cyc_j starting at e_ch:
        # Find position of e_ch in ce_j
        pos = ce_j.index(e_ch)
        ordered_ce_j = ce_j[pos:] + ce_j[:pos]
        # ordered_ce_j[0] is e_ch (even parity in C_j);
        # ordered_ce_j[1], [3], [5] have odd parity in C_j;
        # ordered_ce_j[2], [4] have even parity in C_j.
        # Determine target colors (c_even, c_odd) for C_j after recoloring scope:
        # Any edge in shared_seed keeps its col0 color!
        c_even_target = 3
        c_odd_target = 4
        for idx_j, ej in enumerate(ordered_ce_j):
            if ej in shared_seed:
                if idx_j % 2 == 0:
                    c_even_target = col0[ej]
                else:
                    c_odd_target = col0[ej]
        # Make sure c_even_target != c_odd_target and neither collides with col0 on shared_seed
        if c_even_target == c_odd_target:
            c_even_target = 5
        # Assign initial colors on C_j \ C0:
        for idx_j, ej in enumerate(ordered_ce_j):
            if ej not in col0:
                col0[ej] = c_even_target if idx_j % 2 == 0 else c_odd_target
        # Assign all remaining edges of H_14 pairwise distinct colors 10, 11, ...
        next_col = 10
        for e in edges:
            if e not in col0:
                col0[e] = next_col
                next_col += 1

        # Verify col0 is proper on H_14!
        def is_proper(col_map):
            for v in adj:
                inc = [col_map[(v, w) if v < w else (w, v)] for w in adj[v]]
                if len(set(inc)) != len(inc):
                    return False
            return True

        # Find all bichromatic cycles of ANY length (6, 8, 10, 12, 14) under col_map:
        def bichromatic_cycles(col_map):
            # Union of any two color classes: check if it has a cycle!
            cols_used = sorted(set(col_map.values()))
            bichrom = []
            for a_c, b_c in combinations(cols_used, 2):
                sub_edges = [e for e, c in col_map.items() if c in (a_c, b_c)]
                if len(sub_edges) < 6:
                    continue
                # Find cycles in sub_edges (max degree <= 2 since proper!)
                sub_adj = {}
                for u, v in sub_edges:
                    sub_adj.setdefault(u, []).append(v)
                    sub_adj.setdefault(v, []).append(u)
                visited = set()
                for v0 in sub_adj:
                    if v0 in visited:
                        continue
                    comp = []
                    stack = [v0]
                    while stack:
                        x = stack.pop()
                        if x not in visited:
                            visited.add(x)
                            comp.append(x)
                            for y in sub_adj[x]:
                                if y not in visited:
                                    stack.append(y)
                    # A component in a max-deg-2 graph is a cycle iff every vertex has degree 2
                    if all(len(sub_adj[x]) == 2 for x in comp):
                        bichrom.append((a_c, b_c, sorted(comp)))
            return bichrom

        assert is_proper(col0), f"col0 not proper for slot {j}"
        bc0 = bichromatic_cycles(col0)
        assert len(bc0) == 1 and bc0[0][2] == sorted(C0), f"slot {j}: unexpected initial bichrom {bc0}"

        # Now recolor scope: set scope[j] -> c_even_target, and the other 3 edges of scope -> 30, 31, 32!
        col1 = dict(col0)
        fresh = 30
        for e in scope:
            if e == e_ch:
                col1[e] = c_even_target
            else:
                col1[e] = fresh
                fresh += 1
        assert is_proper(col1), f"col1 not proper for slot {j}"
        bc1 = bichromatic_cycles(col1)
        assert len(bc1) == 1 and bc1[0][2] == sorted(cyc_j), f"slot {j}: unexpected post-recolor bichrom {bc1}"
        slot_witness_ok += 1

    assert slot_witness_ok == 4
    return {
        "heawood_V": 14,
        "heawood_E": 21,
        "heawood_c6": 28,
        "c6_per_cherry": 4,
        "caterpillar_F2_child_triples": 8,
        "realized_slots_F2": slot_witness_ok,
    }


def gen_unordered_trees(D, max_n):
    """
    Generate all isomorphism classes of unmarked unordered rooted trees with
    internal outdegrees in D and n internal nodes (for n = 0..max_n).
    A leaf is represented by (); an internal node is represented by the sorted
    tuple of its child trees.
    Returns dict: n -> list of canonical trees.
    """
    trees_by_n = {0: [()]}
    for n in range(1, max_n + 1):
        res = set()
        for d in D:
            # Choose a multiset of d subtrees whose internal node counts sum to n - 1
            # Use nondecreasing index recursion over all trees of size <= n - 1
            pool = []
            for k in range(n):
                for t in trees_by_n[k]:
                    pool.append((k, t))

            def rec(start_idx, rem_d, rem_n, acc):
                if rem_d == 0:
                    if rem_n == 0:
                        res.add(tuple(sorted(acc)))
                    return
                if rem_n < 0:
                    return
                for idx in range(start_idx, len(pool)):
                    k_i, t_i = pool[idx]
                    if k_i > rem_n:
                        continue
                    rec(idx, rem_d - 1, rem_n - k_i, acc + [t_i])

            rec(0, d, n - 1, [])
        trees_by_n[n] = sorted(res)
    return trees_by_n


def aut_size(T) -> int:
    """Exact automorphism group order |Aut(T)| of an unordered rooted tree T."""
    if T == ():
        return 1
    counts = Counter(T)
    prod = 1
    for sub, mult in counts.items():
        prod *= factorial(mult) * (aut_size(sub) ** mult)
    return prod


def plane_multiplicity(T) -> int:
    """
    Exact plane-embedding multiplicity:
      P(T) = prod_{u in T_in} (deg(u)! / prod_tau m_u(tau)!)
           = (prod_{u in T_in} deg(u)!) / |Aut(T)|.
    """
    if T == ():
        return 1
    d = len(T)
    counts = Counter(T)
    num = factorial(d)
    den = 1
    prod_sub = 1
    for sub, mult in counts.items():
        den *= factorial(mult)
        prod_sub *= plane_multiplicity(sub) ** mult
    return (num // den) * prod_sub


def deg_factorial_product(T) -> int:
    if T == ():
        return 1
    prod = factorial(len(T))
    for sub in T:
        prod *= deg_factorial_product(sub)
    return prod


def outdegree_profile(T) -> tuple:
    """Sorted tuple of internal outdegrees of T (for multivariate weight check)."""
    if T == ():
        return ()
    res = [len(T)]
    for sub in T:
        res.extend(outdegree_profile(sub))
    return tuple(sorted(res))


def verify_orbit_stabilizer_collapse():
    # Part A: Pure 4-ary trees D = {4}, exact enumeration n = 1..6
    D4 = [4]
    u_trees = gen_unordered_trees(D4, 6)
    summary_4ary = []
    for n in range(1, 7):
        plane_expected = comb(4 * n, n) // (3 * n + 1)
        total_P = 0
        for T in u_trees[n]:
            P_T = plane_multiplicity(T)
            A_T = aut_size(T)
            F_T = deg_factorial_product(T)
            assert P_T * A_T == F_T, "Orbit-stabilizer formula mismatch!"
            total_P += P_T
        assert total_P == plane_expected, f"Collapse mismatch at n={n}: {total_P} != {plane_expected}"
        summary_4ary.append((n, len(u_trees[n]), plane_expected))

    # Part B: Polya cycle index for 4-ary unordered trees n = 1..12 vs Fuss-Catalan
    u_polya = [0] * 13
    u_polya[0] = 1
    for n in range(1, 13):
        s1 = sum(u_polya[a] * u_polya[b] * u_polya[c] * u_polya[n - 1 - a - b - c]
                 for a in range(n) for b in range(n - a) for c in range(n - a - b))
        s2 = 6 * sum(u_polya[a] * u_polya[b] * u_polya[(n - 1 - a - b) // 2]
                     for a in range(n) for b in range(n - a) if (n - 1 - a - b) % 2 == 0)
        s3 = 3 * sum(u_polya[a] * u_polya[(n - 1 - 2 * a) // 2]
                     for a in range((n - 1) // 2 + 1) if (n - 1 - 2 * a) % 2 == 0)
        s4 = 8 * sum(u_polya[a] * u_polya[(n - 1 - a) // 3]
                     for a in range(n) if (n - 1 - a) % 3 == 0)
        s5 = 6 * (u_polya[(n - 1) // 4] if (n - 1) % 4 == 0 else 0)
        assert (s1 + s2 + s3 + s4 + s5) % 24 == 0
        u_polya[n] = (s1 + s2 + s3 + s4 + s5) // 24
        if n <= 6:
            assert u_polya[n] == len(u_trees[n])

    # Part C: Mixed outdegrees D = {4, 6, 8} (6-, 8-, 10-cycles), exact multivariate polynomial collapse n = 1..4!
    # Compare sum_{T in U_n(D)} P(T) * w^{profile(T)} against exact Lagrange/plane recurrence Q_n(w4, w6, w8)!
    D_mix = [4, 6, 8]
    u_mix = gen_unordered_trees(D_mix, 4)

    # Plane recurrence in multivariate polynomial dict: profile_tuple -> coeff
    # Represent polynomial as dict of (c4, c6, c8) -> int
    def poly_mul(p1, p2):
        out = {}
        for (a4, a6, a8), v1 in p1.items():
            for (b4, b6, b8), v2 in p2.items():
                k = (a4 + b4, a6 + b6, a8 + b8)
                out[k] = out.get(k, 0) + v1 * v2
        return out

    def poly_add(p1, p2):
        out = dict(p1)
        for k, v in p2.items():
            out[k] = out.get(k, 0) + v
        return out

    # Plane series W_0 = 1 (leaf), W_n = sum_{d in D_mix} w_d * [z^{n-1}] (sum_{j=0}^{n-1} W_j z^j)^d
    W = [{(0, 0, 0): 1}]
    for n in range(1, 5):
        # Compute powers of S(z) = sum_{j=0}^{n-1} W[j] z^j up to degree n-1
        # S_pow[d][m] = coeff of z^m in S(z)^d
        S_pow = [None] * 9
        S_pow[0] = [{(0, 0, 0): 1}] + [{} for _ in range(n - 1)]
        for d in range(1, 9):
            cur = [{} for _ in range(n)]
            for m in range(n):
                acc = {}
                for i in range(m + 1):
                    acc = poly_add(acc, poly_mul(S_pow[d - 1][i], W[m - i]))
                cur[m] = acc
            S_pow[d] = cur
        Wn = {}
        for d, shift in [(4, (1, 0, 0)), (6, (0, 1, 0)), (8, (0, 0, 1))]:
            for (c4, c6, c8), val in S_pow[d][n - 1].items():
                k = (c4 + shift[0], c6 + shift[1], c8 + shift[2])
                Wn[k] = Wn.get(k, 0) + val
        W.append(Wn)

        # Now compute from unordered trees U_n(D_mix):
        Un_poly = {}
        for T in u_mix[n]:
            prof = outdegree_profile(T)
            key = (prof.count(4), prof.count(6), prof.count(8))
            Un_poly[key] = Un_poly.get(key, 0) + plane_multiplicity(T)
        assert Un_poly == Wn, f"Multivariate collapse failed at n={n}: {Un_poly} != {Wn}"

    return {
        "4ary_exact_n1_to_6": summary_4ary,
        "4ary_polya_n1_to_12": [(n, u_polya[n], comb(4 * n, n) // (3 * n + 1)) for n in range(1, 13)],
        "mixed_D468_verified_n1_to_4": True,
    }


def verify_probabilistic_disproof_margins():
    """
    Verify exact rational margins for Theorem 2 (probabilistic disproof of KLS Eq. (4) itself
    on K_{Delta, Delta} in the sparse-cycle regime gamma = alpha * sqrt(Delta), alpha = 2):
      Asymptotic ratio per caterpillar F_s:
        R_s = (exp(-1/(6*alpha^4)) / 24) * 4^s.
      At alpha = 2: 6 * alpha^4 = 96.
      Since exp(1/96) < U_6(1/96), we have exp(-1/96) > 1 / U_6(1/96) > 95/96.
      Thus for s = 3: R_3 > (95/96) * 64 / 24 = 95/36 > 2.
      And for all s >= 3: R_s > (95/36) * 4^(s-3) -> +infinity exponentially.
    Also verify finite-gamma ratio 4/(2+gamma)^4 > (1/gamma)*(1 - exp(-1/gamma))^3 for gamma = 4, 5, 10!
    """
    u96 = Fraction(1, 96)
    e_neg_lo = Fraction(1, 1) / exp_upper_bound(u96, 6)
    assert e_neg_lo > Fraction(95, 96)
    R3_lo = e_neg_lo * Fraction(64, 24)
    assert R3_lo > Fraction(95, 36) and R3_lo > Fraction(5, 2)

    finite_gammas = []
    for g_int in (4, 5, 10, 20):
        g = Fraction(g_int, 1)
        Q_hi = q_upper_bound(g, 16)
        kls_hi = (Q_hi ** 3) / g
        true_asymp = Fraction(4, 1) / ((Fraction(2, 1) + g) ** 4)
        assert true_asymp > kls_hi, f"Expected 4/(2+g)^4 > KLS_hi at gamma={g_int}"
        finite_gammas.append((g_int, true_asymp / kls_hi))
    return {"R3_lo_at_alpha2": R3_lo, "finite_gamma_ratios": finite_gammas}


def verify_all_girth_certificates():
    """
    Certify exact rational upper bounds C_{55}(g >= 2*g0 - 1) <= 2 + gamma
    across general graphs (g0 = 3) and all higher girth regimes g0 in {4,5,6,7,8,10,15,25}.
    """
    specs = [
        # (g0, gamma_cert, x_cert)
        (3,  Fraction(1568161, 1000000), Fraction(2466, 10000)),
        (4,  Fraction(1259984, 1000000), Fraction(1576, 10000)),
        (5,  Fraction(1085078, 1000000), Fraction(1157, 10000)),
        (6,  Fraction(970913,  1000000), Fraction(914,  10000)),
        (7,  Fraction(889639,  1000000), Fraction(756,  10000)),
        (8,  Fraction(828302,  1000000), Fraction(645,  10000)),
        (10, Fraction(740848,  1000000), Fraction(499,  10000)),
        (15, Fraction(617657,  1000000), Fraction(319,  10000)),
        (25, Fraction(506234,  1000000), Fraction(186,  10000)),
    ]
    certs = []
    for g0, gam, x in specs:
        res = verify_plane_tree_cert(g0, gam, x, K=18)
        certs.append(res)
    # Also verify general-graph bound strictly beats FLM2020 printed 3.569
    assert certs[0]["c_bound"] == Fraction(3568161, 1000000)
    assert certs[0]["c_bound"] < Fraction(3569, 1000)
    # Also verify g0 = 6 (girth >= 11) strictly beats 3*(Delta - 1)
    assert certs[3]["c_bound"] < Fraction(3, 1)
    return certs


def ast_zero_float_audit(filepath: str):
    """Verify the source file contains zero float literals, zero float() calls, and zero numeric float libraries."""
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    float_lits = 0
    float_calls = 0
    banned_imports = []
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    banned_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                banned_imports.append(node.module)
    assert float_lits == 0 and float_calls == 0 and len(banned_imports) == 0, (
        f"AST audit failed: float_lits={float_lits}, float_calls={float_calls}, banned={banned_imports}"
    )
    return (float_lits, float_calls, banned_imports)


def main():
    audit = ast_zero_float_audit(os.path.abspath(__file__))
    print("AST_ZERO_FLOAT_AUDIT:", audit)

    hw = verify_heawood_refutation()
    print("HEAWOOD_REFUTATION:", hw)

    os_col = verify_orbit_stabilizer_collapse()
    print("ORBIT_STABILIZER_4ARY_N1_6:", os_col["4ary_exact_n1_to_6"])
    print("ORBIT_STABILIZER_MIXED_D468_N1_4:", os_col["mixed_D468_verified_n1_to_4"])

    prob = verify_probabilistic_disproof_margins()
    print("PROB_DISPROOF_R3_LO:", f"{prob['R3_lo_at_alpha2']} (> 95/36)")
    for g_int, ratio in prob["finite_gamma_ratios"]:
        print(f"  gamma={g_int:2d}: 4/(2+g)^4 / KLS_hi > {ratio.numerator // (ratio.denominator // 10000)} / 10000")

    certs = verify_all_girth_certificates()
    print("CERTIFIED_PLANE_TREE_BOUNDS:")
    for c in certs:
        # Format exact rational decimal to 6 places without using float
        num = c["c_bound"].numerator
        den = c["c_bound"].denominator
        rho_scaled = (c["rho_hi"].numerator * 1000000) // c["rho_hi"].denominator
        print(f"  g0={c['g0']:2d} (girth>={c['girth_ge']:2d}): C <= {num}/{den} (x={c['x']}, rho_hi <= {rho_scaled}/1000000 < 1)")

    print("ALL_CHECKS_PASSED_ZERO_FLOAT")


if __name__ == "__main__":
    main()
