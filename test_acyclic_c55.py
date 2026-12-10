"""Pytest suite for ARR-2026-5RJ5AJ17JW8H0VZK (Constant 55a — Acyclic Chromatic Index)."""

import os
from fractions import Fraction
import verify_zero_float as vzf


def test_ast_zero_float_audit():
    script_path = os.path.abspath(vzf.__file__)
    assert vzf.ast_zero_float_audit(script_path) == (0, 0, [])


def test_heawood_refutation_and_four_slot_witness():
    res = vzf.verify_heawood_refutation()
    assert res["heawood_V"] == 14
    assert res["heawood_E"] == 21
    assert res["heawood_c6"] == 28
    assert res["c6_per_cherry"] == 4
    assert res["caterpillar_F2_child_triples"] == 8
    assert res["realized_slots_F2"] == 4


def test_orbit_stabilizer_collapse_4ary_and_mixed():
    res = vzf.verify_orbit_stabilizer_collapse()
    assert res["4ary_exact_n1_to_6"] == [
        (1, 1, 1),
        (2, 1, 4),
        (3, 2, 22),
        (4, 4, 140),
        (5, 9, 969),
        (6, 19, 7084),
    ]
    assert res["mixed_D468_verified_n1_to_4"] is True
    # Check Polya n=9 matches 260 unordered vs 3362260 plane
    polya_map = {n: (u, p) for (n, u, p) in res["4ary_polya_n1_to_12"]}
    assert polya_map[9] == (260, 3362260)


def test_probabilistic_disproof_margins():
    res = vzf.verify_probabilistic_disproof_margins()
    assert res["R3_lo_at_alpha2"] > Fraction(95, 36)
    for g_int, ratio in res["finite_gamma_ratios"]:
        assert ratio > Fraction(1, 1)


def test_general_graph_bound_strictly_beats_flm2020_printed():
    cert = vzf.verify_plane_tree_cert(3, Fraction(1568161, 1000000), Fraction(2466, 10000), K=18)
    assert cert["c_bound"] == Fraction(3568161, 1000000)
    assert cert["c_bound"] < Fraction(3569, 1000)
    assert cert["rho_hi"] < Fraction(1, 1)


def test_all_girth_certificates_and_sub_3_at_girth_11():
    certs = vzf.verify_all_girth_certificates()
    assert len(certs) == 9
    by_g0 = {c["g0"]: c for c in certs}
    assert by_g0[4]["c_bound"] == Fraction(3259984, 1000000)
    assert by_g0[5]["c_bound"] == Fraction(3085078, 1000000)
    assert by_g0[6]["c_bound"] == Fraction(2970913, 1000000)
    assert by_g0[6]["c_bound"] < Fraction(3, 1)
    assert by_g0[25]["c_bound"] == Fraction(2506234, 1000000)


def test_caterpillar_multiplicity_exact_power_of_four():
    # Build 4-ary caterpillars F_s recursively: F_1 = ((), (), (), ()), F_{s+1} = ((), (), (), F_s)
    F = ()
    for s in range(1, 10):
        F = ((), (), (), F)
        assert vzf.plane_multiplicity(F) == 4 ** (s - 1)
        assert vzf.aut_size(F) * vzf.plane_multiplicity(F) == vzf.deg_factorial_product(F)


def test_exp_upper_bound_monotone_and_positive_margin():
    u = Fraction(1, 1)
    U12 = vzf.exp_upper_bound(u, 12)
    U16 = vzf.exp_upper_bound(u, 16)
    assert U16 < U12
    assert U16 > Fraction(2718281828, 1000000000)
    assert U16 < Fraction(2718281829, 1000000000)
