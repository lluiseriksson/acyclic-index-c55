import AcyclicIndexC55.RatMath

/-!
# AcyclicIndexC55.CertifiedBounds

Exact kernel-checked rational certificates (`decide`, zero `sorry`, zero `native_decide`)
for:
1. General graphs (`g0 = 3`): `C_55 <= 3568161 / 1000000 = 3.568161 < 3.569` (FLM2020).
2. All higher girth regimes `g >= 2*g0 - 1` (`g0 ∈ {4, 5, 6, 7, 8, 10, 15, 25}`),
   including the sub-3 threshold `C <= 2970913 / 1000000 < 3` at girth `g >= 11`.
3. Probabilistic disproof margin (Theorem 2): `R_3 > 95/36 > 5/2 > 1` at `alpha = 2`,
   and exact finite-`gamma` ratio `4 / (2 + gamma)^4 > (1/gamma) * Q_hi(gamma)^3` at
   `gamma ∈ {4, 5, 10, 20}`.
-/

namespace AcyclicIndexC55

open QNonneg

/-- General graphs (`g0 = 3`, all cycles `2k >= 6`):
    `gamma = 1568161 / 1000000`, `x = 1233 / 5000`, `K = 14`. -/
theorem cert_general_3568161 :
    checkPlaneTreeCert 3 (mkFrac 1568161 1000000) (by decide) (mkFrac 1233 5000) 14 = true := by
  decide

theorem cert_general_beats_flm2020 :
    ltBool (add (ofNat 2) (mkFrac 1568161 1000000)) (mkFrac 3569 1000) = true := by
  decide

/-- Girth `>= 7` (`g0 = 4`): `C <= 3259984 / 1000000 = 203749 / 62500`. -/
theorem cert_girth_7_3259984 :
    checkPlaneTreeCert 4 (mkFrac 1259984 1000000) (by decide) (mkFrac 197 1250) 14 = true := by
  decide

/-- Girth `>= 9` (`g0 = 5`): `C <= 3085078 / 1000000 = 1542539 / 500000`. -/
theorem cert_girth_9_3085078 :
    checkPlaneTreeCert 5 (mkFrac 1085078 1000000) (by decide) (mkFrac 1157 10000) 14 = true := by
  decide

/-- Girth `>= 11` (`g0 = 6`): `C <= 2970913 / 1000000 < 3` (first girth breaking `3(Delta - 1)`). -/
theorem cert_girth_11_2970913 :
    checkPlaneTreeCert 6 (mkFrac 970913 1000000) (by decide) (mkFrac 457 5000) 14 = true := by
  decide

theorem cert_girth_11_below_three :
    ltBool (add (ofNat 2) (mkFrac 970913 1000000)) (ofNat 3) = true := by
  decide

/-- Girth `>= 13` (`g0 = 7`): `C <= 2889639 / 1000000`. -/
theorem cert_girth_13_2889639 :
    checkPlaneTreeCert 7 (mkFrac 889639 1000000) (by decide) (mkFrac 189 2500) 14 = true := by
  decide

/-- Girth `>= 15` (`g0 = 8`): `C <= 2828302 / 1000000`. -/
theorem cert_girth_15_2828302 :
    checkPlaneTreeCert 8 (mkFrac 828302 1000000) (by decide) (mkFrac 129 2000) 14 = true := by
  decide

/-- Girth `>= 19` (`g0 = 10`): `C <= 2740848 / 1000000`. -/
theorem cert_girth_19_2740848 :
    checkPlaneTreeCert 10 (mkFrac 740848 1000000) (by decide) (mkFrac 499 10000) 14 = true := by
  decide

/-- Girth `>= 29` (`g0 = 15`): `C <= 2617657 / 1000000`. -/
theorem cert_girth_29_2617657 :
    ltBool (qUpper (mkFrac 617657 1000000) (by decide) 16) (mkFrac 8019076 10000000) = true ∧
    checkPlaneTreeFromQ 15 (mkFrac 617657 1000000) (mkFrac 319 10000) (mkFrac 8019076 10000000) = true := by
  decide

/-- Girth `>= 49` (`g0 = 25`): `C <= 2506234 / 1000000`. -/
theorem cert_girth_49_2506234 :
    ltBool (qUpper (mkFrac 506234 1000000) (by decide) 16) (mkFrac 8612902 10000000) = true ∧
    checkPlaneTreeFromQ 25 (mkFrac 506234 1000000) (mkFrac 93 5000) (mkFrac 8612902 10000000) = true := by
  decide

/--
Probabilistic disproof of KLS Lemma 7 Equation (4) (Theorem 2):
At `alpha = 2`, `1/(6*alpha^4) = 1/96`. We certify `U_6(1/96) < 96/95`, so
`exp(-1/96) > 95/96`, and thus for `s = 3` the asymptotic ratio satisfies
`(exp(-1/96) / 24) * 4^3 > (95/96) * (64/24) = 95/36 > 5/2 > 1`.
-/
theorem cert_prob_disproof_exp_margin :
    ltBool (expUpper (mkFrac 1 96) 6) (mkFrac 96 95) = true := by
  decide

theorem cert_prob_disproof_R3_exceeds_two_half :
    ltBool (mkFrac 5 2) (mul (mkFrac 95 96) (mkFrac 64 24)) = true := by
  decide

/-- Finite-`gamma` ratio check: `4 / (2 + gamma)^4 > (1/gamma) * Q_hi(gamma)^3`
    for `gamma ∈ {4, 5, 10, 20}`. -/
def checkFiniteGammaRatio (g : Nat) (hg : 0 < g) : Bool :=
  let gam := mkFrac g 1
  have hgam : 0 < gam.num := by
    unfold gam mkFrac mkRed
    have h1 : Nat.gcd g 1 = 1 := Nat.gcd_one_right g
    simp [h1, hg]
  let qhi := qUpper gam hgam 12
  let klsHi := div (pow qhi 3) gam hgam
  let trueVal := mkFrac 4 ((2 + g) ^ 4) (Nat.pow_pos (by omega))
  ltBool klsHi trueVal

theorem cert_finite_gamma_4 : checkFiniteGammaRatio 4 (by omega) = true := by decide
theorem cert_finite_gamma_5 : checkFiniteGammaRatio 5 (by omega) = true := by decide
theorem cert_finite_gamma_10 : checkFiniteGammaRatio 10 (by omega) = true := by decide
theorem cert_finite_gamma_20 : checkFiniteGammaRatio 20 (by omega) = true := by decide

end AcyclicIndexC55
