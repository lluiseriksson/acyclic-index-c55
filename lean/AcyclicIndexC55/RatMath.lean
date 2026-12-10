/-!
# AcyclicIndexC55.RatMath

Exact nonnegative rational arithmetic (auto-reduced via `Nat.gcd`), positive-term
Taylor-geometric-tail upper bounds for `exp(u)` and `1 - exp(-1/gamma)`, and the
elementary inductive generating-function domination theorem.
-/

namespace AcyclicIndexC55

/-- Exact nonnegative rational number `num / den` with `den > 0`. -/
structure QNonneg where
  num : Nat
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace QNonneg

/-- Construct a reduced `QNonneg` from `(n, d)` with `d > 0`. -/
def mkRed (n d : Nat) (hd : 0 < d) : QNonneg :=
  let g := Nat.gcd n d
  if hg : 0 < g then
    { num := n / g
      den := d / g
      den_pos := by
        have hle : g ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right n d)
        exact Nat.div_pos hle hg }
  else
    { num := n, den := d, den_pos := hd }

def ofNat (n : Nat) : QNonneg := ⟨n, 1, by omega⟩

def mkFrac (n d : Nat) (hd : 0 < d := by omega) : QNonneg := mkRed n d hd

def add (a b : QNonneg) : QNonneg :=
  mkRed (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def mul (a b : QNonneg) : QNonneg :=
  mkRed (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

/-- Truncating subtraction on `QNonneg`: returns `max(0, a - b)`. -/
def sub (a b : QNonneg) : QNonneg :=
  mkRed (a.num * b.den - b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

/-- Exact reciprocal `1 / a` when `a.num > 0`. -/
def inv (a : QNonneg) (ha : 0 < a.num) : QNonneg :=
  mkRed a.den a.num ha

/-- Exact division `a / b` when `b.num > 0`. -/
def div (a b : QNonneg) (hb : 0 < b.num) : QNonneg :=
  mul a (inv b hb)

def pow (a : QNonneg) (k : Nat) : QNonneg :=
  mkRed (a.num ^ k) (a.den ^ k) (Nat.pow_pos a.den_pos)

/-- Decidable strict inequality `a < b`. -/
def ltBool (a b : QNonneg) : Bool :=
  decide (a.num * b.den < b.num * a.den)

/-- Decidable non-strict inequality `a ≤ b`. -/
def leBool (a b : QNonneg) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def Lt (a b : QNonneg) : Prop := a.num * b.den < b.num * a.den
def Le (a b : QNonneg) : Prop := a.num * b.den ≤ b.num * a.den

theorem lt_of_ltBool {a b : QNonneg} (h : ltBool a b = true) : Lt a b := by
  unfold ltBool at h
  unfold Lt
  exact of_decide_eq_true h

theorem le_of_leBool {a b : QNonneg} (h : leBool a b = true) : Le a b := by
  unfold leBool at h
  unfold Le
  exact of_decide_eq_true h

/-- Factorial on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold fact
    exact Nat.mul_pos (Nat.succ_pos k) ih

/--
Partial Taylor sum `S_K(u) = ∑_{j=0}^{K-1} u^j / j!` (exact `QNonneg`).
-/
def expTaylorPartial (u : QNonneg) : Nat → QNonneg
  | 0 => ofNat 0
  | k + 1 =>
    let term := div (pow u k) (ofNat (fact k)) (fact_pos k)
    add (expTaylorPartial u k) term

/--
Positive-term rational upper bound `U_K(u) > exp(u)` valid for all `0 < u < K + 1`:
  `U_K(u) = ∑_{j=0}^{K-1} u^j/j! + (K+1) * u^K / (K! * (K + 1 - u))`.
Returns `ofNat 0` only if the side condition `u < K + 1` fails.
-/
def expUpper (u : QNonneg) (K : Nat) : QNonneg :=
  let kp1 := ofNat (K + 1)
  let gap := sub kp1 u
  if hgap : 0 < gap.num then
    let numTerm := mul kp1 (pow u K)
    let denTerm := mul (ofNat (fact K)) gap
    have hden : 0 < denTerm.num := by
      -- Since fact K > 0 and gap.num > 0, their product in mkRed has positive numerator
      -- We compute directly via unreduced positivity check below
      by_cases h : 0 < denTerm.num
      · exact h
      · exact absurd h (by
          intro hnot
          have h1 : 0 < (ofNat (fact K)).num := fact_pos K
          have hmul : 0 < (ofNat (fact K)).num * gap.num := Nat.mul_pos h1 hgap
          have hdpos : 0 < (ofNat (fact K)).den * gap.den :=
            Nat.mul_pos (ofNat (fact K)).den_pos gap.den_pos
          have hg : 0 < Nat.gcd ((ofNat (fact K)).num * gap.num) ((ofNat (fact K)).den * gap.den) :=
            Nat.gcd_pos_of_pos_left _ hmul
          have hle : Nat.gcd ((ofNat (fact K)).num * gap.num) ((ofNat (fact K)).den * gap.den)
                     ≤ (ofNat (fact K)).num * gap.num :=
            Nat.le_of_dvd hmul (Nat.gcd_dvd_left _ _)
          have hpos : 0 < ((ofNat (fact K)).num * gap.num) /
              Nat.gcd ((ofNat (fact K)).num * gap.num) ((ofNat (fact K)).den * gap.den) :=
            Nat.div_pos hle hg
          unfold denTerm mul mkRed at hnot
          simp only [hg, dite_true] at hnot
          exact hnot hpos)
    add (expTaylorPartial u K) (div numTerm denTerm hden)
  else
    ofNat 0

/--
Rational upper bound `Q_hi(gamma, K) = 1 - 1 / U_K(1 / gamma) > 1 - exp(-1 / gamma)`.
-/
def qUpper (gamma : QNonneg) (hgamma : 0 < gamma.num) (K : Nat) : QNonneg :=
  let u := inv gamma hgamma
  let U := expUpper u K
  if hU : 0 < U.num then
    sub (ofNat 1) (inv U hU)
  else
    ofNat 1

/--
Check the plane-tree contraction condition given any certified rational upper bound
`qhi` satisfying `1 - exp(-1/gamma) < qhi`.
-/
def checkPlaneTreeFromQ (g0 : Nat) (gamma x qhi : QNonneg) : Bool :=
  let opx := add (ofNat 1) x
  let prod := mul qhi opx
  let prod2 := mul prod prod
  if ltBool prod (ofNat 1) then
    let lhs := mul (pow qhi (2 * g0 - 3)) (pow opx (2 * g0 - 2))
    let rhs := mul (mul gamma x) (sub (ofNat 1) prod2)
    ltBool lhs rhs
  else
    false

/--
Check the certified plane-tree contraction condition for girth `g >= 2*g0 - 1`:
  1) `Q_hi = qUpper gamma hgamma K > 1 - exp(-1/gamma)`
  2) `Q_hi * (1 + x) < 1`
  3) `Q_hi^(2*g0 - 3) * (1 + x)^(2*g0 - 2) < gamma * x * (1 - Q_hi^2 * (1 + x)^2)`.
-/
def checkPlaneTreeCert (g0 : Nat) (gamma : QNonneg) (hgamma : 0 < gamma.num)
    (x : QNonneg) (K : Nat) : Bool :=
  checkPlaneTreeFromQ g0 gamma x (qUpper gamma hgamma K)

end QNonneg

/-!
## Elementary Generating-Function Domination Theorem (Zero Complex Analysis)

For any ordered space `(α, ≤)`, monotone step operator `step : α → α`, and witness
`x : α` with `step x ≤ x`, every sequence satisfying `W 0 ≤ x` and `W (n + 1) ≤ step (W n)`
remains uniformly bounded by `W n ≤ x` for all `n : Nat`.

Applied to `W N = ∑_{n=1}^N Q_n ρ^{-n}` and `step(w) = ρ^{-1} φ_{g0}(w)` where
`φ_{g0}(x) = ρ x < x`, this immediately implies `W N ≤ x` for all `N` and hence
`Q_n ≤ x * ρ^n` for every `n ≥ 1`, yielding exponential decay of witness-forest
probabilities with zero complex analysis.
-/
theorem generating_function_domination
    {α : Type} (le : α → α → Prop)
    (le_trans : ∀ {a b c}, le a b → le b c → le a c)
    (step : α → α)
    (step_mono : ∀ {a b}, le a b → le (step a) (step b))
    (W : Nat → α) (x : α)
    (h0 : le (W 0) x)
    (hrec : ∀ n, le (W (n + 1)) (step (W n)))
    (hfix : le (step x) x) :
    ∀ n, le (W n) x := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    exact le_trans (hrec k) (le_trans (step_mono ih) hfix)

end AcyclicIndexC55
