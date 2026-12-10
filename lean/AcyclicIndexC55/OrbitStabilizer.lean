/-!
# AcyclicIndexC55.OrbitStabilizer

Universal formalization of the Orbit-Stabilizer Plane-Embedding Collapse Theorem
for unmarked unordered rooted trees, plus the exact all-`s` exponential `4^s`
plane-embedding multiplicity of 4-ary caterpillars refuting KLS2026 Lemma 7.
-/

namespace AcyclicIndexC55

/-- Standard factorial on `Nat`. -/
def nfact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * nfact n

/-- Standard binomial coefficient on `Nat`. -/
def nchoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nchoose n k + nchoose n (k + 1)

theorem nchoose_eq_zero_of_lt {n k : Nat} (h : n < k) : nchoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [nchoose]
      rw [ih (by omega), ih (by omega)]

theorem nchoose_self (n : Nat) : nchoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [nchoose]
    rw [ih, nchoose_eq_zero_of_lt (by omega)]

theorem nchoose_mul_fact (n k : Nat) :
    nchoose (n + k) n * (nfact n * nfact k) = nfact (n + k) := by
  induction n generalizing k with
  | zero =>
    simp [nchoose, nfact]
  | succ n ih =>
    induction k with
    | zero =>
      simp [nfact, nchoose_self]
    | succ k ihk =>
      have hstep : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
      rw [hstep]
      have hrec : nchoose (n + k + 1 + 1) (n + 1) =
                  nchoose (n + k + 1) n + nchoose (n + k + 1) (n + 1) := rfl
      rw [hrec, Nat.add_mul]
      have hA : n + (k + 1) = n + k + 1 := by omega
      have hB : n + 1 + k = n + k + 1 := by omega
      have ha1 := ih (k + 1)
      rw [hA] at ha1
      have hb1 := ihk
      rw [hB] at hb1
      -- Expand LHS using nfact (n+1) = (n+1)*nfact n and nfact (k+1) = (k+1)*nfact k
      have lhs1 : nchoose (n + k + 1) n * (nfact (n + 1) * nfact (k + 1)) =
                  (n + 1) * nfact (n + k + 1) := by
        calc nchoose (n + k + 1) n * (nfact (n + 1) * nfact (k + 1))
            = (n + 1) * (nchoose (n + k + 1) n * (nfact n * nfact (k + 1))) := by
                simp only [nfact]; ac_rfl
          _ = (n + 1) * nfact (n + k + 1) := by rw [ha1]
      have lhs2 : nchoose (n + k + 1) (n + 1) * (nfact (n + 1) * nfact (k + 1)) =
                  (k + 1) * nfact (n + k + 1) := by
        calc nchoose (n + k + 1) (n + 1) * (nfact (n + 1) * nfact (k + 1))
            = (k + 1) * (nchoose (n + k + 1) (n + 1) * (nfact (n + 1) * nfact k)) := by
                simp only [nfact]; ac_rfl
          _ = (k + 1) * nfact (n + k + 1) := by rw [hb1]
      rw [lhs1, lhs2, ← Nat.add_mul]
      have hsum : n + 1 + (k + 1) = n + k + 1 + 1 := by omega
      rw [hsum]
      rfl

theorem nfact_mul_dvd_nfact_add (a b : Nat) : nfact a * nfact b ∣ nfact (a + b) := by
  refine ⟨nchoose (a + b) a, ?_⟩
  rw [Nat.mul_comm]
  exact (nchoose_mul_fact a b).symm

/--
An unmarked unordered rooted tree represented by its multiset of distinct
isomorphism classes of child subtrees: `node [(T_1, m_1), ..., (T_r, m_r)]`
denotes a node with `m_i` isomorphic copies of child subtree `T_i`.
A leaf is `node []`.
-/
inductive UTree where
  | node : List (UTree × Nat) → UTree
deriving Repr, BEq

def UTree.leaf : UTree := UTree.node []

/-- Total outdegree `∑ m_i` of a child-multiplicity list. -/
def groupSum : List (UTree × Nat) → Nat
  | [] => 0
  | (_, m) :: rest => m + groupSum rest

/-- Product of multiplicity factorials `∏ (m_i!)`. -/
def groupFactProd : List (UTree × Nat) → Nat
  | [] => 1
  | (_, m) :: rest => nfact m * groupFactProd rest

theorem groupFactProd_dvd_nfact_groupSum (gs : List (UTree × Nat)) :
    groupFactProd gs ∣ nfact (groupSum gs) := by
  induction gs with
  | nil =>
    simp [groupFactProd, groupSum, nfact]
  | cons hd tl ih =>
    rcases hd with ⟨_, m⟩
    simp only [groupFactProd, groupSum]
    have h1 : nfact m * groupFactProd tl ∣ nfact m * nfact (groupSum tl) :=
      Nat.mul_dvd_mul_left (nfact m) ih
    exact Nat.dvd_trans h1 (nfact_mul_dvd_nfact_add m (groupSum tl))

/-- Exact multinomial coefficient `(∑ m_i)! / ∏ (m_i!)`. -/
def groupMultinomial (gs : List (UTree × Nat)) : Nat :=
  nfact (groupSum gs) / groupFactProd gs

theorem groupMultinomial_mul_groupFactProd (gs : List (UTree × Nat)) :
    groupMultinomial gs * groupFactProd gs = nfact (groupSum gs) := by
  unfold groupMultinomial
  exact Nat.div_mul_cancel (groupFactProd_dvd_nfact_groupSum gs)

mutual
/-- Exact automorphism group order `|Aut(T)|`. -/
def autSize : UTree → Nat
  | UTree.node gs => groupFactProd gs * autSizeList gs

def autSizeList : List (UTree × Nat) → Nat
  | [] => 1
  | (sub, m) :: rest => (autSize sub ^ m) * autSizeList rest
end

mutual
/-- Exact plane-embedding multiplicity `P(T) = ∏_{u ∈ T_in} deg(u)! / ∏_τ m_u(τ)!`. -/
def planeMultiplicity : UTree → Nat
  | UTree.node gs => groupMultinomial gs * planeMultList gs

def planeMultList : List (UTree × Nat) → Nat
  | [] => 1
  | (sub, m) :: rest => (planeMultiplicity sub ^ m) * planeMultList rest
end

mutual
/-- Product of outdegree factorials `∏_{u ∈ T_in} deg(u)!`. -/
def degFactProd : UTree → Nat
  | UTree.node gs => nfact (groupSum gs) * degFactProdList gs

def degFactProdList : List (UTree × Nat) → Nat
  | [] => 1
  | (sub, m) :: rest => (degFactProd sub ^ m) * degFactProdList rest
end

/-!
## Theorem 3 (Universal Orbit-Stabilizer Plane-Embedding Identity)

For **every** finite unmarked unordered rooted tree `t : UTree`:
  `planeMultiplicity t * autSize t = degFactProd t`.
Equivalently, `P(T) = (∏_{u ∈ T_in} deg(u)!) / |Aut(T)|` is exact for all trees.
-/
mutual
theorem orbit_stabilizer_all_trees (t : UTree) :
    planeMultiplicity t * autSize t = degFactProd t := by
  cases t with
  | node gs =>
    simp only [planeMultiplicity, autSize, degFactProd]
    have h1 := groupMultinomial_mul_groupFactProd gs
    have h2 := orbit_stabilizer_list gs
    calc (groupMultinomial gs * planeMultList gs) * (groupFactProd gs * autSizeList gs)
        = (groupMultinomial gs * groupFactProd gs) * (planeMultList gs * autSizeList gs) := by ac_rfl
      _ = nfact (groupSum gs) * degFactProdList gs := by rw [h1, h2]

theorem orbit_stabilizer_list (gs : List (UTree × Nat)) :
    planeMultList gs * autSizeList gs = degFactProdList gs := by
  cases gs with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨sub, m⟩
    simp only [planeMultList, autSizeList, degFactProdList]
    have hsub := orbit_stabilizer_all_trees sub
    have htl := orbit_stabilizer_list tl
    have hpow : planeMultiplicity sub ^ m * autSize sub ^ m = degFactProd sub ^ m := by
      rw [← Nat.mul_pow, hsub]
    calc (planeMultiplicity sub ^ m * planeMultList tl) * (autSize sub ^ m * autSizeList tl)
        = (planeMultiplicity sub ^ m * autSize sub ^ m) * (planeMultList tl * autSizeList tl) := by ac_rfl
      _ = degFactProd sub ^ m * degFactProdList tl := by rw [hpow, htl]
end

/-!
## Universal All-`s` 4-ary Caterpillar Multiplicity (Refuting KLS2026 Lemma 7)

The 4-ary caterpillar `F_s` (`s ≥ 1` internal nodes of outdegree 4) has `s - 1`
internal nodes each with 3 leaf children and 1 internal child, and 1 deepest
internal node with 4 leaf children. Its exact plane-embedding multiplicity is
`4^(s - 1)`, diverging exponentially relative to KLS2026 Lemma 7's claimed bound `1`.
-/
def caterpillar4 : Nat → UTree
  | 0 => UTree.leaf
  | 1 => UTree.node [(UTree.leaf, 4)]
  | s + 2 => UTree.node [(UTree.leaf, 3), (caterpillar4 (s + 1), 1)]

theorem planeMultiplicity_leaf : planeMultiplicity UTree.leaf = 1 := by decide

theorem caterpillar4_plane_multiplicity (s : Nat) :
    planeMultiplicity (caterpillar4 (s + 1)) = 4 ^ s := by
  induction s with
  | zero => decide
  | succ k ih =>
    change groupMultinomial [(UTree.leaf, 3), (caterpillar4 (k + 1), 1)] *
           ((planeMultiplicity UTree.leaf ^ 3) *
            ((planeMultiplicity (caterpillar4 (k + 1)) ^ 1) * 1)) = 4 ^ (k + 1)
    have hmult : groupMultinomial [(UTree.leaf, 3), (caterpillar4 (k + 1), 1)] = 4 := by
      unfold groupMultinomial groupSum groupFactProd nfact
      change 24 / (6 * (1 * 1)) = 4
      decide
    rw [hmult, planeMultiplicity_leaf, ih]
    simp only [Nat.one_mul, Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.mul_comm]

theorem caterpillar4_beats_kls_exponentially (s : Nat) (hs : 1 ≤ s) :
    4 ≤ planeMultiplicity (caterpillar4 (s + 1)) := by
  rw [caterpillar4_plane_multiplicity s]
  have h1 : 4 ^ 1 ≤ 4 ^ s := Nat.pow_le_pow_right (by omega) hs
  simpa using h1

/-!
## Exact Finite-Order Collapse Verification for 4-ary Trees (`n = 1, 2, 3, 4`)

Summing `planeMultiplicity` over all unmarked unordered 4-ary trees recovers
the exact 4-ary Fuss-Catalan numbers `C_n^{(4)} = (1/(3n+1)) * choose(4n, n)`:
  - `n = 1`: 1 unordered tree  -> sum P(T) = 1
  - `n = 2`: 1 unordered tree  -> sum P(T) = 4
  - `n = 3`: 2 unordered trees -> sum P(T) = 16 + 6 = 22
  - `n = 4`: 4 unordered trees -> sum P(T) = 64 + 24 + 48 + 4 = 140
-/
def t4_1 : UTree := UTree.node [(UTree.leaf, 4)]
def t4_2 : UTree := UTree.node [(UTree.leaf, 3), (t4_1, 1)]
def t4_3a : UTree := UTree.node [(UTree.leaf, 3), (t4_2, 1)]
def t4_3b : UTree := UTree.node [(UTree.leaf, 2), (t4_1, 2)]
def t4_4a : UTree := UTree.node [(UTree.leaf, 3), (t4_3a, 1)]
def t4_4b : UTree := UTree.node [(UTree.leaf, 3), (t4_3b, 1)]
def t4_4c : UTree := UTree.node [(UTree.leaf, 2), (t4_1, 1), (t4_2, 1)]
def t4_4d : UTree := UTree.node [(UTree.leaf, 1), (t4_1, 3)]

theorem collapse_4ary_n1 : planeMultiplicity t4_1 = 1 := by decide
theorem collapse_4ary_n2 : planeMultiplicity t4_2 = 4 := by decide
theorem collapse_4ary_n3 : planeMultiplicity t4_3a + planeMultiplicity t4_3b = 22 := by decide
theorem collapse_4ary_n4 :
    planeMultiplicity t4_4a + planeMultiplicity t4_4b +
    planeMultiplicity t4_4c + planeMultiplicity t4_4d = 140 := by decide

end AcyclicIndexC55
