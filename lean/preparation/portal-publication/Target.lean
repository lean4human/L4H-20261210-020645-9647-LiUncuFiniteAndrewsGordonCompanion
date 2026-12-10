import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

open Polynomial

/- Li and Uncu, arXiv:2501.19272v1, p. 3, Conjecture 1.3, equation (1.5). -/

/-- The Gaussian binomial `[a ; b]_q`, by the q-Pascal recurrence
    `[a+1 ; b+1] = [a ; b+1] + q^{a-b} [a ; b]`. It vanishes for `b > a`. -/
noncomputable def LiUncuCompanion.gauss : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | a + 1, b + 1 => LiUncuCompanion.gauss a (b + 1) + X ^ (a - b) * LiUncuCompanion.gauss a b

/-- `[a ; b]_q` for integer arguments. It is zero when `a < 0` or `b < 0`. -/
noncomputable def LiUncuCompanion.gaussInt (a b : ℤ) : ℤ[X] :=
  if a < 0 ∨ b < 0 then 0 else LiUncuCompanion.gauss a.toNat b.toNat

/-- The primed Gaussian binomial satisfies `[a ; 0]'_q = 1` for every integer `a`. -/
noncomputable def LiUncuCompanion.gaussPrime (a b : ℤ) : ℤ[X] :=
  if b = 0 then 1 else LiUncuCompanion.gaussInt a b

/-- `α_{ij} = max(j - i + 1, 0)`. -/
def LiUncuCompanion.alpha (i j : ℕ) : ℤ := max ((j : ℤ) - i + 1) 0

/-- The entry `n_j` (`1 ≤ j ≤ k - 1`) of a tuple `v`, and `n_j = 0` otherwise. -/
def LiUncuCompanion.entry {k n : ℕ} (v : Fin (k - 1) → Fin (n + 1)) (j : ℕ) : ℤ :=
  if h : 1 ≤ j ∧ j ≤ k - 1 then ((v ⟨j - 1, by omega⟩ : ℕ) : ℤ) else 0

/-- The summand of the left side for a tuple `n₁ ≥ ⋯ ≥ n_{k-1}` with values at most `n`. -/
noncomputable def LiUncuCompanion.leftTerm (n k i : ℕ) (v : Fin (k - 1) → Fin (n + 1)) : ℤ[X] :=
  X ^ ((∑ j ∈ Finset.Icc 1 (k - 1), LiUncuCompanion.entry v j ^ 2 +
    ∑ j ∈ Finset.Icc i (k - 1), LiUncuCompanion.entry v j).toNat) *
    ∏ j ∈ Finset.Icc 1 (k - 1),
      LiUncuCompanion.gaussPrime
        (2 * n - 2 * ∑ l ∈ Finset.Ico 1 j, LiUncuCompanion.entry v l
          - LiUncuCompanion.entry v j - LiUncuCompanion.entry v (j + 1)
          - 2 * LiUncuCompanion.alpha i j)
        (LiUncuCompanion.entry v j - LiUncuCompanion.entry v (j + 1))

/-- The left side of (1.5). -/
noncomputable def LiUncuCompanion.lhs (n k i : ℕ) : ℤ[X] :=
  ∑ v ∈ (Finset.univ : Finset (Fin (k - 1) → Fin (n + 1))).filter
      (fun v => ∀ a b : Fin (k - 1), a ≤ b → v b ≤ v a),
    LiUncuCompanion.leftTerm n k i v

/-- The summand of the right side of (1.5) for an integer `r`. -/
noncomputable def LiUncuCompanion.rightTerm (n k i : ℕ) (r : ℤ) : ℤ[X] :=
  let parity : ℤ := if Even r then 0 else -1
  (-1) ^ r.natAbs * X ^ ((r * ((2 * k + 1) * r + 2 * k - 2 * i + 1)) / 2).toNat *
    LiUncuCompanion.gaussInt (2 * n)
      ((2 * n - (2 * k + 1) * r + (2 * k - 2 * i + 1) * parity) / 2)

/-- The right side of (1.5). -/
noncomputable def LiUncuCompanion.rhs (n k i : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1), LiUncuCompanion.rightTerm n k i r

/-- Conjecture 1.3 asserts equation (1.5) for every `n ≥ 0`, `k ≥ 5` and `1 ≤ i < k`. -/
def wishpool_target_prop : Prop :=
  ∀ n k i : ℕ, 5 ≤ k → 1 ≤ i → i < k →
    LiUncuCompanion.lhs n k i = LiUncuCompanion.rhs n k i
