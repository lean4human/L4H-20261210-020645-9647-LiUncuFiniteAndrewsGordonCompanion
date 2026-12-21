-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Combinatorics.CylindricPartition.LiUncu

open D5.S3.Combinatorics.CylindricPartition

-- The target and upstream each define the Gaussian polynomial by q-Pascal.
private theorem LiUncuCompanion.gauss_eq_upstream (a b : ℕ) : gauss a b = LiUncuDefs.gauss a b := by
  induction a generalizing b with
  | zero =>
      cases b <;> simp only [gauss, LiUncuDefs.gauss]
  | succ a ih =>
      cases b with
      | zero => simp only [gauss, LiUncuDefs.gauss]
      | succ b => simp only [gauss, LiUncuDefs.gauss, ih]

private theorem LiUncuCompanion.gaussInt_eq_upstream (a b : ℤ) :
    gaussInt a b = LiUncuDefs.gaussInt a b := by
  by_cases h : a < 0 ∨ b < 0
  · simp only [gaussInt, LiUncuDefs.gaussInt, if_pos h]
  · simp only [gaussInt, LiUncuDefs.gaussInt, if_neg h, LiUncuCompanion.gauss_eq_upstream]

private theorem LiUncuCompanion.gaussPrime_eq_upstream (a b : ℤ) :
    gaussPrime a b = LiUncuDefs.gaussPrime a b := by
  by_cases h : b = 0
  · simp only [gaussPrime, LiUncuDefs.gaussPrime, if_pos h]
  · simp only [gaussPrime, LiUncuDefs.gaussPrime, if_neg h, LiUncuCompanion.gaussInt_eq_upstream]

private theorem LiUncuCompanion.entry_eq_upstream {k n : ℕ} (v : Fin (k - 1) → Fin (n + 1)) (j : ℕ) :
    entry v j = LiUncuDefs.entry v j := by
  rfl

private theorem LiUncuCompanion.leftTerm_eq_upstream (n k i : ℕ) (v : Fin (k - 1) → Fin (n + 1)) :
    leftTerm n k i v = LiUncuDefs.leftTerm n k i v := by
  simp only [leftTerm, LiUncuDefs.leftTerm, LiUncuCompanion.entry_eq_upstream, alpha, LiUncuDefs.alpha,
    LiUncuCompanion.gaussPrime_eq_upstream]

private theorem LiUncuCompanion.rightTerm_eq_upstream (n k i : ℕ) (r : ℤ) :
    rightTerm n k i r = LiUncuDefs.rightTerm n k i r := by
  simp only [rightTerm, LiUncuDefs.rightTerm, LiUncuCompanion.gaussInt_eq_upstream]

private theorem LiUncuCompanion.lhs_eq_upstream (n k i : ℕ) : lhs n k i = LiUncuDefs.lhs n k i := by
  simp only [lhs, LiUncuDefs.lhs, LiUncuCompanion.leftTerm_eq_upstream]

private theorem LiUncuCompanion.rhs_eq_upstream (n k i : ℕ) : rhs n k i = LiUncuDefs.rhs n k i := by
  simp only [rhs, LiUncuDefs.rhs, LiUncuCompanion.rightTerm_eq_upstream]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n k i hk hi hik
  rw [LiUncuCompanion.lhs_eq_upstream, LiUncuCompanion.rhs_eq_upstream]
  have upstream := LiUncu.result
  unfold LiUncuDefs.claim at upstream
  exact upstream n k i hk hi hik
