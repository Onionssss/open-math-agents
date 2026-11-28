import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum

open ArithmeticFunction ArithmeticFunction.sigma

namespace Erdos647Certificate

/--
The constant term (`s = 0`) of `mod23_rootline_partial_r0_c5` in
`frontier-certificate/data/closures_params.json` of scottdhughes/erdos647-proof-chain.
The certificate specifies `n = 2520 * 230945`, `k = 3`, and `n - k = 69 * 8434513`.
The last two conjuncts check the guard and refute the bound in the R1.H2 condition.
-/
theorem rejected_candidate :
    let n : ℕ := 2520 * 230945
    let k : ℕ := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧
      (k + 3) ^ 6 ≤ 139 ^ 6 * (n - k) ∧ k + 2 < σ 0 (n - k) := by
  dsimp
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hfactor : (581981397 : ℕ) = 3 * 23 * 8434513 := by norm_num
  change 5 < σ 0 581981397
  rw [hfactor, sigma_zero_apply]
  let witnesses : Finset ℕ := {1, 3, 23, 69, 8434513, 25303539, 193993799, 581981397}
  have hsub : witnesses ⊆ (3 * 23 * 8434513 : ℕ).divisors := by
    intro d hd
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [Nat.mem_divisors] <;> norm_num
  have hcard : witnesses.card = 8 := by decide
  have hle := Finset.card_le_card hsub
  omega

#print axioms rejected_candidate

end Erdos647Certificate
