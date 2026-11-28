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

private theorem six_divisors (q : ℕ) (hq : 69 < q) : 5 < σ 0 (69 * q) := by
  rw [sigma_zero_apply]
  let small : Finset ℕ := {1, 3, 23, 69}
  have hs : small ⊆ (69 * q).divisors := by
    intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨dvd_trans (b := 69) ?_ (dvd_mul_right 69 q), by omega⟩
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  let witnesses := insert (69 * q) (insert q small)
  have hsub : witnesses ⊆ (69 * q).divisors := by
    intro d hd
    simp only [witnesses, Finset.mem_insert] at hd
    rcases hd with rfl | rfl | hd
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_left q 69, by omega⟩
    · exact hs hd
  have hcard : witnesses.card = 6 := by
    have h₁ : q ∉ small := by simp [small] <;> omega
    have h₂ : 69 * q ∉ insert q small := by simp [small] <;> omega
    dsimp only [witnesses]
    rw [Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁]
    decide
  have := Finset.card_le_card hsub
  omega

/-- Every member of the same certificate row fails R1 at shift three. -/
theorem rejected_progression (s : ℕ) :
    let n := 2520 * (1062347 * s + 230945)
    let k : ℕ := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧
      (k + 3) ^ 6 ≤ 139 ^ 6 * (n - k) ∧ k + 2 < σ 0 (n - k) := by
  dsimp only
  let q := 38798760 * s + 8434513
  have hq : 69 < q := lt_of_lt_of_le (by decide : 69 < 8434513) (Nat.le_add_left _ _)
  have heq : 2520 * (1062347 * s + 230945) = 69 * q + 3 := by
    simp only [q, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc] <;> rfl
  rw [heq, Nat.add_sub_cancel]
  have hlarge : 69 * 69 ≤ 69 * q := Nat.mul_le_mul_left _ hq.le
  refine ⟨by omega, by decide, by omega, ?_, six_divisors q hq⟩
  exact le_trans (by decide : (3 + 3 : ℕ) ^ 6 ≤ 139 ^ 6 * (69 * 69))
    (Nat.mul_le_mul_left _ hlarge)

#print axioms rejected_progression

end Erdos647Certificate
