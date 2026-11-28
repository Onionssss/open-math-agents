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

/-- Four ordered divisors of d, together with q and d*q, give six witnesses. -/
theorem six_divisors {a b d q : ℕ} (ha : 1 < a) (hab : a < b) (hb : b < d)
    (had : a ∣ d) (hbd : b ∣ d) (hq : d < q) : 5 < σ 0 (d * q) := by
  rw [sigma_zero_apply]
  have hp : 0 < d * q := Nat.mul_pos (by omega) (by omega)
  have hlast : q < d * q := by
    simpa using (Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) (show 0 < q by omega))
  let small : Finset ℕ := {1, a, b, d}
  have hs : small ⊆ (d * q).divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨dvd_trans (b := d) ?_ (dvd_mul_right d q), hp.ne'⟩
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst x
    · exact one_dvd _
    · exact had
    · exact hbd
    · exact dvd_rfl
  let witnesses := insert (d * q) (insert q small)
  have hsub : witnesses ⊆ (d * q).divisors := by
    intro x hx
    simp only [witnesses, Finset.mem_insert] at hx
    rcases hx with h | h | h
    · subst x; exact Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne'⟩
    · subst x; exact Nat.mem_divisors.mpr ⟨dvd_mul_left q d, hp.ne'⟩
    · exact hs h
  have hcard : witnesses.card = 6 := by
    have h₁ : q ∉ small := by simp [small] <;> omega
    have h₂ : d*q ∉ insert q small := by simp [small] <;> omega
    have h₃ : 1 ∉ ({a,b,d} : Finset ℕ) := by simp <;> omega
    have h₄ : a ∉ ({b,d} : Finset ℕ) := by simp <;> omega
    have h₅ : b ∉ ({d} : Finset ℕ) := by simp <;> omega
    simp only [witnesses, Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁,
      small, Finset.card_insert_of_notMem h₃, Finset.card_insert_of_notMem h₄,
      Finset.card_insert_of_notMem h₅, Finset.card_singleton]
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
    simp only [q, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  rw [heq, Nat.add_sub_cancel]
  have hlarge : 69 * 69 ≤ 69 * q := Nat.mul_le_mul_left _ hq.le
  refine ⟨by omega, by decide, by omega, ?_, six_divisors (a := 3) (b := 23) (by decide) (by decide) (by decide) (by decide) (by decide) hq⟩
  exact le_trans (by decide : (3 + 3 : ℕ) ^ 6 ≤ 139 ^ 6 * (69 * 69))
    (Nat.mul_le_mul_left _ hlarge)

#print axioms rejected_progression

/-- Certificate row mod23_rootline_partial_r0_c11 fails R1 at shift two. -/
theorem rejected_progression_c11 (s : ℕ) :
    let n := 2520 * (1062347 * s + 508079)
    let k : ℕ := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧
      (k + 3) ^ 6 ≤ 139 ^ 6 * (n - k) ∧ k + 2 < σ 0 (n - k) := by
  dsimp only
  let q := 58198140 * s + 27833893
  have hq : 46 < q := lt_of_lt_of_le (by decide : 46 < 27833893) (Nat.le_add_left _ _)
  have heq : 2520 * (1062347 * s + 508079) = 46 * q + 2 := by
    simp only [q, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  rw [heq, Nat.add_sub_cancel]
  have hlarge : 46 * 46 ≤ 46 * q := Nat.mul_le_mul_left _ hq.le
  refine ⟨by omega, by decide, by omega, ?_, lt_trans (by decide : 2 + 2 < 5) (six_divisors (a := 2) (b := 23) (by decide) (by decide) (by decide) (by decide) (by decide) hq)⟩
  exact le_trans (by decide : (2 + 3 : ℕ) ^ 6 ≤ 139 ^ 6 * (46 * 46))
    (Nat.mul_le_mul_left _ hlarge)

#print axioms rejected_progression_c11

end Erdos647Certificate
