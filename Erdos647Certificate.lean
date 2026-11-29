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

/-- Verify the affine identities and R1 guard for one literal certificate row. -/
private theorem reject_row {A B k d a b alpha c : ℕ}
    (hslope : 2520*A = d*alpha) (hoff : 2520*B = d*c+k)
    (ha : 1 < a) (hab : a < b) (hb : b < d) (had : a ∣ d) (hbd : b ∣ d)
    (hc : d < c) (hn : 24 < d*c) (hk : 0 < k) (hbudget : k+2 ≤ 5)
    (hguard : (k+3)^6 ≤ 139^6*(d*c)) (s : ℕ) :
    let n := 2520*(A*s+B)
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  dsimp only
  let q := alpha*s+c
  have hcq : c ≤ q := Nat.le_add_left _ _
  have hm := Nat.mul_le_mul_left d hcq
  have heq : 2520*(A*s+B) = d*q+k := by
    simp only [q, Nat.mul_add, ← Nat.mul_assoc, hslope, hoff, Nat.add_assoc]
  rw [heq, Nat.add_sub_cancel]
  exact ⟨by omega, hk, by omega, hguard.trans (Nat.mul_le_mul_left _ hm),
    lt_of_le_of_lt hbudget (six_divisors ha hab hb had hbd (hc.trans_le hcq))⟩

/- Rows transcribed from closures_params.json at be657cf1b89aebb98bbb8117f29c0456a8435ac6.
Each theorem covers every natural parameter s. -/
/-- The divisors 1, a, d and q are distinct when 1 < a < d < q. -/
theorem four_divisors {a d q : ℕ} (ha : 1 < a) (had : a < d) (hdq : d < q)
    (hdiv : a ∣ d) : 3 < σ 0 (d*q) := by
  rw [sigma_zero_apply]
  have hp : 0 < d*q := Nat.mul_pos (by omega) (by omega)
  let witnesses : Finset ℕ := {1,a,d,q}
  have hsub : witnesses ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, hp.ne'⟩
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst x
    · exact one_dvd _
    · exact dvd_trans hdiv (dvd_mul_right d q)
    · exact dvd_mul_right d q
    · exact dvd_mul_left q d
  have hc : witnesses.card = 4 := by
    have h₁ : 1 ∉ ({a,d,q} : Finset ℕ) := by simp <;> omega
    have h₂ : a ∉ ({d,q} : Finset ℕ) := by simp <;> omega
    have h₃ : d ∉ ({q} : Finset ℕ) := by simp <;> omega
    simp only [witnesses, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
      Finset.card_insert_of_notMem h₃, Finset.card_singleton]
  have := Finset.card_le_card hsub
  omega

private theorem reject_shift_one {A B d a alpha c : ℕ}
    (hslope : 2520*A = d*alpha) (hoff : 2520*B = d*c+1)
    (ha : 1 < a) (had : a < d) (hdiv : a ∣ d) (hc : d < c)
    (hn : 24 < d*c) (hguard : 4^6 ≤ 139^6*(d*c)) (s : ℕ) :
    let n := 2520*(A*s+B)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  dsimp only
  let q := alpha*s+c
  have hcq : c ≤ q := Nat.le_add_left _ _
  have hm := Nat.mul_le_mul_left d hcq
  have heq : 2520*(A*s+B) = d*q+1 := by
    simp only [q, Nat.mul_add, ← Nat.mul_assoc, hslope, hoff, Nat.add_assoc]
  rw [heq, Nat.add_sub_cancel]
  exact ⟨by omega, by decide, by omega, hguard.trans (Nat.mul_le_mul_left _ hm),
    four_divisors ha had (hc.trans_le hcq) hdiv⟩

#print axioms four_divisors

/-- All divisors of d remain divisors of d*q, and q is a new one. -/
theorem divisor_count_lt_mul {d q : ℕ} (hd : 0 < d) (hq : d < q) :
    σ 0 d < σ 0 (d*q) := by
  simp only [sigma_zero_apply]
  have hp := Nat.mul_pos hd (hd.trans hq)
  have hnew : q ∉ d.divisors := fun h =>
    (Nat.not_le_of_lt hq) (Nat.le_of_dvd hd (Nat.mem_divisors.mp h).1)
  have hsub : insert q d.divisors ⊆ (d*q).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x; exact Nat.mem_divisors.mpr ⟨dvd_mul_left q d, hp.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp h).1 (dvd_mul_right d q), hp.ne'⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnew] at h
  omega

private theorem reject_shift_four {A B alpha c : ℕ}
    (hslope : 2520*A = 92*alpha) (hoff : 2520*B = 92*c+4) (hc : 92 < c) (s : ℕ) :
    let n := 2520*(A*s+B)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  dsimp only
  let q := alpha*s+c
  have hq := hc.trans_le (show c ≤ q from Nat.le_add_left _ _)
  have heq : 2520*(A*s+B) = 92*q+4 := by
    simp only [q, Nat.mul_add, ← Nat.mul_assoc, hslope, hoff, Nat.add_assoc]
  rw [heq, Nat.add_sub_cancel]
  have hm := Nat.mul_le_mul_left 92 hq.le
  have hcount : σ 0 92 = 6 := by rw [sigma_zero_apply]; decide
  refine ⟨by omega, by decide, by omega, ?_, hcount ▸ divisor_count_lt_mul (by decide : 0 < 92) hq⟩
  exact le_trans (by decide : (7 : ℕ)^6 ≤ 139^6*(92*92)) (Nat.mul_le_mul_left _ hm)

#print axioms divisor_count_lt_mul

namespace Batch

theorem mod23_rootline_partial_r0_c5 (s : ℕ) :
    let n := 2520*(1062347*s+230945)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 8434513) <;> decide

theorem mod23_rootline_partial_r0_c11 (s : ℕ) :
    let n := 2520*(1062347*s+508079)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 27833893) <;> decide

theorem mod23_rootline_partial_r858_c5 (s : ℕ) :
    let n := 2520*(1062347*s+231803)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 12698773) <;> decide

theorem mod23_rootline_partial_r858_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1017016)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 37143193) <;> decide

theorem mod23_rootline_partial_r1287_c2 (s : ℕ) :
    let n := 2520*(1062347*s+93665)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 5131213) <;> decide

theorem mod23_rootline_partial_r1287_c19 (s : ℕ) :
    let n := 2520*(1062347*s+878878)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 32098153) <;> decide

theorem mod23_rootline_partial_r1716_c16 (s : ℕ) :
    let n := 2520*(1062347*s+740740)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 27053113) <;> decide

theorem mod23_rootline_partial_r1716_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1017874)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 55761793) <;> decide

theorem mod23_rootline_partial_r2431_c11 (s : ℕ) :
    let n := 2520*(1062347*s+510510)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 18644713) <;> decide

theorem mod23_rootline_partial_r2431_c17 (s : ℕ) :
    let n := 2520*(1062347*s+787644)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 43149193) <;> decide

theorem mod23_rootline_partial_r2574_c10 (s : ℕ) :
    let n := 2520*(1062347*s+464464)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 16963033) <;> decide

theorem mod23_rootline_partial_r2574_c16 (s : ℕ) :
    let n := 2520*(1062347*s+741598)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 40626673) <;> decide

theorem mod23_rootline_partial_r4862_c0 (s : ℕ) :
    let n := 2520*(1062347*s+4862)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 266353) <;> decide

theorem mod23_rootline_partial_r4862_c17 (s : ℕ) :
    let n := 2520*(1062347*s+790075)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 28854913) <;> decide

theorem mod23_rootline_partial_r5291_c14 (s : ℕ) :
    let n := 2520*(1062347*s+651937)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 23809873) <;> decide

theorem mod23_rootline_partial_r5291_c20 (s : ℕ) :
    let n := 2520*(1062347*s+929071)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 50896933) <;> decide

theorem mod23_rootline_partial_r6149_c8 (s : ℕ) :
    let n := 2520*(1062347*s+375661)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 13719793) <;> decide

theorem mod23_rootline_partial_r6149_c14 (s : ℕ) :
    let n := 2520*(1062347*s+652795)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 35761813) <;> decide

theorem mod23_rootline_partial_r8151_c0 (s : ℕ) :
    let n := 2520*(1062347*s+8151)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 446533) <;> decide

theorem mod23_rootline_partial_r8151_c17 (s : ℕ) :
    let n := 2520*(1062347*s+793364)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 28975033) <;> decide

theorem mod23_rootline_partial_r9009_c11 (s : ℕ) :
    let n := 2520*(1062347*s+517088)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 18884953) <;> decide

theorem mod23_rootline_partial_r9009_c17 (s : ℕ) :
    let n := 2520*(1062347*s+794222)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 43509553) <;> decide

theorem mod23_rootline_partial_r9867_c5 (s : ℕ) :
    let n := 2520*(1062347*s+240812)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 8794873) <;> decide

theorem mod23_rootline_partial_r9867_c11 (s : ℕ) :
    let n := 2520*(1062347*s+517946)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 28374433) <;> decide

theorem mod23_rootline_partial_r10582_c0 (s : ℕ) :
    let n := 2520*(1062347*s+10582)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 386473) <;> decide

theorem mod23_rootline_partial_r10582_c6 (s : ℕ) :
    let n := 2520*(1062347*s+287716)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 15761833) <;> decide

theorem mod23_rootline_partial_r12155_c12 (s : ℕ) :
    let n := 2520*(1062347*s+566423)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 20686753) <;> decide

theorem mod23_rootline_partial_r12155_c18 (s : ℕ) :
    let n := 2520*(1062347*s+843557)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 46212253) <;> decide

theorem mod23_rootline_partial_r12584_c9 (s : ℕ) :
    let n := 2520*(1062347*s+428285)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 15641713) <;> decide

theorem mod23_rootline_partial_r12584_c15 (s : ℕ) :
    let n := 2520*(1062347*s+705419)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 38644693) <;> decide

theorem mod23_rootline_partial_r13013_c6 (s : ℕ) :
    let n := 2520*(1062347*s+290147)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 10596673) <;> decide

theorem mod23_rootline_partial_r13013_c12 (s : ℕ) :
    let n := 2520*(1062347*s+567281)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 31077133) <;> decide

theorem mod23_rootline_partial_r13442_c3 (s : ℕ) :
    let n := 2520*(1062347*s+152009)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 5551633) <;> decide

theorem mod23_rootline_partial_r13442_c9 (s : ℕ) :
    let n := 2520*(1062347*s+429143)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 23509573) <;> decide

theorem mod23_rootline_partial_r16302_c6 (s : ℕ) :
    let n := 2520*(1062347*s+293436)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 10716793) <;> decide

theorem mod23_rootline_partial_r16302_c12 (s : ℕ) :
    let n := 2520*(1062347*s+570570)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 31257313) <;> decide

theorem mod23_rootline_partial_r17017_c1 (s : ℕ) :
    let n := 2520*(1062347*s+63206)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 2308393) <;> decide

theorem mod23_rootline_partial_r17017_c7 (s : ℕ) :
    let n := 2520*(1062347*s+340340)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 18644713) <;> decide

theorem mod23_rootline_partial_r17160_c0 (s : ℕ) :
    let n := 2520*(1062347*s+17160)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 626713) <;> decide

theorem mod23_rootline_partial_r17160_c6 (s : ℕ) :
    let n := 2520*(1062347*s+294294)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 16122193) <;> decide

theorem mod23_rootline_partial_r18733_c12 (s : ℕ) :
    let n := 2520*(1062347*s+573001)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 20926993) <;> decide

theorem mod23_rootline_partial_r18733_c18 (s : ℕ) :
    let n := 2520*(1062347*s+850135)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 46572613) <;> decide

theorem mod23_rootline_partial_r19877_c4 (s : ℕ) :
    let n := 2520*(1062347*s+204633)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 7473553) <;> decide

theorem mod23_rootline_partial_r19877_c10 (s : ℕ) :
    let n := 2520*(1062347*s+481767)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 26392453) <;> decide

theorem mod23_rootline_partial_r20306_c1 (s : ℕ) :
    let n := 2520*(1062347*s+66495)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 2428513) <;> decide

theorem mod23_rootline_partial_r20306_c7 (s : ℕ) :
    let n := 2520*(1062347*s+343629)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 18824893) <;> decide

theorem mod23_rootline_partial_r20735_c4 (s : ℕ) :
    let n := 2520*(1062347*s+205491)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 11257333) <;> decide

theorem mod23_rootline_partial_r20735_c21 (s : ℕ) :
    let n := 2520*(1062347*s+990704)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 36182233) <;> decide

theorem mod23_rootline_partial_r21164_c1 (s : ℕ) :
    let n := 2520*(1062347*s+67353)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 3689773) <;> decide

theorem mod23_rootline_partial_r21164_c18 (s : ℕ) :
    let n := 2520*(1062347*s+852566)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 31137193) <;> decide

theorem mod23_rootline_partial_r24310_c2 (s : ℕ) :
    let n := 2520*(1062347*s+116688)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 6392473) <;> decide

theorem mod23_rootline_partial_r24310_c19 (s : ℕ) :
    let n := 2520*(1062347*s+901901)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 32938993) <;> decide

theorem mod23_rootline_partial_r24453_c1 (s : ℕ) :
    let n := 2520*(1062347*s+70642)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 3869953) <;> decide

theorem mod23_rootline_partial_r24453_c18 (s : ℕ) :
    let n := 2520*(1062347*s+855855)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 31257313) <;> decide

theorem mod23_rootline_partial_r25168_c13 (s : ℕ) :
    let n := 2520*(1062347*s+625625)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 22848913) <;> decide

theorem mod23_rootline_partial_r25168_c19 (s : ℕ) :
    let n := 2520*(1062347*s+902759)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 49455493) <;> decide

theorem mod23_rootline_partial_r27170_c5 (s : ℕ) :
    let n := 2520*(1062347*s+258115)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 14140213) <;> decide

theorem mod23_rootline_partial_r27170_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1043328)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 38104153) <;> decide

theorem mod23_rootline_partial_r28028_c16 (s : ℕ) :
    let n := 2520*(1062347*s+767052)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 28014073) <;> decide

theorem mod23_rootline_partial_r28028_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1044186)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 57203233) <;> decide

theorem mod23_rootline_partial_r28457_c13 (s : ℕ) :
    let n := 2520*(1062347*s+628914)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 22969033) <;> decide

theorem mod23_rootline_partial_r28457_c19 (s : ℕ) :
    let n := 2520*(1062347*s+906048)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 49635673) <;> decide

theorem mod23_rootline_partial_r29315_c7 (s : ℕ) :
    let n := 2520*(1062347*s+352638)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 12878953) <;> decide

theorem mod23_rootline_partial_r29315_c13 (s : ℕ) :
    let n := 2520*(1062347*s+629772)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 34500553) <;> decide

theorem mod23_rootline_partial_r29601_c5 (s : ℕ) :
    let n := 2520*(1062347*s+260546)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 9515593) <;> decide

theorem mod23_rootline_partial_r29601_c11 (s : ℕ) :
    let n := 2520*(1062347*s+537680)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 29455513) <;> decide

theorem mod23_rootline_partial_r31603_c14 (s : ℕ) :
    let n := 2520*(1062347*s+678249)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 24770833) <;> decide

theorem mod23_rootline_partial_r31603_c20 (s : ℕ) :
    let n := 2520*(1062347*s+955383)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 52338373) <;> decide

theorem mod23_rootline_partial_r32032_c11 (s : ℕ) :
    let n := 2520*(1062347*s+540111)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 19725793) <;> decide

theorem mod23_rootline_partial_r32032_c17 (s : ℕ) :
    let n := 2520*(1062347*s+817245)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 44770813) <;> decide

theorem mod23_rootline_partial_r32461_c8 (s : ℕ) :
    let n := 2520*(1062347*s+401973)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 14680753) <;> decide

theorem mod23_rootline_partial_r32461_c14 (s : ℕ) :
    let n := 2520*(1062347*s+679107)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 37203253) <;> decide

theorem mod23_rootline_partial_r35321_c11 (s : ℕ) :
    let n := 2520*(1062347*s+543400)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 19845913) <;> decide

theorem mod23_rootline_partial_r35321_c17 (s : ℕ) :
    let n := 2520*(1062347*s+820534)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 44950993) <;> decide

theorem mod23_rootline_partial_r36608_c2 (s : ℕ) :
    let n := 2520*(1062347*s+128986)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 4710793) <;> decide

theorem mod23_rootline_partial_r36608_c8 (s : ℕ) :
    let n := 2520*(1062347*s+406120)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 22248313) <;> decide

theorem mod23_rootline_partial_r37752_c0 (s : ℕ) :
    let n := 2520*(1062347*s+37752)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 2068153) <;> decide

theorem mod23_rootline_partial_r37752_c17 (s : ℕ) :
    let n := 2520*(1062347*s+822965)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 30056113) <;> decide

theorem mod23_rootline_partial_r38896_c9 (s : ℕ) :
    let n := 2520*(1062347*s+454597)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 16602673) <;> decide

theorem mod23_rootline_partial_r38896_c15 (s : ℕ) :
    let n := 2520*(1062347*s+731731)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 40086133) <;> decide

theorem mod23_rootline_partial_r44187_c1 (s : ℕ) :
    let n := 2520*(1062347*s+90376)
    let k := 2
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 46) (a := 2) (b := 23) (alpha := 58198140) (c := 4951033) <;> decide

theorem mod23_rootline_partial_r44187_c18 (s : ℕ) :
    let n := 2520*(1062347*s+875589)
    let k := 3
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply reject_row (d := 69) (a := 3) (b := 23) (alpha := 38798760) (c := 31978033) <;> decide

#print axioms mod23_rootline_partial_r44187_c18
theorem mod529_rootline_partial_r0_s40 (s : ℕ) :
    let n := 2520*(24433981*s+1847560)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 8801231) <;> decide

theorem mod529_rootline_partial_r858_s379 (s : ℕ) :
    let n := 2520*(24433981*s+17506489)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 83395751) <;> decide

theorem mod529_rootline_partial_r1287_s284 (s : ℕ) :
    let n := 2520*(24433981*s+13118963)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 62494871) <;> decide

theorem mod529_rootline_partial_r1716_s189 (s : ℕ) :
    let n := 2520*(24433981*s+8731437)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 41593991) <;> decide

theorem mod529_rootline_partial_r2431_s207 (s : ℕ) :
    let n := 2520*(24433981*s+9563554)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 45557951) <;> decide

theorem mod529_rootline_partial_r2574_s528 (s : ℕ) :
    let n := 2520*(24433981*s+24390366)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 116188511) <;> decide

theorem mod529_rootline_partial_r4862_s374 (s : ℕ) :
    let n := 2520*(24433981*s+17279548)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 82314671) <;> decide

theorem mod529_rootline_partial_r5291_s279 (s : ℕ) :
    let n := 2520*(24433981*s+12892022)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 61413791) <;> decide

theorem mod529_rootline_partial_r6149_s89 (s : ℕ) :
    let n := 2520*(24433981*s+4116970)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 19612031) <;> decide

theorem mod529_rootline_partial_r8151_s351 (s : ℕ) :
    let n := 2520*(24433981*s+16220490)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 77269631) <;> decide

theorem mod529_rootline_partial_r9009_s161 (s : ℕ) :
    let n := 2520*(24433981*s+7445438)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 35467871) <;> decide

theorem mod529_rootline_partial_r9867_s500 (s : ℕ) :
    let n := 2520*(24433981*s+23104367)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 110062391) <;> decide

theorem mod529_rootline_partial_r10582_s518 (s : ℕ) :
    let n := 2520*(24433981*s+23936484)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 114026351) <;> decide

theorem mod529_rootline_partial_r12155_s346 (s : ℕ) :
    let n := 2520*(24433981*s+15993549)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 76188551) <;> decide

theorem mod529_rootline_partial_r12584_s251 (s : ℕ) :
    let n := 2520*(24433981*s+11606023)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 55287671) <;> decide

theorem mod529_rootline_partial_r13013_s156 (s : ℕ) :
    let n := 2520*(24433981*s+7218497)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 34386791) <;> decide

theorem mod529_rootline_partial_r13442_s61 (s : ℕ) :
    let n := 2520*(24433981*s+2830971)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 13485911) <;> decide

theorem mod529_rootline_partial_r16302_s133 (s : ℕ) :
    let n := 2520*(24433981*s+6159439)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 29341751) <;> decide

theorem mod529_rootline_partial_r17017_s151 (s : ℕ) :
    let n := 2520*(24433981*s+6991556)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 33305711) <;> decide

theorem mod529_rootline_partial_r17160_s472 (s : ℕ) :
    let n := 2520*(24433981*s+21818368)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 103936271) <;> decide

theorem mod529_rootline_partial_r18733_s300 (s : ℕ) :
    let n := 2520*(24433981*s+13875433)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 66098471) <;> decide

theorem mod529_rootline_partial_r19877_s223 (s : ℕ) :
    let n := 2520*(24433981*s+10320024)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 49161551) <;> decide

theorem mod529_rootline_partial_r20306_s128 (s : ℕ) :
    let n := 2520*(24433981*s+5932498)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 28260671) <;> decide

theorem mod529_rootline_partial_r20735_s33 (s : ℕ) :
    let n := 2520*(24433981*s+1544972)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 7359791) <;> decide

theorem mod529_rootline_partial_r21164_s467 (s : ℕ) :
    let n := 2520*(24433981*s+21591427)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 102855191) <;> decide

theorem mod529_rootline_partial_r24310_s123 (s : ℕ) :
    let n := 2520*(24433981*s+5705557)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 27179591) <;> decide

theorem mod529_rootline_partial_r24453_s444 (s : ℕ) :
    let n := 2520*(24433981*s+20532369)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 97810151) <;> decide

theorem mod529_rootline_partial_r25168_s462 (s : ℕ) :
    let n := 2520*(24433981*s+21364486)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 101774111) <;> decide

theorem mod529_rootline_partial_r27170_s195 (s : ℕ) :
    let n := 2520*(24433981*s+9034025)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 43035431) <;> decide

theorem mod529_rootline_partial_r28028_s5 (s : ℕ) :
    let n := 2520*(24433981*s+258973)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 1233671) <;> decide

theorem mod529_rootline_partial_r28457_s439 (s : ℕ) :
    let n := 2520*(24433981*s+20305428)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 96729071) <;> decide

theorem mod529_rootline_partial_r29315_s249 (s : ℕ) :
    let n := 2520*(24433981*s+11530376)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 54927311) <;> decide

theorem mod529_rootline_partial_r29601_s362 (s : ℕ) :
    let n := 2520*(24433981*s+16750019)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 79792151) <;> decide

theorem mod529_rootline_partial_r31603_s95 (s : ℕ) :
    let n := 2520*(24433981*s+4419558)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 21053471) <;> decide

theorem mod529_rootline_partial_r32032_s0 (s : ℕ) :
    let n := 2520*(24433981*s+32032)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 152591) <;> decide

theorem mod529_rootline_partial_r32461_s434 (s : ℕ) :
    let n := 2520*(24433981*s+20078487)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 95647991) <;> decide

theorem mod529_rootline_partial_r35321_s506 (s : ℕ) :
    let n := 2520*(24433981*s+23406955)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 111503831) <;> decide

theorem mod529_rootline_partial_r36608_s221 (s : ℕ) :
    let n := 2520*(24433981*s+10244377)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 48801191) <;> decide

theorem mod529_rootline_partial_r37752_s144 (s : ℕ) :
    let n := 2520*(24433981*s+6688968)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 31864271) <;> decide

theorem mod529_rootline_partial_r38896_s67 (s : ℕ) :
    let n := 2520*(24433981*s+3133559)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 14927351) <;> decide

theorem mod529_rootline_partial_r44187_s306 (s : ℕ) :
    let n := 2520*(24433981*s+14178021)
    24 < n ∧ 0 < (1 : ℕ) ∧ 1 ≤ n ∧ 4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  apply reject_shift_one (d := 529) (a := 23) (alpha := 116396280) (c := 67539911) <;> decide

#print axioms mod529_rootline_partial_r44187_s306
theorem mod23_rootline_partial_r0_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1016158)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 27833893) <;> decide

theorem mod23_rootline_partial_r858_c16 (s : ℕ) :
    let n := 2520*(1062347*s+739882)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 20266333) <;> decide

theorem mod23_rootline_partial_r1287_c13 (s : ℕ) :
    let n := 2520*(1062347*s+601744)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 16482553) <;> decide

theorem mod23_rootline_partial_r1716_c10 (s : ℕ) :
    let n := 2520*(1062347*s+463606)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 12698773) <;> decide

theorem mod23_rootline_partial_r2431_c5 (s : ℕ) :
    let n := 2520*(1062347*s+233376)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 6392473) <;> decide

theorem mod23_rootline_partial_r2574_c4 (s : ℕ) :
    let n := 2520*(1062347*s+187330)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 5131213) <;> decide

theorem mod23_rootline_partial_r4862_c11 (s : ℕ) :
    let n := 2520*(1062347*s+512941)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 14050123) <;> decide

theorem mod23_rootline_partial_r5291_c8 (s : ℕ) :
    let n := 2520*(1062347*s+374803)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 10266343) <;> decide

theorem mod23_rootline_partial_r6149_c2 (s : ℕ) :
    let n := 2520*(1062347*s+98527)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 2698783) <;> decide

theorem mod23_rootline_partial_r8151_c11 (s : ℕ) :
    let n := 2520*(1062347*s+516230)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 14140213) <;> decide

theorem mod23_rootline_partial_r9009_c5 (s : ℕ) :
    let n := 2520*(1062347*s+239954)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 6572653) <;> decide

theorem mod23_rootline_partial_r9867_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1026025)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 28104163) <;> decide

theorem mod23_rootline_partial_r10582_c17 (s : ℕ) :
    let n := 2520*(1062347*s+795795)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 21797863) <;> decide

theorem mod23_rootline_partial_r12155_c6 (s : ℕ) :
    let n := 2520*(1062347*s+289289)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 7924003) <;> decide

theorem mod23_rootline_partial_r12584_c3 (s : ℕ) :
    let n := 2520*(1062347*s+151151)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 4140223) <;> decide

theorem mod23_rootline_partial_r13013_c0 (s : ℕ) :
    let n := 2520*(1062347*s+13013)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 356443) <;> decide

theorem mod23_rootline_partial_r13442_c20 (s : ℕ) :
    let n := 2520*(1062347*s+937222)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 25671733) <;> decide

theorem mod23_rootline_partial_r16302_c0 (s : ℕ) :
    let n := 2520*(1062347*s+16302)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 446533) <;> decide

theorem mod23_rootline_partial_r17017_c18 (s : ℕ) :
    let n := 2520*(1062347*s+848419)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 23239303) <;> decide

theorem mod23_rootline_partial_r17160_c17 (s : ℕ) :
    let n := 2520*(1062347*s+802373)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 21978043) <;> decide

theorem mod23_rootline_partial_r18733_c6 (s : ℕ) :
    let n := 2520*(1062347*s+295867)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 8104183) <;> decide

theorem mod23_rootline_partial_r19877_c21 (s : ℕ) :
    let n := 2520*(1062347*s+989846)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 27113173) <;> decide

theorem mod23_rootline_partial_r20306_c18 (s : ℕ) :
    let n := 2520*(1062347*s+851708)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 23329393) <;> decide

theorem mod23_rootline_partial_r20735_c15 (s : ℕ) :
    let n := 2520*(1062347*s+713570)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 19545613) <;> decide

theorem mod23_rootline_partial_r21164_c12 (s : ℕ) :
    let n := 2520*(1062347*s+575432)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 15761833) <;> decide

theorem mod23_rootline_partial_r24310_c13 (s : ℕ) :
    let n := 2520*(1062347*s+624767)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 17113183) <;> decide

theorem mod23_rootline_partial_r24453_c12 (s : ℕ) :
    let n := 2520*(1062347*s+578721)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 15851923) <;> decide

theorem mod23_rootline_partial_r25168_c7 (s : ℕ) :
    let n := 2520*(1062347*s+348491)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 9545623) <;> decide

theorem mod23_rootline_partial_r27170_c16 (s : ℕ) :
    let n := 2520*(1062347*s+766194)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 20987053) <;> decide

theorem mod23_rootline_partial_r28028_c10 (s : ℕ) :
    let n := 2520*(1062347*s+489918)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 13419493) <;> decide

theorem mod23_rootline_partial_r28457_c7 (s : ℕ) :
    let n := 2520*(1062347*s+351780)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 9635713) <;> decide

theorem mod23_rootline_partial_r29315_c1 (s : ℕ) :
    let n := 2520*(1062347*s+75504)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 2068153) <;> decide

theorem mod23_rootline_partial_r29601_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1045759)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 28644703) <;> decide

theorem mod23_rootline_partial_r31603_c8 (s : ℕ) :
    let n := 2520*(1062347*s+401115)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 10987063) <;> decide

theorem mod23_rootline_partial_r32032_c5 (s : ℕ) :
    let n := 2520*(1062347*s+262977)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 7203283) <;> decide

theorem mod23_rootline_partial_r32461_c2 (s : ℕ) :
    let n := 2520*(1062347*s+124839)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 3419503) <;> decide

theorem mod23_rootline_partial_r35321_c5 (s : ℕ) :
    let n := 2520*(1062347*s+266266)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 7293373) <;> decide

theorem mod23_rootline_partial_r36608_c19 (s : ℕ) :
    let n := 2520*(1062347*s+914199)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 25041103) <;> decide

theorem mod23_rootline_partial_r37752_c11 (s : ℕ) :
    let n := 2520*(1062347*s+545831)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 14951023) <;> decide

theorem mod23_rootline_partial_r38896_c3 (s : ℕ) :
    let n := 2520*(1062347*s+177463)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 4860943) <;> decide

theorem mod23_rootline_partial_r44187_c12 (s : ℕ) :
    let n := 2520*(1062347*s+598455)
    24 < n ∧ 0 < (4 : ℕ) ∧ 4 ≤ n ∧ 7^6 ≤ 139^6*(n-4) ∧ 6 < σ 0 (n-4) := by
  apply reject_shift_four (alpha := 29099070) (c := 16392463) <;> decide

#print axioms mod23_rootline_partial_r44187_c12
end Batch
end Erdos647Certificate
