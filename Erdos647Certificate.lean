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

/-- Two disjoint families of divisors: unscaled small factors and scaled large factors. -/
theorem paired_divisors {d q lo hi : ℕ} (S T : Finset ℕ) (hd : 0 < d) (hq : 0 < q)
    (hs : ∀ x ∈ S, x ∣ d ∧ x ≤ lo) (ht : ∀ x ∈ T, x ∣ d ∧ hi ≤ x)
    (hsep : lo < hi*q) : S.card + T.card ≤ σ 0 (d*q) := by
  let e : ℕ ↪ ℕ := ⟨fun x => x*q, fun _ _ h => Nat.eq_of_mul_eq_mul_right hq h⟩
  have hn := (Nat.mul_pos hd hq).ne'
  have hdis : Disjoint S (T.map e) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'
    exact (not_lt_of_ge (hs _ hx).2) (hsep.trans_le (Nat.mul_le_mul_right q (ht _ hy).2))
  have hu : S ∪ T.map e ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, hn⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact dvd_trans (hs _ h).1 (dvd_mul_right d q)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
      exact mul_dvd_mul (ht _ hy).1 (dvd_refl q)
  simpa only [Finset.card_union_of_disjoint hdis, Finset.card_map, sigma_zero_apply]
    using Finset.card_le_card hu

private theorem paired_row {A B k d alpha c floor : ℕ}
    (hslope : 2520*A = d*alpha) (hoff : 2520*B = d*c+k)
    (hc : floor ≤ c) (hn : 24 < d*floor) (hk : 0 < k)
    (hguard : (k+3)^6 ≤ 139^6*(d*floor))
    (hcount : ∀ q ≥ floor, k+2 < σ 0 (d*q)) (s : ℕ) :
    let n := 2520*(A*s+B)
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  dsimp only
  let q := alpha*s+c
  have hq := hc.trans (show c ≤ q from Nat.le_add_left _ _)
  have hm := Nat.mul_le_mul_left d hq
  have heq : 2520*(A*s+B) = d*q+k := by
    simp only [q, Nat.mul_add, ← Nat.mul_assoc, hslope, hoff, Nat.add_assoc]
  rw [heq, Nat.add_sub_cancel]
  exact ⟨by omega, hk, by omega, hguard.trans (Nat.mul_le_mul_left _ hm), hcount q hq⟩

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
private theorem bound_138 (q : ℕ) (hq : 386473 ≤ q) : 6+2 < σ 0 (138*q) := by
  let S : Finset ℕ := {1, 2, 3, 6, 23}
  let T : Finset ℕ := {6, 23, 46, 69, 138}
  have bound := paired_divisors (d := 138) (q := q) (lo := 23) (hi := 6) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 6+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r0_c10 (s : ℕ) :
    let n := 2520*(1062347*s+461890)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 8434513) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r858_c4 (s : ℕ) :
    let n := 2520*(1062347*s+185614)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 3389473) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r1287_c1 (s : ℕ) :
    let n := 2520*(1062347*s+47476)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 866953) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r1716_c21 (s : ℕ) :
    let n := 2520*(1062347*s+971685)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 17743813) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r2431_c16 (s : ℕ) :
    let n := 2520*(1062347*s+741455)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 13539613) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r2574_c15 (s : ℕ) :
    let n := 2520*(1062347*s+695409)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 12698773) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r4862_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1021020)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 18644713) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r5291_c19 (s : ℕ) :
    let n := 2520*(1062347*s+882882)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 16122193) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r6149_c13 (s : ℕ) :
    let n := 2520*(1062347*s+606606)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 11077153) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r8151_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1024309)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 18704773) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r9009_c16 (s : ℕ) :
    let n := 2520*(1062347*s+748033)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 13659733) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r9867_c10 (s : ℕ) :
    let n := 2520*(1062347*s+471757)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 8614693) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r10582_c5 (s : ℕ) :
    let n := 2520*(1062347*s+241527)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 4410493) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r12155_c17 (s : ℕ) :
    let n := 2520*(1062347*s+797368)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 14560633) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r12584_c14 (s : ℕ) :
    let n := 2520*(1062347*s+659230)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 12038113) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r13013_c11 (s : ℕ) :
    let n := 2520*(1062347*s+521092)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 9515593) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r13442_c8 (s : ℕ) :
    let n := 2520*(1062347*s+382954)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 6993073) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r16302_c11 (s : ℕ) :
    let n := 2520*(1062347*s+524381)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 9575653) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r17017_c6 (s : ℕ) :
    let n := 2520*(1062347*s+294151)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 5371453) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r17160_c5 (s : ℕ) :
    let n := 2520*(1062347*s+248105)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 4530613) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r18733_c17 (s : ℕ) :
    let n := 2520*(1062347*s+803946)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 14680753) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r19877_c9 (s : ℕ) :
    let n := 2520*(1062347*s+435578)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 7954033) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r20306_c6 (s : ℕ) :
    let n := 2520*(1062347*s+297440)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 5431513) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r20735_c3 (s : ℕ) :
    let n := 2520*(1062347*s+159302)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 2908993) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r21164_c0 (s : ℕ) :
    let n := 2520*(1062347*s+21164)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 386473) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r24310_c1 (s : ℕ) :
    let n := 2520*(1062347*s+70499)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 1287373) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r24453_c0 (s : ℕ) :
    let n := 2520*(1062347*s+24453)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 446533) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r25168_c18 (s : ℕ) :
    let n := 2520*(1062347*s+856570)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 15641713) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r27170_c4 (s : ℕ) :
    let n := 2520*(1062347*s+211926)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 3869953) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r28028_c21 (s : ℕ) :
    let n := 2520*(1062347*s+997997)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 18224293) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r28457_c18 (s : ℕ) :
    let n := 2520*(1062347*s+859859)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 15701773) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r29315_c12 (s : ℕ) :
    let n := 2520*(1062347*s+583583)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 10656733) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r29601_c10 (s : ℕ) :
    let n := 2520*(1062347*s+491491)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 8975053) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r31603_c19 (s : ℕ) :
    let n := 2520*(1062347*s+909194)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 16602673) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r32032_c16 (s : ℕ) :
    let n := 2520*(1062347*s+771056)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 14080153) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r32461_c13 (s : ℕ) :
    let n := 2520*(1062347*s+632918)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 11557633) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r35321_c16 (s : ℕ) :
    let n := 2520*(1062347*s+774345)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 14140213) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r36608_c7 (s : ℕ) :
    let n := 2520*(1062347*s+359931)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 6572653) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r37752_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1053910)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 19245313) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r38896_c14 (s : ℕ) :
    let n := 2520*(1062347*s+685542)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 12518593) (floor := 386473)
  all_goals first | exact bound_138 | decide

theorem mod23_rootline_partial_r44187_c0 (s : ℕ) :
    let n := 2520*(1062347*s+44187)
    let k := 6
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 138) (alpha := 19399380) (c := 806893) (floor := 386473)
  all_goals first | exact bound_138 | decide

private theorem bound_276 (q : ℕ) (hq : 56143 ≤ q) : 12+2 < σ 0 (276*q) := by
  let S : Finset ℕ := {1, 2, 3, 4, 6, 12, 23, 46}
  let T : Finset ℕ := {6, 12, 23, 46, 69, 92, 138, 276}
  have bound := paired_divisors (d := 276) (q := q) (lo := 46) (hi := 6) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 12+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r0_c20 (s : ℕ) :
    let n := 2520*(1062347*s+923780)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 8434513) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r858_c14 (s : ℕ) :
    let n := 2520*(1062347*s+647504)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 5911993) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r1287_c11 (s : ℕ) :
    let n := 2520*(1062347*s+509366)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 4650733) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r1716_c8 (s : ℕ) :
    let n := 2520*(1062347*s+371228)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 3389473) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r2431_c3 (s : ℕ) :
    let n := 2520*(1062347*s+140998)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 1287373) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r2574_c2 (s : ℕ) :
    let n := 2520*(1062347*s+94952)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 866953) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r4862_c9 (s : ℕ) :
    let n := 2520*(1062347*s+420563)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 3839923) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r5291_c6 (s : ℕ) :
    let n := 2520*(1062347*s+282425)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 2578663) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r6149_c0 (s : ℕ) :
    let n := 2520*(1062347*s+6149)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 56143) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r8151_c9 (s : ℕ) :
    let n := 2520*(1062347*s+423852)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 3869953) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r9009_c3 (s : ℕ) :
    let n := 2520*(1062347*s+147576)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 1347433) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r9867_c20 (s : ℕ) :
    let n := 2520*(1062347*s+933647)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 8524603) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r10582_c15 (s : ℕ) :
    let n := 2520*(1062347*s+703417)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 6422503) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r12155_c4 (s : ℕ) :
    let n := 2520*(1062347*s+196911)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 1797883) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r12584_c1 (s : ℕ) :
    let n := 2520*(1062347*s+58773)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 536623) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r13013_c21 (s : ℕ) :
    let n := 2520*(1062347*s+982982)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 8975053) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r13442_c18 (s : ℕ) :
    let n := 2520*(1062347*s+844844)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 7713793) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r16302_c21 (s : ℕ) :
    let n := 2520*(1062347*s+986271)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 9005083) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r17017_c16 (s : ℕ) :
    let n := 2520*(1062347*s+756041)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 6902983) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r17160_c15 (s : ℕ) :
    let n := 2520*(1062347*s+709995)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 6482563) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r18733_c4 (s : ℕ) :
    let n := 2520*(1062347*s+203489)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 1857943) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r19877_c19 (s : ℕ) :
    let n := 2520*(1062347*s+897468)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 8194273) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r20306_c16 (s : ℕ) :
    let n := 2520*(1062347*s+759330)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 6933013) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r20735_c13 (s : ℕ) :
    let n := 2520*(1062347*s+621192)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 5671753) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r21164_c10 (s : ℕ) :
    let n := 2520*(1062347*s+483054)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 4410493) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r24310_c11 (s : ℕ) :
    let n := 2520*(1062347*s+532389)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 4860943) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r24453_c10 (s : ℕ) :
    let n := 2520*(1062347*s+486343)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 4440523) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r25168_c5 (s : ℕ) :
    let n := 2520*(1062347*s+256113)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 2338423) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r27170_c14 (s : ℕ) :
    let n := 2520*(1062347*s+673816)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 6152233) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r28028_c8 (s : ℕ) :
    let n := 2520*(1062347*s+397540)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 3629713) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r28457_c5 (s : ℕ) :
    let n := 2520*(1062347*s+259402)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 2368453) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r29315_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1045473)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 9545623) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r29601_c20 (s : ℕ) :
    let n := 2520*(1062347*s+953381)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 8704783) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r31603_c6 (s : ℕ) :
    let n := 2520*(1062347*s+308737)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 2818903) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r32032_c3 (s : ℕ) :
    let n := 2520*(1062347*s+170599)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 1557643) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r32461_c0 (s : ℕ) :
    let n := 2520*(1062347*s+32461)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 296383) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r35321_c3 (s : ℕ) :
    let n := 2520*(1062347*s+173888)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 1587673) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r36608_c17 (s : ℕ) :
    let n := 2520*(1062347*s+821821)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 7503583) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r37752_c9 (s : ℕ) :
    let n := 2520*(1062347*s+453453)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 4140223) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r38896_c1 (s : ℕ) :
    let n := 2520*(1062347*s+85085)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 776863) (floor := 56143)
  all_goals first | exact bound_276 | decide

theorem mod23_rootline_partial_r44187_c10 (s : ℕ) :
    let n := 2520*(1062347*s+506077)
    let k := 12
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 276) (alpha := 9699690) (c := 4620703) (floor := 56143)
  all_goals first | exact bound_276 | decide

private theorem bound_2645 (q : ℕ) (hq : 224663 ≤ q) : 5+2 < σ 0 (2645*q) := by
  let S : Finset ℕ := {1, 5, 23, 115}
  let T : Finset ℕ := {23, 115, 529, 2645}
  have bound := paired_divisors (d := 2645) (q := q) (lo := 115) (hi := 23) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 5+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r0_s200 (s : ℕ) :
    let n := 2520*(24433981*s+9237800)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 8801231) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r858_s10 (s : ℕ) :
    let n := 2520*(24433981*s+462748)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 440879) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r1287_s444 (s : ℕ) :
    let n := 2520*(24433981*s+20509203)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 19539959) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r1716_s349 (s : ℕ) :
    let n := 2520*(24433981*s+16121677)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 15359783) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r2431_s367 (s : ℕ) :
    let n := 2520*(24433981*s+16953794)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 16152575) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r4862_s5 (s : ℕ) :
    let n := 2520*(24433981*s+235807)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 224663) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r5291_s439 (s : ℕ) :
    let n := 2520*(24433981*s+20282262)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 19323743) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r6149_s249 (s : ℕ) :
    let n := 2520*(24433981*s+11507210)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 10963391) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r8151_s511 (s : ℕ) :
    let n := 2520*(24433981*s+23610730)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 22494911) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r9009_s321 (s : ℕ) :
    let n := 2520*(24433981*s+14835678)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 14134559) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r10582_s149 (s : ℕ) :
    let n := 2520*(24433981*s+6892743)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 6566999) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r12155_s506 (s : ℕ) :
    let n := 2520*(24433981*s+23383789)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 22278695) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r12584_s411 (s : ℕ) :
    let n := 2520*(24433981*s+18996263)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 18098519) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r13013_s316 (s : ℕ) :
    let n := 2520*(24433981*s+14608737)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 13918343) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r13442_s221 (s : ℕ) :
    let n := 2520*(24433981*s+10221211)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 9738167) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r16302_s293 (s : ℕ) :
    let n := 2520*(24433981*s+13549679)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 12909335) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r17017_s311 (s : ℕ) :
    let n := 2520*(24433981*s+14381796)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 13702127) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r18733_s460 (s : ℕ) :
    let n := 2520*(24433981*s+21265673)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 20260679) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r19877_s383 (s : ℕ) :
    let n := 2520*(24433981*s+17710264)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 16873295) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r20306_s288 (s : ℕ) :
    let n := 2520*(24433981*s+13322738)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 12693119) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r20735_s193 (s : ℕ) :
    let n := 2520*(24433981*s+8935212)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 8512943) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r21164_s98 (s : ℕ) :
    let n := 2520*(24433981*s+4547686)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 4332767) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r24310_s283 (s : ℕ) :
    let n := 2520*(24433981*s+13095797)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 12476903) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r25168_s93 (s : ℕ) :
    let n := 2520*(24433981*s+4320745)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 4116551) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r27170_s355 (s : ℕ) :
    let n := 2520*(24433981*s+16424265)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 15648071) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r28028_s165 (s : ℕ) :
    let n := 2520*(24433981*s+7649213)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 7287719) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r28457_s70 (s : ℕ) :
    let n := 2520*(24433981*s+3261687)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 3107543) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r29601_s522 (s : ℕ) :
    let n := 2520*(24433981*s+24140259)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 22999415) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r31603_s255 (s : ℕ) :
    let n := 2520*(24433981*s+11809798)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 11251679) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r32032_s160 (s : ℕ) :
    let n := 2520*(24433981*s+7422272)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 7071503) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r32461_s65 (s : ℕ) :
    let n := 2520*(24433981*s+3034746)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 2891327) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r35321_s137 (s : ℕ) :
    let n := 2520*(24433981*s+6363214)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 6062495) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r37752_s304 (s : ℕ) :
    let n := 2520*(24433981*s+14079208)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 13413839) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r38896_s227 (s : ℕ) :
    let n := 2520*(24433981*s+10523799)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 10026455) (floor := 224663)
  all_goals first | exact bound_2645 | decide

theorem mod529_rootline_partial_r44187_s466 (s : ℕ) :
    let n := 2520*(24433981*s+21568261)
    let k := 5
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 2645) (alpha := 23279256) (c := 20548967) (floor := 224663)
  all_goals first | exact bound_2645 | decide

private theorem bound_3059 (q : ℕ) (hq : 176587 ≤ q) : 7+2 < σ 0 (3059*q) := by
  let S : Finset ℕ := {1, 7, 19, 23, 133}
  let T : Finset ℕ := {23, 133, 161, 437, 3059}
  have bound := paired_divisors (d := 3059) (q := q) (lo := 133) (hi := 23) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 7+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r2431_c10 (s : ℕ) :
    let n := 2520*(1062347*s+464321)
    let k := 7
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3059) (alpha := 875160) (c := 382507) (floor := 176587)
  all_goals first | exact bound_3059 | decide

theorem mod23_rootline_partial_r10582_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1026740)
    let k := 7
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3059) (alpha := 875160) (c := 845827) (floor := 176587)
  all_goals first | exact bound_3059 | decide

theorem mod23_rootline_partial_r29601_c4 (s : ℕ) :
    let n := 2520*(1062347*s+214357)
    let k := 7
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3059) (alpha := 875160) (c := 176587) (floor := 176587)
  all_goals first | exact bound_3059 | decide

theorem mod23_rootline_partial_r37752_c16 (s : ℕ) :
    let n := 2520*(1062347*s+776776)
    let k := 7
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3059) (alpha := 875160) (c := 639907) (floor := 176587)
  all_goals first | exact bound_3059 | decide

private theorem bound_3128 (q : ℕ) (hq : 10138 ≤ q) : 16+2 < σ 0 (3128*q) := by
  let S : Finset ℕ := {1, 2, 4, 8, 17, 23, 34, 46, 68, 92}
  let T : Finset ℕ := {34, 46, 68, 92, 136, 184, 391, 782, 1564, 3128}
  have bound := paired_divisors (d := 3128) (q := q) (lo := 92) (hi := 34) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 16+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r5291_c5 (s : ℕ) :
    let n := 2520*(1062347*s+236236)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3128) (alpha := 855855) (c := 190318) (floor := 10138)
  all_goals first | exact bound_3128 | decide

theorem mod23_rootline_partial_r12584_c0 (s : ℕ) :
    let n := 2520*(1062347*s+12584)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3128) (alpha := 855855) (c := 10138) (floor := 10138)
  all_goals first | exact bound_3128 | decide

theorem mod23_rootline_partial_r19877_c18 (s : ℕ) :
    let n := 2520*(1062347*s+851279)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3128) (alpha := 855855) (c := 685813) (floor := 10138)
  all_goals first | exact bound_3128 | decide

theorem mod23_rootline_partial_r27170_c13 (s : ℕ) :
    let n := 2520*(1062347*s+627627)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3128) (alpha := 855855) (c := 505633) (floor := 10138)
  all_goals first | exact bound_3128 | decide

theorem mod23_rootline_partial_r29601_c19 (s : ℕ) :
    let n := 2520*(1062347*s+907192)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3128) (alpha := 855855) (c := 730858) (floor := 10138)
  all_goals first | exact bound_3128 | decide

theorem mod23_rootline_partial_r32032_c2 (s : ℕ) :
    let n := 2520*(1062347*s+124410)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3128) (alpha := 855855) (c := 100228) (floor := 10138)
  all_goals first | exact bound_3128 | decide

theorem mod23_rootline_partial_r44187_c9 (s : ℕ) :
    let n := 2520*(1062347*s+459888)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3128) (alpha := 855855) (c := 370498) (floor := 10138)
  all_goals first | exact bound_3128 | decide

private theorem bound_3496 (q : ℕ) (hq : 108644 ≤ q) : 16+2 < σ 0 (3496*q) := by
  let S : Finset ℕ := {1, 2, 4, 8, 19, 23, 38, 46, 76, 92}
  let T : Finset ℕ := {38, 46, 76, 92, 152, 184, 437, 874, 1748, 3496}
  have bound := paired_divisors (d := 3496) (q := q) (lo := 92) (hi := 38) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 16+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r1287_c10 (s : ℕ) :
    let n := 2520*(1062347*s+463177)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3496) (alpha := 765765) (c := 333869) (floor := 108644)
  all_goals first | exact bound_3496 | decide

theorem mod23_rootline_partial_r12155_c3 (s : ℕ) :
    let n := 2520*(1062347*s+150722)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3496) (alpha := 765765) (c := 108644) (floor := 108644)
  all_goals first | exact bound_3496 | decide

theorem mod23_rootline_partial_r20306_c15 (s : ℕ) :
    let n := 2520*(1062347*s+713141)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3496) (alpha := 765765) (c := 514049) (floor := 108644)
  all_goals first | exact bound_3496 | decide

theorem mod23_rootline_partial_r28457_c4 (s : ℕ) :
    let n := 2520*(1062347*s+213213)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3496) (alpha := 765765) (c := 153689) (floor := 108644)
  all_goals first | exact bound_3496 | decide

theorem mod23_rootline_partial_r36608_c16 (s : ℕ) :
    let n := 2520*(1062347*s+775632)
    let k := 16
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 3496) (alpha := 765765) (c := 559094) (floor := 108644)
  all_goals first | exact bound_3496 | decide

private theorem bound_4232 (q : ℕ) (hq : 17456 ≤ q) : 8+2 < σ 0 (4232*q) := by
  let S : Finset ℕ := {1, 2, 4, 8, 23, 46}
  let T : Finset ℕ := {92, 184, 529, 1058, 2116, 4232}
  have bound := paired_divisors (d := 4232) (q := q) (lo := 46) (hi := 92) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 8+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r0_s320 (s : ℕ) :
    let n := 2520*(24433981*s+14780480)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 8801231) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r858_s130 (s : ℕ) :
    let n := 2520*(24433981*s+6005428)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 3576011) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r1287_s35 (s : ℕ) :
    let n := 2520*(24433981*s+1617902)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 963401) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r1716_s469 (s : ℕ) :
    let n := 2520*(24433981*s+21664357)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 12900326) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r2431_s487 (s : ℕ) :
    let n := 2520*(24433981*s+22496474)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 13395821) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r2574_s279 (s : ℕ) :
    let n := 2520*(24433981*s+12889305)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 7675106) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r4862_s125 (s : ℕ) :
    let n := 2520*(24433981*s+5778487)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 3440876) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r5291_s30 (s : ℕ) :
    let n := 2520*(24433981*s+1390961)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 828266) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r6149_s369 (s : ℕ) :
    let n := 2520*(24433981*s+17049890)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 10152581) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r8151_s102 (s : ℕ) :
    let n := 2520*(24433981*s+4719429)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 2810246) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r9009_s441 (s : ℕ) :
    let n := 2520*(24433981*s+20378358)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 12134561) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r9867_s251 (s : ℕ) :
    let n := 2520*(24433981*s+11603306)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 6909341) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r10582_s269 (s : ℕ) :
    let n := 2520*(24433981*s+12435423)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 7404836) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r12155_s97 (s : ℕ) :
    let n := 2520*(24433981*s+4492488)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 2675111) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r12584_s2 (s : ℕ) :
    let n := 2520*(24433981*s+104962)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 62501) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r13013_s436 (s : ℕ) :
    let n := 2520*(24433981*s+20151417)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 11999426) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r13442_s341 (s : ℕ) :
    let n := 2520*(24433981*s+15763891)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 9386816) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r16302_s413 (s : ℕ) :
    let n := 2520*(24433981*s+19092359)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 11368796) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r17017_s431 (s : ℕ) :
    let n := 2520*(24433981*s+19924476)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 11864291) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r17160_s223 (s : ℕ) :
    let n := 2520*(24433981*s+10317307)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 6143576) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r18733_s51 (s : ℕ) :
    let n := 2520*(24433981*s+2374372)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 1413851) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r19877_s503 (s : ℕ) :
    let n := 2520*(24433981*s+23252944)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 13846271) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r20306_s408 (s : ℕ) :
    let n := 2520*(24433981*s+18865418)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 11233661) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r20735_s313 (s : ℕ) :
    let n := 2520*(24433981*s+14477892)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 8621051) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r21164_s218 (s : ℕ) :
    let n := 2520*(24433981*s+10090366)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 6008441) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r24310_s403 (s : ℕ) :
    let n := 2520*(24433981*s+18638477)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 11098526) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r24453_s195 (s : ℕ) :
    let n := 2520*(24433981*s+9031308)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 5377811) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r25168_s213 (s : ℕ) :
    let n := 2520*(24433981*s+9863425)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 5873306) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r27170_s475 (s : ℕ) :
    let n := 2520*(24433981*s+21966945)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 13080506) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r28028_s285 (s : ℕ) :
    let n := 2520*(24433981*s+13191893)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 7855286) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r28457_s190 (s : ℕ) :
    let n := 2520*(24433981*s+8804367)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 5242676) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r29315_s0 (s : ℕ) :
    let n := 2520*(24433981*s+29315)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 17456) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r29601_s113 (s : ℕ) :
    let n := 2520*(24433981*s+5248958)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 3125561) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r31603_s375 (s : ℕ) :
    let n := 2520*(24433981*s+17352478)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 10332761) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r32032_s280 (s : ℕ) :
    let n := 2520*(24433981*s+12964952)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 7720151) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r32461_s185 (s : ℕ) :
    let n := 2520*(24433981*s+8577426)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 5107541) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r35321_s257 (s : ℕ) :
    let n := 2520*(24433981*s+11905894)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 7089521) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r36608_s501 (s : ℕ) :
    let n := 2520*(24433981*s+23177297)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 13801226) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r37752_s424 (s : ℕ) :
    let n := 2520*(24433981*s+19621888)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 11684111) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r38896_s347 (s : ℕ) :
    let n := 2520*(24433981*s+16066479)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 9566996) (floor := 17456)
  all_goals first | exact bound_4232 | decide

theorem mod529_rootline_partial_r44187_s57 (s : ℕ) :
    let n := 2520*(24433981*s+2676960)
    let k := 8
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4232) (alpha := 14549535) (c := 1594031) (floor := 17456)
  all_goals first | exact bound_4232 | decide

private theorem bound_4761 (q : ℕ) (hq : 312751 ≤ q) : 9+2 < σ 0 (4761*q) := by
  let S : Finset ℕ := {1, 3, 9, 23, 69, 207}
  let T : Finset ℕ := {23, 69, 207, 529, 1587, 4761}
  have bound := paired_divisors (d := 4761) (q := q) (lo := 207) (hi := 23) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 9+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r0_s360 (s : ℕ) :
    let n := 2520*(24433981*s+16628040)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 8801231) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r858_s170 (s : ℕ) :
    let n := 2520*(24433981*s+7852988)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 4156591) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r1287_s75 (s : ℕ) :
    let n := 2520*(24433981*s+3465462)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 1834271) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r1716_s509 (s : ℕ) :
    let n := 2520*(24433981*s+23511917)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 12444871) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r2431_s527 (s : ℕ) :
    let n := 2520*(24433981*s+24344034)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 12885311) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r2574_s319 (s : ℕ) :
    let n := 2520*(24433981*s+14736865)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 7800231) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r4862_s165 (s : ℕ) :
    let n := 2520*(24433981*s+7626047)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 4036471) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r5291_s70 (s : ℕ) :
    let n := 2520*(24433981*s+3238521)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 1714151) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r6149_s409 (s : ℕ) :
    let n := 2520*(24433981*s+18897450)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 10002431) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r8151_s142 (s : ℕ) :
    let n := 2520*(24433981*s+6566989)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 3475911) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r9009_s481 (s : ℕ) :
    let n := 2520*(24433981*s+22225918)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 11764191) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r9867_s291 (s : ℕ) :
    let n := 2520*(24433981*s+13450866)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 7119551) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r10582_s309 (s : ℕ) :
    let n := 2520*(24433981*s+14282983)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 7559991) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r12155_s137 (s : ℕ) :
    let n := 2520*(24433981*s+6340048)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 3355791) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r12584_s42 (s : ℕ) :
    let n := 2520*(24433981*s+1952522)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 1033471) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r13013_s476 (s : ℕ) :
    let n := 2520*(24433981*s+21998977)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 11644071) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r13442_s381 (s : ℕ) :
    let n := 2520*(24433981*s+17611451)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 9321751) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r16302_s453 (s : ℕ) :
    let n := 2520*(24433981*s+20939919)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 11083511) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r17017_s471 (s : ℕ) :
    let n := 2520*(24433981*s+21772036)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 11523951) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r17160_s263 (s : ℕ) :
    let n := 2520*(24433981*s+12164867)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 6438871) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r18733_s91 (s : ℕ) :
    let n := 2520*(24433981*s+4221932)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 2234671) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r19877_s14 (s : ℕ) :
    let n := 2520*(24433981*s+666523)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 352791) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r20306_s448 (s : ℕ) :
    let n := 2520*(24433981*s+20712978)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 10963391) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r20735_s353 (s : ℕ) :
    let n := 2520*(24433981*s+16325452)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 8641071) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r21164_s258 (s : ℕ) :
    let n := 2520*(24433981*s+11937926)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 6318751) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r24310_s443 (s : ℕ) :
    let n := 2520*(24433981*s+20486037)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 10843271) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r24453_s235 (s : ℕ) :
    let n := 2520*(24433981*s+10878868)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 5758191) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r25168_s253 (s : ℕ) :
    let n := 2520*(24433981*s+11710985)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 6198631) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r27170_s515 (s : ℕ) :
    let n := 2520*(24433981*s+23814505)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 12605031) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r28028_s325 (s : ℕ) :
    let n := 2520*(24433981*s+15039453)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 7960391) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r28457_s230 (s : ℕ) :
    let n := 2520*(24433981*s+10651927)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 5638071) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r29315_s40 (s : ℕ) :
    let n := 2520*(24433981*s+1876875)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 993431) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r29601_s153 (s : ℕ) :
    let n := 2520*(24433981*s+7096518)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 3756191) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r31603_s415 (s : ℕ) :
    let n := 2520*(24433981*s+19200038)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 10162591) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r32032_s320 (s : ℕ) :
    let n := 2520*(24433981*s+14812512)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 7840271) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r35321_s297 (s : ℕ) :
    let n := 2520*(24433981*s+13753454)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 7279711) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r36608_s12 (s : ℕ) :
    let n := 2520*(24433981*s+590876)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 312751) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r37752_s464 (s : ℕ) :
    let n := 2520*(24433981*s+21469448)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 11363791) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r38896_s387 (s : ℕ) :
    let n := 2520*(24433981*s+17914039)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 9481911) (floor := 312751)
  all_goals first | exact bound_4761 | decide

theorem mod529_rootline_partial_r44187_s97 (s : ℕ) :
    let n := 2520*(24433981*s+4524520)
    let k := 9
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 4761) (alpha := 12932920) (c := 2394831) (floor := 312751)
  all_goals first | exact bound_4761 | decide

private theorem bound_5290 (q : ℕ) (hq : 440879 ≤ q) : 10+2 < σ 0 (5290*q) := by
  let S : Finset ℕ := {1, 2, 5, 10, 23, 46, 115}
  let T : Finset ℕ := {46, 115, 230, 529, 1058, 2645, 5290}
  have bound := paired_divisors (d := 5290) (q := q) (lo := 115) (hi := 46) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 10+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r0_s400 (s : ℕ) :
    let n := 2520*(24433981*s+18475600)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 8801231) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r858_s210 (s : ℕ) :
    let n := 2520*(24433981*s+9700548)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 4621055) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r1287_s115 (s : ℕ) :
    let n := 2520*(24433981*s+5313022)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 2530967) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r1716_s20 (s : ℕ) :
    let n := 2520*(24433981*s+925496)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 440879) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r2431_s38 (s : ℕ) :
    let n := 2520*(24433981*s+1757613)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 837275) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r2574_s359 (s : ℕ) :
    let n := 2520*(24433981*s+16584425)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 7900331) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r4862_s205 (s : ℕ) :
    let n := 2520*(24433981*s+9473607)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 4512947) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r5291_s110 (s : ℕ) :
    let n := 2520*(24433981*s+5086081)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 2422859) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r6149_s449 (s : ℕ) :
    let n := 2520*(24433981*s+20745010)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 9882311) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r8151_s182 (s : ℕ) :
    let n := 2520*(24433981*s+8414549)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 4008443) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r9009_s521 (s : ℕ) :
    let n := 2520*(24433981*s+24073478)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 11467895) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r9867_s331 (s : ℕ) :
    let n := 2520*(24433981*s+15298426)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 7287719) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r10582_s349 (s : ℕ) :
    let n := 2520*(24433981*s+16130543)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 7684115) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r12155_s177 (s : ℕ) :
    let n := 2520*(24433981*s+8187608)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 3900335) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r12584_s82 (s : ℕ) :
    let n := 2520*(24433981*s+3800082)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 1810247) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r13013_s516 (s : ℕ) :
    let n := 2520*(24433981*s+23846537)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 11359787) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r13442_s421 (s : ℕ) :
    let n := 2520*(24433981*s+19459011)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 9269699) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r16302_s493 (s : ℕ) :
    let n := 2520*(24433981*s+22787479)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 10855283) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r17017_s511 (s : ℕ) :
    let n := 2520*(24433981*s+23619596)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 11251679) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r17160_s303 (s : ℕ) :
    let n := 2520*(24433981*s+14012427)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 6675107) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r18733_s131 (s : ℕ) :
    let n := 2520*(24433981*s+6069492)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 2891327) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r19877_s54 (s : ℕ) :
    let n := 2520*(24433981*s+2514083)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 1197635) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r20306_s488 (s : ℕ) :
    let n := 2520*(24433981*s+22560538)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 10747175) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r20735_s393 (s : ℕ) :
    let n := 2520*(24433981*s+18173012)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 8657087) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r21164_s298 (s : ℕ) :
    let n := 2520*(24433981*s+13785486)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 6566999) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r24310_s483 (s : ℕ) :
    let n := 2520*(24433981*s+22333597)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 10639067) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r24453_s275 (s : ℕ) :
    let n := 2520*(24433981*s+12726428)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 6062495) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r25168_s293 (s : ℕ) :
    let n := 2520*(24433981*s+13558545)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 6458891) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r27170_s26 (s : ℕ) :
    let n := 2520*(24433981*s+1228084)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 585023) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r28028_s365 (s : ℕ) :
    let n := 2520*(24433981*s+16887013)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 8044475) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r28457_s270 (s : ℕ) :
    let n := 2520*(24433981*s+12499487)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 5954387) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r29315_s80 (s : ℕ) :
    let n := 2520*(24433981*s+3724435)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 1774211) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r29601_s193 (s : ℕ) :
    let n := 2520*(24433981*s+8944078)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 4260695) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r31603_s455 (s : ℕ) :
    let n := 2520*(24433981*s+21047598)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 10026455) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r32461_s265 (s : ℕ) :
    let n := 2520*(24433981*s+12272546)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 5846279) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r35321_s337 (s : ℕ) :
    let n := 2520*(24433981*s+15601014)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 7431863) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r36608_s52 (s : ℕ) :
    let n := 2520*(24433981*s+2438436)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 1161599) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r37752_s504 (s : ℕ) :
    let n := 2520*(24433981*s+23317008)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 11107535) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r38896_s427 (s : ℕ) :
    let n := 2520*(24433981*s+19761599)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 9413843) (floor := 440879)
  all_goals first | exact bound_5290 | decide

theorem mod529_rootline_partial_r44187_s137 (s : ℕ) :
    let n := 2520*(24433981*s+6372080)
    let k := 10
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5290) (alpha := 11639628) (c := 3035471) (floor := 440879)
  all_goals first | exact bound_5290 | decide

private theorem bound_5474 (q : ℕ) (hq : 30809 ≤ q) : 14+2 < σ 0 (5474*q) := by
  let S : Finset ℕ := {1, 2, 7, 14, 17, 23, 34, 46, 119}
  let T : Finset ℕ := {46, 119, 161, 238, 322, 391, 782, 2737, 5474}
  have bound := paired_divisors (d := 5474) (q := q) (lo := 119) (hi := 46) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 14+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r1287_c22 (s : ℕ) :
    let n := 2520*(1062347*s+1017445)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5474) (alpha := 489060) (c := 468389) (floor := 30809)
  all_goals first | exact bound_5474 | decide

theorem mod23_rootline_partial_r6149_c11 (s : ℕ) :
    let n := 2520*(1062347*s+514228)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5474) (alpha := 489060) (c := 236729) (floor := 30809)
  all_goals first | exact bound_5474 | decide

theorem mod23_rootline_partial_r13442_c6 (s : ℕ) :
    let n := 2520*(1062347*s+290576)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5474) (alpha := 489060) (c := 133769) (floor := 30809)
  all_goals first | exact bound_5474 | decide

theorem mod23_rootline_partial_r20735_c1 (s : ℕ) :
    let n := 2520*(1062347*s+66924)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5474) (alpha := 489060) (c := 30809) (floor := 30809)
  all_goals first | exact bound_5474 | decide

theorem mod23_rootline_partial_r28028_c19 (s : ℕ) :
    let n := 2520*(1062347*s+905619)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5474) (alpha := 489060) (c := 416909) (floor := 30809)
  all_goals first | exact bound_5474 | decide

theorem mod23_rootline_partial_r35321_c14 (s : ℕ) :
    let n := 2520*(1062347*s+681967)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5474) (alpha := 489060) (c := 313949) (floor := 30809)
  all_goals first | exact bound_5474 | decide

theorem mod23_rootline_partial_r37752_c20 (s : ℕ) :
    let n := 2520*(1062347*s+961532)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5474) (alpha := 489060) (c := 442649) (floor := 30809)
  all_goals first | exact bound_5474 | decide

private theorem bound_5865 (q : ℕ) (hq : 65129 ≤ q) : 15+2 < σ 0 (5865*q) := by
  let S : Finset ℕ := {1, 3, 5, 15, 17, 23, 51, 69, 85}
  let T : Finset ℕ := {69, 85, 115, 255, 345, 391, 1173, 1955, 5865}
  have bound := paired_divisors (d := 5865) (q := q) (lo := 85) (hi := 69) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 15+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r858_c19 (s : ℕ) :
    let n := 2520*(1062347*s+878449)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5865) (alpha := 456456) (c := 377441) (floor := 65129)
  all_goals first | exact bound_5865 | decide

theorem mod23_rootline_partial_r8151_c14 (s : ℕ) :
    let n := 2520*(1062347*s+654797)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5865) (alpha := 456456) (c := 281345) (floor := 65129)
  all_goals first | exact bound_5865 | decide

theorem mod23_rootline_partial_r10582_c20 (s : ℕ) :
    let n := 2520*(1062347*s+934362)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5865) (alpha := 456456) (c := 401465) (floor := 65129)
  all_goals first | exact bound_5865 | decide

theorem mod23_rootline_partial_r13013_c3 (s : ℕ) :
    let n := 2520*(1062347*s+151580)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5865) (alpha := 456456) (c := 65129) (floor := 65129)
  all_goals first | exact bound_5865 | decide

theorem mod23_rootline_partial_r20306_c21 (s : ℕ) :
    let n := 2520*(1062347*s+990275)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5865) (alpha := 456456) (c := 425489) (floor := 65129)
  all_goals first | exact bound_5865 | decide

theorem mod23_rootline_partial_r25168_c10 (s : ℕ) :
    let n := 2520*(1062347*s+487058)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5865) (alpha := 456456) (c := 209273) (floor := 65129)
  all_goals first | exact bound_5865 | decide

theorem mod23_rootline_partial_r32461_c5 (s : ℕ) :
    let n := 2520*(1062347*s+263406)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 5865) (alpha := 456456) (c := 113177) (floor := 65129)
  all_goals first | exact bound_5865 | decide

private theorem bound_6118 (q : ℕ) (hq : 176587 ≤ q) : 14+2 < σ 0 (6118*q) := by
  let S : Finset ℕ := {1, 2, 7, 14, 19, 23, 38, 46, 133}
  let T : Finset ℕ := {46, 133, 161, 266, 322, 437, 874, 3059, 6118}
  have bound := paired_divisors (d := 6118) (q := q) (lo := 133) (hi := 46) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 14+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r4862_c20 (s : ℕ) :
    let n := 2520*(1062347*s+928642)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6118) (alpha := 437580) (c := 382507) (floor := 176587)
  all_goals first | exact bound_6118 | decide

theorem mod23_rootline_partial_r13013_c9 (s : ℕ) :
    let n := 2520*(1062347*s+428714)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6118) (alpha := 437580) (c := 176587) (floor := 176587)
  all_goals first | exact bound_6118 | decide

theorem mod23_rootline_partial_r21164_c21 (s : ℕ) :
    let n := 2520*(1062347*s+991133)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6118) (alpha := 437580) (c := 408247) (floor := 176587)
  all_goals first | exact bound_6118 | decide

theorem mod23_rootline_partial_r29315_c10 (s : ℕ) :
    let n := 2520*(1062347*s+491205)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6118) (alpha := 437580) (c := 202327) (floor := 176587)
  all_goals first | exact bound_6118 | decide

theorem mod23_rootline_partial_r32032_c14 (s : ℕ) :
    let n := 2520*(1062347*s+678678)
    let k := 14
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6118) (alpha := 437580) (c := 279547) (floor := 176587)
  all_goals first | exact bound_6118 | decide

private theorem bound_6555 (q : ℕ) (hq : 39307 ≤ q) : 15+2 < σ 0 (6555*q) := by
  let S : Finset ℕ := {1, 3, 5, 15, 19, 23, 57, 69, 95}
  let T : Finset ℕ := {69, 95, 115, 285, 345, 437, 1311, 2185, 6555}
  have bound := paired_divisors (d := 6555) (q := q) (lo := 95) (hi := 69) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 15+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r1716_c13 (s : ℕ) :
    let n := 2520*(1062347*s+602173)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6555) (alpha := 408408) (c := 231499) (floor := 39307)
  all_goals first | exact bound_6555 | decide

theorem mod23_rootline_partial_r9867_c2 (s : ℕ) :
    let n := 2520*(1062347*s+102245)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6555) (alpha := 408408) (c := 39307) (floor := 39307)
  all_goals first | exact bound_6555 | decide

theorem mod23_rootline_partial_r12584_c6 (s : ℕ) :
    let n := 2520*(1062347*s+289718)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6555) (alpha := 408408) (c := 111379) (floor := 39307)
  all_goals first | exact bound_6555 | decide

theorem mod23_rootline_partial_r20735_c18 (s : ℕ) :
    let n := 2520*(1062347*s+852137)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6555) (alpha := 408408) (c := 327595) (floor := 39307)
  all_goals first | exact bound_6555 | decide

theorem mod23_rootline_partial_r31603_c11 (s : ℕ) :
    let n := 2520*(1062347*s+539682)
    let k := 15
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 6555) (alpha := 408408) (c := 207475) (floor := 39307)
  all_goals first | exact bound_6555 | decide

private theorem bound_9522 (q : ℕ) (hq : 12451 ≤ q) : 18+2 < σ 0 (9522*q) := by
  let S : Finset ℕ := {1, 2, 3, 6, 9, 18, 23, 46, 69, 138, 207}
  let T : Finset ℕ := {46, 69, 138, 207, 414, 529, 1058, 1587, 3174, 4761, 9522}
  have bound := paired_divisors (d := 9522) (q := q) (lo := 207) (hi := 46) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 18+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r0_s191 (s : ℕ) :
    let n := 2520*(24433981*s+8822099)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 2334771) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r858_s1 (s : ℕ) :
    let n := 2520*(24433981*s+47047)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 12451) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r1287_s435 (s : ℕ) :
    let n := 2520*(24433981*s+20093502)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 5317751) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r1716_s340 (s : ℕ) :
    let n := 2520*(24433981*s+15705976)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 4156591) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r2431_s358 (s : ℕ) :
    let n := 2520*(24433981*s+16538093)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 4376811) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r2574_s150 (s : ℕ) :
    let n := 2520*(24433981*s+6930924)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1834271) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r4862_s525 (s : ℕ) :
    let n := 2520*(24433981*s+24254087)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 6418851) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r5291_s430 (s : ℕ) :
    let n := 2520*(24433981*s+19866561)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 5257691) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r6149_s240 (s : ℕ) :
    let n := 2520*(24433981*s+11091509)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 2935371) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r8151_s502 (s : ℕ) :
    let n := 2520*(24433981*s+23195029)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 6138571) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r9009_s312 (s : ℕ) :
    let n := 2520*(24433981*s+14419977)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3816251) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r9867_s122 (s : ℕ) :
    let n := 2520*(24433981*s+5644925)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1493931) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r10582_s140 (s : ℕ) :
    let n := 2520*(24433981*s+6477042)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1714151) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r12155_s497 (s : ℕ) :
    let n := 2520*(24433981*s+22968088)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 6078511) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r12584_s402 (s : ℕ) :
    let n := 2520*(24433981*s+18580562)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 4917351) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r13013_s307 (s : ℕ) :
    let n := 2520*(24433981*s+14193036)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3756191) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r13442_s212 (s : ℕ) :
    let n := 2520*(24433981*s+9805510)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 2595031) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r16302_s284 (s : ℕ) :
    let n := 2520*(24433981*s+13133978)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3475911) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r17017_s302 (s : ℕ) :
    let n := 2520*(24433981*s+13966095)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3696131) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r17160_s94 (s : ℕ) :
    let n := 2520*(24433981*s+4358926)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1153591) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r18733_s451 (s : ℕ) :
    let n := 2520*(24433981*s+20849972)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 5517951) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r19877_s374 (s : ℕ) :
    let n := 2520*(24433981*s+17294563)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 4577011) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r20306_s279 (s : ℕ) :
    let n := 2520*(24433981*s+12907037)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3415851) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r20735_s184 (s : ℕ) :
    let n := 2520*(24433981*s+8519511)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 2254691) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r21164_s89 (s : ℕ) :
    let n := 2520*(24433981*s+4131985)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1093531) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r24310_s274 (s : ℕ) :
    let n := 2520*(24433981*s+12680096)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3355791) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r24453_s66 (s : ℕ) :
    let n := 2520*(24433981*s+3072927)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 813251) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r25168_s84 (s : ℕ) :
    let n := 2520*(24433981*s+3905044)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1033471) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r27170_s346 (s : ℕ) :
    let n := 2520*(24433981*s+16008564)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 4236671) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r28028_s156 (s : ℕ) :
    let n := 2520*(24433981*s+7233512)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1914351) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r28457_s61 (s : ℕ) :
    let n := 2520*(24433981*s+2845986)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 753191) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r29315_s400 (s : ℕ) :
    let n := 2520*(24433981*s+18504915)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 4897331) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r29601_s513 (s : ℕ) :
    let n := 2520*(24433981*s+23724558)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 6278711) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r31603_s246 (s : ℕ) :
    let n := 2520*(24433981*s+11394097)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3015451) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r32032_s151 (s : ℕ) :
    let n := 2520*(24433981*s+7006571)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1854291) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r32461_s56 (s : ℕ) :
    let n := 2520*(24433981*s+2619045)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 693131) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r35321_s128 (s : ℕ) :
    let n := 2520*(24433981*s+5947513)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 1574011) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r36608_s372 (s : ℕ) :
    let n := 2520*(24433981*s+17218916)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 4556991) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r37752_s295 (s : ℕ) :
    let n := 2520*(24433981*s+13663507)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 3616051) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r38896_s218 (s : ℕ) :
    let n := 2520*(24433981*s+10108098)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 2675111) (floor := 12451)
  all_goals first | exact bound_9522 | decide

theorem mod529_rootline_partial_r44187_s457 (s : ℕ) :
    let n := 2520*(24433981*s+21152560)
    let k := 18
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 9522) (alpha := 6466460) (c := 5598031) (floor := 12451)
  all_goals first | exact bound_9522 | decide

private theorem bound_10580 (q : ℕ) (hq : 26465 ≤ q) : 20+2 < σ 0 (10580*q) := by
  let S : Finset ℕ := {1, 2, 4, 5, 10, 20, 23, 46, 92, 115, 230, 460}
  let T : Finset ℕ := {23, 46, 92, 115, 230, 460, 529, 1058, 2116, 2645, 5290, 10580}
  have bound := paired_divisors (d := 10580) (q := q) (lo := 460) (hi := 23) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 20+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r0_s271 (s : ℕ) :
    let n := 2520*(24433981*s+12517219)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2981417) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r858_s81 (s : ℕ) :
    let n := 2520*(24433981*s+3742167)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 891329) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r1287_s515 (s : ℕ) :
    let n := 2520*(24433981*s+23788622)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 5666099) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r1716_s420 (s : ℕ) :
    let n := 2520*(24433981*s+19401096)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4621055) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r2431_s438 (s : ℕ) :
    let n := 2520*(24433981*s+20233213)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4819253) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r2574_s230 (s : ℕ) :
    let n := 2520*(24433981*s+10626044)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2530967) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r4862_s76 (s : ℕ) :
    let n := 2520*(24433981*s+3515226)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 837275) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r5291_s510 (s : ℕ) :
    let n := 2520*(24433981*s+23561681)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 5612045) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r6149_s320 (s : ℕ) :
    let n := 2520*(24433981*s+14786629)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 3521957) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r8151_s53 (s : ℕ) :
    let n := 2520*(24433981*s+2456168)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 585023) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r9009_s392 (s : ℕ) :
    let n := 2520*(24433981*s+18115097)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4314749) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r9867_s202 (s : ℕ) :
    let n := 2520*(24433981*s+9340045)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2224661) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r10582_s220 (s : ℕ) :
    let n := 2520*(24433981*s+10172162)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2422859) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r12155_s48 (s : ℕ) :
    let n := 2520*(24433981*s+2229227)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 530969) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r12584_s482 (s : ℕ) :
    let n := 2520*(24433981*s+22275682)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 5305739) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r13013_s387 (s : ℕ) :
    let n := 2520*(24433981*s+17888156)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4260695) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r13442_s292 (s : ℕ) :
    let n := 2520*(24433981*s+13500630)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 3215651) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r16302_s364 (s : ℕ) :
    let n := 2520*(24433981*s+16829098)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4008443) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r17017_s382 (s : ℕ) :
    let n := 2520*(24433981*s+17661215)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4206641) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r17160_s174 (s : ℕ) :
    let n := 2520*(24433981*s+8054046)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 1918355) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r18733_s2 (s : ℕ) :
    let n := 2520*(24433981*s+111111)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 26465) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r19877_s454 (s : ℕ) :
    let n := 2520*(24433981*s+20989683)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4999433) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r20306_s359 (s : ℕ) :
    let n := 2520*(24433981*s+16602157)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 3954389) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r20735_s264 (s : ℕ) :
    let n := 2520*(24433981*s+12214631)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2909345) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r21164_s169 (s : ℕ) :
    let n := 2520*(24433981*s+7827105)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 1864301) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r24310_s354 (s : ℕ) :
    let n := 2520*(24433981*s+16375216)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 3900335) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r24453_s146 (s : ℕ) :
    let n := 2520*(24433981*s+6768047)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 1612049) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r25168_s164 (s : ℕ) :
    let n := 2520*(24433981*s+7600164)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 1810247) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r27170_s426 (s : ℕ) :
    let n := 2520*(24433981*s+19703684)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4693127) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r28028_s236 (s : ℕ) :
    let n := 2520*(24433981*s+10928632)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2603039) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r28457_s141 (s : ℕ) :
    let n := 2520*(24433981*s+6541106)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 1557995) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r29315_s480 (s : ℕ) :
    let n := 2520*(24433981*s+22200035)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 5287721) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r29601_s64 (s : ℕ) :
    let n := 2520*(24433981*s+2985697)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 711149) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r31603_s326 (s : ℕ) :
    let n := 2520*(24433981*s+15089217)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 3594029) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r32032_s231 (s : ℕ) :
    let n := 2520*(24433981*s+10701691)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2548985) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r32461_s136 (s : ℕ) :
    let n := 2520*(24433981*s+6314165)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 1503941) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r35321_s208 (s : ℕ) :
    let n := 2520*(24433981*s+9642633)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 2296733) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r36608_s452 (s : ℕ) :
    let n := 2520*(24433981*s+20914036)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4981415) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r37752_s375 (s : ℕ) :
    let n := 2520*(24433981*s+17358627)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 4134569) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r38896_s298 (s : ℕ) :
    let n := 2520*(24433981*s+13803218)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 3287723) (floor := 26465)
  all_goals first | exact bound_10580 | decide

theorem mod529_rootline_partial_r44187_s8 (s : ℕ) :
    let n := 2520*(24433981*s+413699)
    let k := 20
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10580) (alpha := 5819814) (c := 98537) (floor := 26465)
  all_goals first | exact bound_10580 | decide

private theorem bound_10948 (q : ℕ) (hq : 69419 ≤ q) : 28+2 < σ 0 (10948*q) := by
  let S : Finset ℕ := {1, 2, 4, 7, 14, 17, 23, 28, 34, 46, 68, 92, 119, 161, 238, 322}
  let T : Finset ℕ := {34, 46, 68, 92, 119, 161, 238, 322, 391, 476, 644, 782, 1564, 2737, 5474, 10948}
  have bound := paired_divisors (d := 10948) (q := q) (lo := 322) (hi := 34) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 28+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r2574_c21 (s : ℕ) :
    let n := 2520*(1062347*s+972543)
    let k := 28
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10948) (alpha := 244530) (c := 223859) (floor := 69419)
  all_goals first | exact bound_10948 | decide

theorem mod23_rootline_partial_r9867_c16 (s : ℕ) :
    let n := 2520*(1062347*s+748891)
    let k := 28
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10948) (alpha := 244530) (c := 172379) (floor := 69419)
  all_goals first | exact bound_10948 | decide

theorem mod23_rootline_partial_r17160_c11 (s : ℕ) :
    let n := 2520*(1062347*s+525239)
    let k := 28
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10948) (alpha := 244530) (c := 120899) (floor := 69419)
  all_goals first | exact bound_10948 | decide

theorem mod23_rootline_partial_r24453_c6 (s : ℕ) :
    let n := 2520*(1062347*s+301587)
    let k := 28
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10948) (alpha := 244530) (c := 69419) (floor := 69419)
  all_goals first | exact bound_10948 | decide

theorem mod23_rootline_partial_r29315_c18 (s : ℕ) :
    let n := 2520*(1062347*s+860717)
    let k := 28
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10948) (alpha := 244530) (c := 198119) (floor := 69419)
  all_goals first | exact bound_10948 | decide

theorem mod23_rootline_partial_r36608_c13 (s : ℕ) :
    let n := 2520*(1062347*s+637065)
    let k := 28
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 10948) (alpha := 244530) (c := 146639) (floor := 69419)
  all_goals first | exact bound_10948 | decide

private theorem bound_11730 (q : ℕ) (hq : 53117 ≤ q) : 30+2 < σ 0 (11730*q) := by
  let S : Finset ℕ := {1, 2, 3, 5, 6, 10, 15, 17, 23, 30, 34, 46, 51, 69, 85, 102, 115}
  let T : Finset ℕ := {102, 115, 138, 170, 230, 255, 345, 391, 510, 690, 782, 1173, 1955, 2346, 3910, 5865, 11730}
  have bound := paired_divisors (d := 11730) (q := q) (lo := 115) (hi := 102) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 30+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r1716_c15 (s : ℕ) :
    let n := 2520*(1062347*s+694551)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 11730) (alpha := 228228) (c := 149213) (floor := 53117)
  all_goals first | exact bound_11730 | decide

theorem mod23_rootline_partial_r9009_c10 (s : ℕ) :
    let n := 2520*(1062347*s+470899)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 11730) (alpha := 228228) (c := 101165) (floor := 53117)
  all_goals first | exact bound_11730 | decide

theorem mod23_rootline_partial_r16302_c5 (s : ℕ) :
    let n := 2520*(1062347*s+247247)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 11730) (alpha := 228228) (c := 53117) (floor := 53117)
  all_goals first | exact bound_11730 | decide

theorem mod23_rootline_partial_r18733_c11 (s : ℕ) :
    let n := 2520*(1062347*s+526812)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 11730) (alpha := 228228) (c := 113177) (floor := 53117)
  all_goals first | exact bound_11730 | decide

theorem mod23_rootline_partial_r21164_c17 (s : ℕ) :
    let n := 2520*(1062347*s+806377)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 11730) (alpha := 228228) (c := 173237) (floor := 53117)
  all_goals first | exact bound_11730 | decide

theorem mod23_rootline_partial_r28457_c12 (s : ℕ) :
    let n := 2520*(1062347*s+582725)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 11730) (alpha := 228228) (c := 125189) (floor := 53117)
  all_goals first | exact bound_11730 | decide

private theorem bound_12696 (q : ℕ) (hq : 62501 ≤ q) : 24+2 < σ 0 (12696*q) := by
  let S : Finset ℕ := {1, 2, 3, 4, 6, 8, 12, 23, 24, 46, 69, 92, 138, 184}
  let T : Finset ℕ := {69, 92, 138, 184, 276, 529, 552, 1058, 1587, 2116, 3174, 4232, 6348, 12696}
  have bound := paired_divisors (d := 12696) (q := q) (lo := 184) (hi := 69) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 24+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r0_s431 (s : ℕ) :
    let n := 2520*(24433981*s+19907459)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3951386) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r858_s241 (s : ℕ) :
    let n := 2520*(24433981*s+11132407)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 2209646) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r1287_s146 (s : ℕ) :
    let n := 2520*(24433981*s+6744881)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1338776) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r1716_s51 (s : ℕ) :
    let n := 2520*(24433981*s+2357355)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 467906) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r2431_s69 (s : ℕ) :
    let n := 2520*(24433981*s+3189472)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 633071) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r2574_s390 (s : ℕ) :
    let n := 2520*(24433981*s+18016284)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3576011) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r4862_s236 (s : ℕ) :
    let n := 2520*(24433981*s+10905466)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 2164601) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r5291_s141 (s : ℕ) :
    let n := 2520*(24433981*s+6517940)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1293731) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r6149_s480 (s : ℕ) :
    let n := 2520*(24433981*s+22176869)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 4401836) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r8151_s213 (s : ℕ) :
    let n := 2520*(24433981*s+9846408)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1954391) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r9009_s23 (s : ℕ) :
    let n := 2520*(24433981*s+1071356)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 212651) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r9867_s362 (s : ℕ) :
    let n := 2520*(24433981*s+16730285)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3320756) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r10582_s380 (s : ℕ) :
    let n := 2520*(24433981*s+17562402)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3485921) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r12155_s208 (s : ℕ) :
    let n := 2520*(24433981*s+9619467)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1909346) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r12584_s113 (s : ℕ) :
    let n := 2520*(24433981*s+5231941)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1038476) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r13013_s18 (s : ℕ) :
    let n := 2520*(24433981*s+844415)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 167606) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r13442_s452 (s : ℕ) :
    let n := 2520*(24433981*s+20890870)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 4146581) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r16302_s524 (s : ℕ) :
    let n := 2520*(24433981*s+24219338)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 4807241) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r17017_s13 (s : ℕ) :
    let n := 2520*(24433981*s+617474)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 122561) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r17160_s334 (s : ℕ) :
    let n := 2520*(24433981*s+15444286)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3065501) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r18733_s162 (s : ℕ) :
    let n := 2520*(24433981*s+7501351)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1488926) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r19877_s85 (s : ℕ) :
    let n := 2520*(24433981*s+3945942)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 783221) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r20306_s519 (s : ℕ) :
    let n := 2520*(24433981*s+23992397)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 4762196) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r20735_s424 (s : ℕ) :
    let n := 2520*(24433981*s+19604871)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3891326) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r21164_s329 (s : ℕ) :
    let n := 2520*(24433981*s+15217345)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3020456) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r24310_s514 (s : ℕ) :
    let n := 2520*(24433981*s+23765456)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 4717151) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r24453_s306 (s : ℕ) :
    let n := 2520*(24433981*s+14158287)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 2810246) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r25168_s324 (s : ℕ) :
    let n := 2520*(24433981*s+14990404)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 2975411) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r27170_s57 (s : ℕ) :
    let n := 2520*(24433981*s+2659943)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 527966) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r28028_s396 (s : ℕ) :
    let n := 2520*(24433981*s+18318872)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3636071) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r28457_s301 (s : ℕ) :
    let n := 2520*(24433981*s+13931346)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 2765201) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r29315_s111 (s : ℕ) :
    let n := 2520*(24433981*s+5156294)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1023461) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r29601_s224 (s : ℕ) :
    let n := 2520*(24433981*s+10375937)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 2059496) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r31603_s486 (s : ℕ) :
    let n := 2520*(24433981*s+22479457)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 4461896) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r32032_s391 (s : ℕ) :
    let n := 2520*(24433981*s+18091931)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3591026) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r32461_s296 (s : ℕ) :
    let n := 2520*(24433981*s+13704405)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 2720156) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r35321_s368 (s : ℕ) :
    let n := 2520*(24433981*s+17032873)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 3380816) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r36608_s83 (s : ℕ) :
    let n := 2520*(24433981*s+3870295)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 768206) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r37752_s6 (s : ℕ) :
    let n := 2520*(24433981*s+314886)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 62501) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r38896_s458 (s : ℕ) :
    let n := 2520*(24433981*s+21193458)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 4206641) (floor := 62501)
  all_goals first | exact bound_12696 | decide

theorem mod529_rootline_partial_r44187_s168 (s : ℕ) :
    let n := 2520*(24433981*s+7803939)
    let k := 24
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 12696) (alpha := 4849845) (c := 1548986) (floor := 62501)
  all_goals first | exact bound_12696 | decide

private theorem bound_13110 (q : ℕ) (hq : 3271 ≤ q) : 30+2 < σ 0 (13110*q) := by
  let S : Finset ℕ := {1, 2, 3, 5, 6, 10, 15, 19, 23, 30, 38, 46, 57, 69, 95, 114, 115}
  let T : Finset ℕ := {114, 115, 138, 190, 230, 285, 345, 437, 570, 690, 874, 1311, 2185, 2622, 4370, 6555, 13110}
  have bound := paired_divisors (d := 13110) (q := q) (lo := 115) (hi := 114) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 30+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r6149_c7 (s : ℕ) :
    let n := 2520*(1062347*s+329472)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 13110) (alpha := 204204) (c := 63331) (floor := 3271)
  all_goals first | exact bound_13110 | decide

theorem mod23_rootline_partial_r17017_c0 (s : ℕ) :
    let n := 2520*(1062347*s+17017)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 13110) (alpha := 204204) (c := 3271) (floor := 3271)
  all_goals first | exact bound_13110 | decide

theorem mod23_rootline_partial_r25168_c12 (s : ℕ) :
    let n := 2520*(1062347*s+579436)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 13110) (alpha := 204204) (c := 111379) (floor := 3271)
  all_goals first | exact bound_13110 | decide

theorem mod23_rootline_partial_r44187_c17 (s : ℕ) :
    let n := 2520*(1062347*s+829400)
    let k := 30
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 13110) (alpha := 204204) (c := 159427) (floor := 3271)
  all_goals first | exact bound_13110 | decide

private theorem bound_15732 (q : ℕ) (hq : 19287 ≤ q) : 36+2 < σ 0 (15732*q) := by
  let S : Finset ℕ := {1, 2, 3, 4, 6, 9, 12, 18, 19, 23, 36, 38, 46, 57, 69, 76, 92, 114, 138, 171}
  let T : Finset ℕ := {92, 114, 138, 171, 207, 228, 276, 342, 414, 437, 684, 828, 874, 1311, 1748, 2622, 3933, 5244, 7866, 15732}
  have bound := paired_divisors (d := 15732) (q := q) (lo := 171) (hi := 92) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 36+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r858_c8 (s : ℕ) :
    let n := 2520*(1062347*s+370370)
    let k := 36
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 15732) (alpha := 170170) (c := 59327) (floor := 19287)
  all_goals first | exact bound_15732 | decide

theorem mod23_rootline_partial_r9009_c20 (s : ℕ) :
    let n := 2520*(1062347*s+932789)
    let k := 36
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 15732) (alpha := 170170) (c := 149417) (floor := 19287)
  all_goals first | exact bound_15732 | decide

theorem mod23_rootline_partial_r17160_c9 (s : ℕ) :
    let n := 2520*(1062347*s+432861)
    let k := 36
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 15732) (alpha := 170170) (c := 69337) (floor := 19287)
  all_goals first | exact bound_15732 | decide

theorem mod23_rootline_partial_r19877_c13 (s : ℕ) :
    let n := 2520*(1062347*s+620334)
    let k := 36
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 15732) (alpha := 170170) (c := 99367) (floor := 19287)
  all_goals first | exact bound_15732 | decide

theorem mod23_rootline_partial_r28028_c2 (s : ℕ) :
    let n := 2520*(1062347*s+120406)
    let k := 36
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 15732) (alpha := 170170) (c := 19287) (floor := 19287)
  all_goals first | exact bound_15732 | decide

theorem mod23_rootline_partial_r38896_c18 (s : ℕ) :
    let n := 2520*(1062347*s+870298)
    let k := 36
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 15732) (alpha := 170170) (c := 139407) (floor := 19287)
  all_goals first | exact bound_15732 | decide

private theorem bound_59432 (q : ℕ) (hq : 36629 ≤ q) : 32+2 < σ 0 (59432*q) := by
  let S : Finset ℕ := {1, 2, 4, 8, 17, 19, 23, 34, 38, 46, 68, 76, 92, 136, 152, 184, 323, 391}
  let T : Finset ℕ := {152, 184, 323, 391, 437, 646, 782, 874, 1292, 1564, 1748, 2584, 3128, 3496, 7429, 14858, 29716, 59432}
  have bound := paired_divisors (d := 59432) (q := q) (lo := 391) (hi := 152) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 32+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r32461_c18 (s : ℕ) :
    let n := 2520*(1062347*s+863863)
    let k := 32
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 59432) (alpha := 45045) (c := 36629) (floor := 36629)
  all_goals first | exact bound_59432 | decide

private theorem bound_98923 (q : ℕ) (hq : 109183 ≤ q) : 11+2 < σ 0 (98923*q) := by
  let S : Finset ℕ := {1, 11, 17, 23, 187, 253, 391}
  let T : Finset ℕ := {253, 391, 529, 4301, 5819, 8993, 98923}
  have bound := paired_divisors (d := 98923) (q := q) (lo := 391) (hi := 253) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 11+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r2574_s399 (s : ℕ) :
    let n := 2520*(24433981*s+18431985)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 98923) (alpha := 622440) (c := 469543) (floor := 109183)
  all_goals first | exact bound_98923 | decide

theorem mod529_rootline_partial_r9867_s371 (s : ℕ) :
    let n := 2520*(24433981*s+17145986)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 98923) (alpha := 622440) (c := 436783) (floor := 109183)
  all_goals first | exact bound_98923 | decide

theorem mod529_rootline_partial_r17160_s343 (s : ℕ) :
    let n := 2520*(24433981*s+15859987)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 98923) (alpha := 622440) (c := 404023) (floor := 109183)
  all_goals first | exact bound_98923 | decide

theorem mod529_rootline_partial_r24453_s315 (s : ℕ) :
    let n := 2520*(24433981*s+14573988)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 98923) (alpha := 622440) (c := 371263) (floor := 109183)
  all_goals first | exact bound_98923 | decide

theorem mod529_rootline_partial_r29315_s120 (s : ℕ) :
    let n := 2520*(24433981*s+5571995)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 98923) (alpha := 622440) (c := 141943) (floor := 109183)
  all_goals first | exact bound_98923 | decide

theorem mod529_rootline_partial_r36608_s92 (s : ℕ) :
    let n := 2520*(24433981*s+4285996)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 98923) (alpha := 622440) (c := 109183) (floor := 109183)
  all_goals first | exact bound_98923 | decide

private theorem bound_110561 (q : ℕ) (hq : 23549 ≤ q) : 11+2 < σ 0 (110561*q) := by
  let S : Finset ℕ := {1, 11, 19, 23, 209, 253, 437}
  let T : Finset ℕ := {253, 437, 529, 4807, 5819, 10051, 110561}
  have bound := paired_divisors (d := 110561) (q := q) (lo := 437) (hi := 253) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 11+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r6149_s489 (s : ℕ) :
    let n := 2520*(24433981*s+22592570)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 110561) (alpha := 556920) (c := 514949) (floor := 23549)
  all_goals first | exact bound_110561 | decide

theorem mod529_rootline_partial_r17017_s22 (s : ℕ) :
    let n := 2520*(24433981*s+1033175)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 110561) (alpha := 556920) (c := 23549) (floor := 23549)
  all_goals first | exact bound_110561 | decide

theorem mod529_rootline_partial_r25168_s333 (s : ℕ) :
    let n := 2520*(24433981*s+15406105)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 110561) (alpha := 556920) (c := 351149) (floor := 23549)
  all_goals first | exact bound_110561 | decide

theorem mod529_rootline_partial_r44187_s177 (s : ℕ) :
    let n := 2520*(24433981*s+8219640)
    let k := 11
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 110561) (alpha := 556920) (c := 187349) (floor := 23549)
  all_goals first | exact bound_110561 | decide

private theorem bound_116909 (q : ℕ) (hq : 83983 ≤ q) : 13+2 < σ 0 (116909*q) := by
  let S : Finset ℕ := {1, 13, 17, 23, 221, 299, 391, 529}
  let T : Finset ℕ := {221, 299, 391, 529, 5083, 6877, 8993, 116909}
  have bound := paired_divisors (d := 116909) (q := q) (lo := 529) (hi := 221) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 13+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r1716_s140 (s : ℕ) :
    let n := 2520*(24433981*s+6468176)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 116909) (alpha := 526680) (c := 139423) (floor := 83983)
  all_goals first | exact bound_116909 | decide

theorem mod529_rootline_partial_r16302_s84 (s : ℕ) :
    let n := 2520*(24433981*s+3896178)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 116909) (alpha := 526680) (c := 83983) (floor := 83983)
  all_goals first | exact bound_116909 | decide

theorem mod529_rootline_partial_r18733_s251 (s : ℕ) :
    let n := 2520*(24433981*s+11612172)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 116909) (alpha := 526680) (c := 250303) (floor := 83983)
  all_goals first | exact bound_116909 | decide

theorem mod529_rootline_partial_r21164_s418 (s : ℕ) :
    let n := 2520*(24433981*s+19328166)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 116909) (alpha := 526680) (c := 416623) (floor := 83983)
  all_goals first | exact bound_116909 | decide

theorem mod529_rootline_partial_r28457_s390 (s : ℕ) :
    let n := 2520*(24433981*s+18042167)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 116909) (alpha := 526680) (c := 388903) (floor := 83983)
  all_goals first | exact bound_116909 | decide

private theorem bound_130663 (q : ℕ) (hq : 10949 ≤ q) : 13+2 < σ 0 (130663*q) := by
  let S : Finset ℕ := {1, 13, 19, 23, 247, 299, 437, 529}
  let T : Finset ℕ := {247, 299, 437, 529, 5681, 6877, 10051, 130663}
  have bound := paired_divisors (d := 130663) (q := q) (lo := 529) (hi := 247) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 13+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r2574_s479 (s : ℕ) :
    let n := 2520*(24433981*s+22127105)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 130663) (alpha := 471240) (c := 426749) (floor := 10949)
  all_goals first | exact bound_130663 | decide

theorem mod529_rootline_partial_r5291_s230 (s : ℕ) :
    let n := 2520*(24433981*s+10628761)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 130663) (alpha := 471240) (c := 204989) (floor := 10949)
  all_goals first | exact bound_130663 | decide

theorem mod529_rootline_partial_r13442_s12 (s : ℕ) :
    let n := 2520*(24433981*s+567710)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 130663) (alpha := 471240) (c := 10949) (floor := 10949)
  all_goals first | exact bound_130663 | decide

theorem mod529_rootline_partial_r24310_s74 (s : ℕ) :
    let n := 2520*(24433981*s+3442296)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 130663) (alpha := 471240) (c := 66389) (floor := 10949)
  all_goals first | exact bound_130663 | decide

theorem mod529_rootline_partial_r32461_s385 (s : ℕ) :
    let n := 2520*(24433981*s+17815226)
    let k := 13
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 130663) (alpha := 471240) (c := 343589) (floor := 10949)
  all_goals first | exact bound_130663 | decide

private theorem bound_245157 (q : ℕ) (hq : 7451 ≤ q) : 33+2 < σ 0 (245157*q) := by
  let S : Finset ℕ := {1, 3, 11, 17, 19, 23, 33, 51, 57, 69, 187, 209, 253, 323, 391, 437, 561, 627}
  let T : Finset ℕ := {391, 437, 561, 627, 759, 969, 1173, 1311, 3553, 4301, 4807, 7429, 10659, 12903, 14421, 22287, 81719, 245157}
  have bound := paired_divisors (d := 245157) (q := q) (lo := 627) (hi := 391) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 33+2 < S.card + T.card) bound

theorem mod23_rootline_partial_r32032_c15 (s : ℕ) :
    let n := 2520*(1062347*s+724867)
    let k := 33
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 245157) (alpha := 10920) (c := 7451) (floor := 7451)
  all_goals first | exact bound_245157 | decide

private theorem bound_404685 (q : ℕ) (hq : 25463 ≤ q) : 45+2 < σ 0 (404685*q) := by
  let S : Finset ℕ := {1, 3, 5, 9, 15, 17, 23, 45, 51, 69, 85, 115, 153, 207, 255, 345, 391, 529, 765, 1035, 1173, 1587, 1955, 2645}
  let T : Finset ℕ := {153, 207, 255, 345, 391, 529, 765, 1035, 1173, 1587, 1955, 2645, 3519, 4761, 5865, 7935, 8993, 17595, 23805, 26979, 44965, 80937, 134895, 404685}
  have bound := paired_divisors (d := 404685) (q := q) (lo := 2645) (hi := 153) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 45+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r2574_s172 (s : ℕ) :
    let n := 2520*(24433981*s+7947082)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 404685) (alpha := 152152) (c := 49487) (floor := 25463)
  all_goals first | exact bound_404685 | decide

theorem mod529_rootline_partial_r9867_s144 (s : ℕ) :
    let n := 2520*(24433981*s+6661083)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 404685) (alpha := 152152) (c := 41479) (floor := 25463)
  all_goals first | exact bound_404685 | decide

theorem mod529_rootline_partial_r17160_s116 (s : ℕ) :
    let n := 2520*(24433981*s+5375084)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 404685) (alpha := 152152) (c := 33471) (floor := 25463)
  all_goals first | exact bound_404685 | decide

theorem mod529_rootline_partial_r24453_s88 (s : ℕ) :
    let n := 2520*(24433981*s+4089085)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 404685) (alpha := 152152) (c := 25463) (floor := 25463)
  all_goals first | exact bound_404685 | decide

theorem mod529_rootline_partial_r29315_s422 (s : ℕ) :
    let n := 2520*(24433981*s+19521073)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 404685) (alpha := 152152) (c := 121559) (floor := 25463)
  all_goals first | exact bound_404685 | decide

theorem mod529_rootline_partial_r36608_s394 (s : ℕ) :
    let n := 2520*(24433981*s+18235074)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 404685) (alpha := 152152) (c := 113551) (floor := 25463)
  all_goals first | exact bound_404685 | decide

private theorem bound_452295 (q : ℕ) (hq : 1709 ≤ q) : 45+2 < σ 0 (452295*q) := by
  let S : Finset ℕ := {1, 3, 5, 9, 15, 19, 23, 45, 57, 69, 95, 115, 171, 207, 285, 345, 437, 529, 855, 1035, 1311, 1587, 2185, 2645}
  let T : Finset ℕ := {171, 207, 285, 345, 437, 529, 855, 1035, 1311, 1587, 2185, 2645, 3933, 4761, 6555, 7935, 10051, 19665, 23805, 30153, 50255, 90459, 150765, 452295}
  have bound := paired_divisors (d := 452295) (q := q) (lo := 2645) (hi := 171) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 45+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r2431_s380 (s : ℕ) :
    let n := 2520*(24433981*s+17554251)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 452295) (alpha := 136136) (c := 97805) (floor := 1709)
  all_goals first | exact bound_452295 | decide

theorem mod529_rootline_partial_r10582_s162 (s : ℕ) :
    let n := 2520*(24433981*s+7493200)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 452295) (alpha := 136136) (c := 41749) (floor := 1709)
  all_goals first | exact bound_452295 | decide

theorem mod529_rootline_partial_r18733_s473 (s : ℕ) :
    let n := 2520*(24433981*s+21866130)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 452295) (alpha := 136136) (c := 121829) (floor := 1709)
  all_goals first | exact bound_452295 | decide

theorem mod529_rootline_partial_r29601_s6 (s : ℕ) :
    let n := 2520*(24433981*s+306735)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 452295) (alpha := 136136) (c := 1709) (floor := 1709)
  all_goals first | exact bound_452295 | decide

theorem mod529_rootline_partial_r37752_s317 (s : ℕ) :
    let n := 2520*(24433981*s+14679665)
    let k := 45
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 452295) (alpha := 136136) (c := 81789) (floor := 1709)
  all_goals first | exact bound_452295 | decide

private theorem bound_755412 (q : ℕ) (hq : 22603 ≤ q) : 84+2 < σ 0 (755412*q) := by
  let S : Finset ℕ := {1, 2, 3, 4, 6, 7, 12, 14, 17, 21, 23, 28, 34, 42, 46, 51, 68, 69, 84, 92, 102, 119, 138, 161, 204, 238, 276, 322, 357, 391, 476, 483, 529, 644, 714, 782, 966, 1058, 1173, 1428, 1564, 1587, 1932, 2116}
  let T : Finset ℕ := {357, 391, 476, 483, 529, 644, 714, 782, 966, 1058, 1173, 1428, 1564, 1587, 1932, 2116, 2346, 2737, 3174, 3703, 4692, 5474, 6348, 7406, 8211, 8993, 10948, 11109, 14812, 16422, 17986, 22218, 26979, 32844, 35972, 44436, 53958, 62951, 107916, 125902, 188853, 251804, 377706, 755412}
  have bound := paired_divisors (d := 755412) (q := q) (lo := 2116) (hi := 357) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 84+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r5291_s425 (s : ℕ) :
    let n := 2520*(24433981*s+19635616)
    let k := 84
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 755412) (alpha := 81510) (c := 65503) (floor := 22603)
  all_goals first | exact bound_755412 | decide

theorem mod529_rootline_partial_r19877_s369 (s : ℕ) :
    let n := 2520*(24433981*s+17063618)
    let k := 84
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 755412) (alpha := 81510) (c := 56923) (floor := 22603)
  all_goals first | exact bound_755412 | decide

theorem mod529_rootline_partial_r27170_s341 (s : ℕ) :
    let n := 2520*(24433981*s+15777619)
    let k := 84
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 755412) (alpha := 81510) (c := 52633) (floor := 22603)
  all_goals first | exact bound_755412 | decide

theorem mod529_rootline_partial_r29601_s508 (s : ℕ) :
    let n := 2520*(24433981*s+23493613)
    let k := 84
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 755412) (alpha := 81510) (c := 78373) (floor := 22603)
  all_goals first | exact bound_755412 | decide

theorem mod529_rootline_partial_r32032_s146 (s : ℕ) :
    let n := 2520*(24433981*s+6775626)
    let k := 84
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 755412) (alpha := 81510) (c := 22603) (floor := 22603)
  all_goals first | exact bound_755412 | decide

theorem mod529_rootline_partial_r44187_s452 (s : ℕ) :
    let n := 2520*(24433981*s+20921615)
    let k := 84
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 755412) (alpha := 81510) (c := 69793) (floor := 22603)
  all_goals first | exact bound_755412 | decide

private theorem bound_904590 (q : ℕ) (hq : 1709 ≤ q) : 90+2 < σ 0 (904590*q) := by
  let S : Finset ℕ := {1, 2, 3, 5, 6, 9, 10, 15, 18, 19, 23, 30, 38, 45, 46, 57, 69, 90, 95, 114, 115, 138, 171, 190, 207, 230, 285, 342, 345, 414, 437, 529, 570, 690, 855, 874, 1035, 1058, 1311, 1587, 1710, 2070, 2185, 2622, 2645, 3174, 3933}
  let T : Finset ℕ := {230, 285, 342, 345, 414, 437, 529, 570, 690, 855, 874, 1035, 1058, 1311, 1587, 1710, 2070, 2185, 2622, 2645, 3174, 3933, 4370, 4761, 5290, 6555, 7866, 7935, 9522, 10051, 13110, 15870, 19665, 20102, 23805, 30153, 39330, 47610, 50255, 60306, 90459, 100510, 150765, 180918, 301530, 452295, 904590}
  have bound := paired_divisors (d := 904590) (q := q) (lo := 3933) (hi := 230) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 90+2 < S.card + T.card) bound

theorem mod529_rootline_partial_r4862_s231 (s : ℕ) :
    let n := 2520*(24433981*s+10674521)
    let k := 90
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 904590) (alpha := 68068) (c := 29737) (floor := 1709)
  all_goals first | exact bound_904590 | decide

theorem mod529_rootline_partial_r13013_s13 (s : ℕ) :
    let n := 2520*(24433981*s+613470)
    let k := 90
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 904590) (alpha := 68068) (c := 1709) (floor := 1709)
  all_goals first | exact bound_904590 | decide

theorem mod529_rootline_partial_r21164_s324 (s : ℕ) :
    let n := 2520*(24433981*s+14986400)
    let k := 90
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 904590) (alpha := 68068) (c := 41749) (floor := 1709)
  all_goals first | exact bound_904590 | decide

theorem mod529_rootline_partial_r29315_s106 (s : ℕ) :
    let n := 2520*(24433981*s+4925349)
    let k := 90
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 904590) (alpha := 68068) (c := 13721) (floor := 1709)
  all_goals first | exact bound_904590 | decide

theorem mod529_rootline_partial_r32032_s386 (s : ℕ) :
    let n := 2520*(24433981*s+17860986)
    let k := 90
    24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  apply paired_row (d := 904590) (alpha := 68068) (c := 49757) (floor := 1709)
  all_goals first | exact bound_904590 | decide

#print axioms paired_divisors
#print axioms mod529_rootline_partial_r32032_s386
end Batch
namespace Coverage

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The divisor budget in shifted form, implied by the original candidate condition. -/
def Budget (n : ℕ) := ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n-k) ≤ k+2

theorem budget_of_candidate {n : ℕ} (hc : ∀ m < n, m + σ 0 m ≤ n+2) : Budget n := by
  intro k hk hkn
  have h := hc (n-k) (by omega)
  omega

private theorem excluded_residue {r j m k A B t : ℕ} (hm : 0 < m)
    (hA : A = 46189*m) (hB : B = 46189*j+r)
    (row : ∀ u : ℕ, let n := 2520*(A*u+B)
      24 < n ∧ 0 < k ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k))
    (hb : Budget (2520*(46189*t+r))) : t % m ≠ j := by
  intro hj
  have ht := Nat.mod_add_div t m
  rw [hj] at ht
  have heq : A*(t/m)+B = 46189*t+r := by
    rw [hA, hB, Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add]
    congr 1
    omega
  have h := row (t/m)
  dsimp only at h
  rw [heq] at h
  exact (not_lt_of_ge (hb k h.2.1 h.2.2.1)) h.2.2.2.2


def allowed_0 (t : ℕ) : Prop := t % 23 ≠ 5 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 20 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 191 ∧ t % 529 ≠ 400 ∧ t % 529 ≠ 360 ∧ t % 529 ≠ 200 ∧ t % 529 ≠ 40 ∧ t % 529 ≠ 431 ∧ t % 529 ≠ 271 ∧ t % 529 ≠ 320
instance (t : ℕ) : Decidable (allowed_0 t) := by unfold allowed_0; infer_instance
theorem remaining_0 (t : ℕ) (hb : Budget (2520*(46189*t+0))) : allowed_0 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 5) (r := 0) (A := 1062347) (B := 230945) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r0_c5 hb,
    excluded_residue (m := 23) (j := 10) (r := 0) (A := 1062347) (B := 461890) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r0_c10 hb,
    excluded_residue (m := 23) (j := 11) (r := 0) (A := 1062347) (B := 508079) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r0_c11 hb,
    excluded_residue (m := 23) (j := 20) (r := 0) (A := 1062347) (B := 923780) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r0_c20 hb,
    excluded_residue (m := 23) (j := 22) (r := 0) (A := 1062347) (B := 1016158) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r0_c22 hb,
    excluded_residue (m := 529) (j := 191) (r := 0) (A := 24433981) (B := 8822099) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s191 hb,
    excluded_residue (m := 529) (j := 400) (r := 0) (A := 24433981) (B := 18475600) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s400 hb,
    excluded_residue (m := 529) (j := 360) (r := 0) (A := 24433981) (B := 16628040) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s360 hb,
    excluded_residue (m := 529) (j := 200) (r := 0) (A := 24433981) (B := 9237800) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s200 hb,
    excluded_residue (m := 529) (j := 40) (r := 0) (A := 24433981) (B := 1847560) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s40 hb,
    excluded_residue (m := 529) (j := 431) (r := 0) (A := 24433981) (B := 19907459) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s431 hb,
    excluded_residue (m := 529) (j := 271) (r := 0) (A := 24433981) (B := 12517219) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s271 hb,
    excluded_residue (m := 529) (j := 320) (r := 0) (A := 24433981) (B := 14780480) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r0_s320 hb⟩


theorem count_0 : ((List.range 529).countP (fun t => decide (allowed_0 t))) = 406 := by decide +kernel


def allowed_858 (t : ℕ) : Prop := t % 23 ≠ 4 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 19 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 1 ∧ t % 529 ≠ 210 ∧ t % 529 ≠ 170 ∧ t % 529 ≠ 10 ∧ t % 529 ≠ 241 ∧ t % 529 ≠ 379 ∧ t % 529 ≠ 81 ∧ t % 529 ≠ 130
instance (t : ℕ) : Decidable (allowed_858 t) := by unfold allowed_858; infer_instance
theorem remaining_858 (t : ℕ) (hb : Budget (2520*(46189*t+858))) : allowed_858 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 4) (r := 858) (A := 1062347) (B := 185614) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r858_c4 hb,
    excluded_residue (m := 23) (j := 5) (r := 858) (A := 1062347) (B := 231803) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r858_c5 hb,
    excluded_residue (m := 23) (j := 8) (r := 858) (A := 1062347) (B := 370370) (k := 36) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r858_c8 hb,
    excluded_residue (m := 23) (j := 14) (r := 858) (A := 1062347) (B := 647504) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r858_c14 hb,
    excluded_residue (m := 23) (j := 16) (r := 858) (A := 1062347) (B := 739882) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r858_c16 hb,
    excluded_residue (m := 23) (j := 19) (r := 858) (A := 1062347) (B := 878449) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r858_c19 hb,
    excluded_residue (m := 23) (j := 22) (r := 858) (A := 1062347) (B := 1017016) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r858_c22 hb,
    excluded_residue (m := 529) (j := 1) (r := 858) (A := 24433981) (B := 47047) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s1 hb,
    excluded_residue (m := 529) (j := 210) (r := 858) (A := 24433981) (B := 9700548) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s210 hb,
    excluded_residue (m := 529) (j := 170) (r := 858) (A := 24433981) (B := 7852988) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s170 hb,
    excluded_residue (m := 529) (j := 10) (r := 858) (A := 24433981) (B := 462748) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s10 hb,
    excluded_residue (m := 529) (j := 241) (r := 858) (A := 24433981) (B := 11132407) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s241 hb,
    excluded_residue (m := 529) (j := 379) (r := 858) (A := 24433981) (B := 17506489) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s379 hb,
    excluded_residue (m := 529) (j := 81) (r := 858) (A := 24433981) (B := 3742167) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s81 hb,
    excluded_residue (m := 529) (j := 130) (r := 858) (A := 24433981) (B := 6005428) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r858_s130 hb⟩


theorem count_858 : ((List.range 529).countP (fun t => decide (allowed_858 t))) = 360 := by decide +kernel


def allowed_1287 (t : ℕ) : Prop := t % 23 ≠ 1 ∧ t % 23 ≠ 2 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 19 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 115 ∧ t % 529 ≠ 75 ∧ t % 529 ≠ 444 ∧ t % 529 ≠ 146 ∧ t % 529 ≠ 284 ∧ t % 529 ≠ 515 ∧ t % 529 ≠ 35 ∧ t % 529 ≠ 435
instance (t : ℕ) : Decidable (allowed_1287 t) := by unfold allowed_1287; infer_instance
theorem remaining_1287 (t : ℕ) (hb : Budget (2520*(46189*t+1287))) : allowed_1287 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 1) (r := 1287) (A := 1062347) (B := 47476) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1287_c1 hb,
    excluded_residue (m := 23) (j := 2) (r := 1287) (A := 1062347) (B := 93665) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1287_c2 hb,
    excluded_residue (m := 23) (j := 10) (r := 1287) (A := 1062347) (B := 463177) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1287_c10 hb,
    excluded_residue (m := 23) (j := 11) (r := 1287) (A := 1062347) (B := 509366) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1287_c11 hb,
    excluded_residue (m := 23) (j := 13) (r := 1287) (A := 1062347) (B := 601744) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1287_c13 hb,
    excluded_residue (m := 23) (j := 19) (r := 1287) (A := 1062347) (B := 878878) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1287_c19 hb,
    excluded_residue (m := 23) (j := 22) (r := 1287) (A := 1062347) (B := 1017445) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1287_c22 hb,
    excluded_residue (m := 529) (j := 115) (r := 1287) (A := 24433981) (B := 5313022) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s115 hb,
    excluded_residue (m := 529) (j := 75) (r := 1287) (A := 24433981) (B := 3465462) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s75 hb,
    excluded_residue (m := 529) (j := 444) (r := 1287) (A := 24433981) (B := 20509203) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s444 hb,
    excluded_residue (m := 529) (j := 146) (r := 1287) (A := 24433981) (B := 6744881) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s146 hb,
    excluded_residue (m := 529) (j := 284) (r := 1287) (A := 24433981) (B := 13118963) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s284 hb,
    excluded_residue (m := 529) (j := 515) (r := 1287) (A := 24433981) (B := 23788622) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s515 hb,
    excluded_residue (m := 529) (j := 35) (r := 1287) (A := 24433981) (B := 1617902) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s35 hb,
    excluded_residue (m := 529) (j := 435) (r := 1287) (A := 24433981) (B := 20093502) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1287_s435 hb⟩


theorem count_1287 : ((List.range 529).countP (fun t => decide (allowed_1287 t))) = 360 := by decide +kernel


def allowed_1716 (t : ℕ) : Prop := t % 23 ≠ 8 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 21 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 140 ∧ t % 529 ≠ 509 ∧ t % 529 ≠ 349 ∧ t % 529 ≠ 51 ∧ t % 529 ≠ 189 ∧ t % 529 ≠ 420 ∧ t % 529 ≠ 469 ∧ t % 529 ≠ 340 ∧ t % 529 ≠ 20
instance (t : ℕ) : Decidable (allowed_1716 t) := by unfold allowed_1716; infer_instance
theorem remaining_1716 (t : ℕ) (hb : Budget (2520*(46189*t+1716))) : allowed_1716 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 8) (r := 1716) (A := 1062347) (B := 371228) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1716_c8 hb,
    excluded_residue (m := 23) (j := 10) (r := 1716) (A := 1062347) (B := 463606) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1716_c10 hb,
    excluded_residue (m := 23) (j := 13) (r := 1716) (A := 1062347) (B := 602173) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1716_c13 hb,
    excluded_residue (m := 23) (j := 15) (r := 1716) (A := 1062347) (B := 694551) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1716_c15 hb,
    excluded_residue (m := 23) (j := 16) (r := 1716) (A := 1062347) (B := 740740) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1716_c16 hb,
    excluded_residue (m := 23) (j := 21) (r := 1716) (A := 1062347) (B := 971685) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1716_c21 hb,
    excluded_residue (m := 23) (j := 22) (r := 1716) (A := 1062347) (B := 1017874) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r1716_c22 hb,
    excluded_residue (m := 529) (j := 140) (r := 1716) (A := 24433981) (B := 6468176) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s140 hb,
    excluded_residue (m := 529) (j := 509) (r := 1716) (A := 24433981) (B := 23511917) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s509 hb,
    excluded_residue (m := 529) (j := 349) (r := 1716) (A := 24433981) (B := 16121677) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s349 hb,
    excluded_residue (m := 529) (j := 51) (r := 1716) (A := 24433981) (B := 2357355) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s51 hb,
    excluded_residue (m := 529) (j := 189) (r := 1716) (A := 24433981) (B := 8731437) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s189 hb,
    excluded_residue (m := 529) (j := 420) (r := 1716) (A := 24433981) (B := 19401096) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s420 hb,
    excluded_residue (m := 529) (j := 469) (r := 1716) (A := 24433981) (B := 21664357) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s469 hb,
    excluded_residue (m := 529) (j := 340) (r := 1716) (A := 24433981) (B := 15705976) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s340 hb,
    excluded_residue (m := 529) (j := 20) (r := 1716) (A := 24433981) (B := 925496) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r1716_s20 hb⟩


theorem count_1716 : ((List.range 529).countP (fun t => decide (allowed_1716 t))) = 359 := by decide +kernel


def allowed_2431 (t : ℕ) : Prop := t % 23 ≠ 3 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 17 ∧ t % 529 ≠ 69 ∧ t % 529 ≠ 207 ∧ t % 529 ≠ 438 ∧ t % 529 ≠ 487 ∧ t % 529 ≠ 380 ∧ t % 529 ≠ 358 ∧ t % 529 ≠ 38 ∧ t % 529 ≠ 527 ∧ t % 529 ≠ 367
instance (t : ℕ) : Decidable (allowed_2431 t) := by unfold allowed_2431; infer_instance
theorem remaining_2431 (t : ℕ) (hb : Budget (2520*(46189*t+2431))) : allowed_2431 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 3) (r := 2431) (A := 1062347) (B := 140998) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2431_c3 hb,
    excluded_residue (m := 23) (j := 5) (r := 2431) (A := 1062347) (B := 233376) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2431_c5 hb,
    excluded_residue (m := 23) (j := 10) (r := 2431) (A := 1062347) (B := 464321) (k := 7) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2431_c10 hb,
    excluded_residue (m := 23) (j := 11) (r := 2431) (A := 1062347) (B := 510510) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2431_c11 hb,
    excluded_residue (m := 23) (j := 16) (r := 2431) (A := 1062347) (B := 741455) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2431_c16 hb,
    excluded_residue (m := 23) (j := 17) (r := 2431) (A := 1062347) (B := 787644) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2431_c17 hb,
    excluded_residue (m := 529) (j := 69) (r := 2431) (A := 24433981) (B := 3189472) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s69 hb,
    excluded_residue (m := 529) (j := 207) (r := 2431) (A := 24433981) (B := 9563554) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s207 hb,
    excluded_residue (m := 529) (j := 438) (r := 2431) (A := 24433981) (B := 20233213) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s438 hb,
    excluded_residue (m := 529) (j := 487) (r := 2431) (A := 24433981) (B := 22496474) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s487 hb,
    excluded_residue (m := 529) (j := 380) (r := 2431) (A := 24433981) (B := 17554251) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s380 hb,
    excluded_residue (m := 529) (j := 358) (r := 2431) (A := 24433981) (B := 16538093) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s358 hb,
    excluded_residue (m := 529) (j := 38) (r := 2431) (A := 24433981) (B := 1757613) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s38 hb,
    excluded_residue (m := 529) (j := 527) (r := 2431) (A := 24433981) (B := 24344034) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s527 hb,
    excluded_residue (m := 529) (j := 367) (r := 2431) (A := 24433981) (B := 16953794) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2431_s367 hb⟩


theorem count_2431 : ((List.range 529).countP (fun t => decide (allowed_2431 t))) = 382 := by decide +kernel


def allowed_2574 (t : ℕ) : Prop := t % 23 ≠ 2 ∧ t % 23 ≠ 4 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 21 ∧ t % 529 ≠ 230 ∧ t % 529 ≠ 279 ∧ t % 529 ≠ 399 ∧ t % 529 ≠ 172 ∧ t % 529 ≠ 150 ∧ t % 529 ≠ 359 ∧ t % 529 ≠ 479 ∧ t % 529 ≠ 319 ∧ t % 529 ≠ 390 ∧ t % 529 ≠ 528
instance (t : ℕ) : Decidable (allowed_2574 t) := by unfold allowed_2574; infer_instance
theorem remaining_2574 (t : ℕ) (hb : Budget (2520*(46189*t+2574))) : allowed_2574 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 2) (r := 2574) (A := 1062347) (B := 94952) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2574_c2 hb,
    excluded_residue (m := 23) (j := 4) (r := 2574) (A := 1062347) (B := 187330) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2574_c4 hb,
    excluded_residue (m := 23) (j := 10) (r := 2574) (A := 1062347) (B := 464464) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2574_c10 hb,
    excluded_residue (m := 23) (j := 15) (r := 2574) (A := 1062347) (B := 695409) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2574_c15 hb,
    excluded_residue (m := 23) (j := 16) (r := 2574) (A := 1062347) (B := 741598) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2574_c16 hb,
    excluded_residue (m := 23) (j := 21) (r := 2574) (A := 1062347) (B := 972543) (k := 28) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r2574_c21 hb,
    excluded_residue (m := 529) (j := 230) (r := 2574) (A := 24433981) (B := 10626044) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s230 hb,
    excluded_residue (m := 529) (j := 279) (r := 2574) (A := 24433981) (B := 12889305) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s279 hb,
    excluded_residue (m := 529) (j := 399) (r := 2574) (A := 24433981) (B := 18431985) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s399 hb,
    excluded_residue (m := 529) (j := 172) (r := 2574) (A := 24433981) (B := 7947082) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s172 hb,
    excluded_residue (m := 529) (j := 150) (r := 2574) (A := 24433981) (B := 6930924) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s150 hb,
    excluded_residue (m := 529) (j := 359) (r := 2574) (A := 24433981) (B := 16584425) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s359 hb,
    excluded_residue (m := 529) (j := 479) (r := 2574) (A := 24433981) (B := 22127105) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s479 hb,
    excluded_residue (m := 529) (j := 319) (r := 2574) (A := 24433981) (B := 14736865) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s319 hb,
    excluded_residue (m := 529) (j := 390) (r := 2574) (A := 24433981) (B := 18016284) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s390 hb,
    excluded_residue (m := 529) (j := 528) (r := 2574) (A := 24433981) (B := 24390366) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r2574_s528 hb⟩


theorem count_2574 : ((List.range 529).countP (fun t => decide (allowed_2574 t))) = 381 := by decide +kernel


def allowed_4862 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 20 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 231 ∧ t % 529 ≠ 165 ∧ t % 529 ≠ 5 ∧ t % 529 ≠ 236 ∧ t % 529 ≠ 374 ∧ t % 529 ≠ 76 ∧ t % 529 ≠ 125 ∧ t % 529 ≠ 525 ∧ t % 529 ≠ 205
instance (t : ℕ) : Decidable (allowed_4862 t) := by unfold allowed_4862; infer_instance
theorem remaining_4862 (t : ℕ) (hb : Budget (2520*(46189*t+4862))) : allowed_4862 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 4862) (A := 1062347) (B := 4862) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r4862_c0 hb,
    excluded_residue (m := 23) (j := 9) (r := 4862) (A := 1062347) (B := 420563) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r4862_c9 hb,
    excluded_residue (m := 23) (j := 11) (r := 4862) (A := 1062347) (B := 512941) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r4862_c11 hb,
    excluded_residue (m := 23) (j := 17) (r := 4862) (A := 1062347) (B := 790075) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r4862_c17 hb,
    excluded_residue (m := 23) (j := 20) (r := 4862) (A := 1062347) (B := 928642) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r4862_c20 hb,
    excluded_residue (m := 23) (j := 22) (r := 4862) (A := 1062347) (B := 1021020) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r4862_c22 hb,
    excluded_residue (m := 529) (j := 231) (r := 4862) (A := 24433981) (B := 10674521) (k := 90) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s231 hb,
    excluded_residue (m := 529) (j := 165) (r := 4862) (A := 24433981) (B := 7626047) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s165 hb,
    excluded_residue (m := 529) (j := 5) (r := 4862) (A := 24433981) (B := 235807) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s5 hb,
    excluded_residue (m := 529) (j := 236) (r := 4862) (A := 24433981) (B := 10905466) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s236 hb,
    excluded_residue (m := 529) (j := 374) (r := 4862) (A := 24433981) (B := 17279548) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s374 hb,
    excluded_residue (m := 529) (j := 76) (r := 4862) (A := 24433981) (B := 3515226) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s76 hb,
    excluded_residue (m := 529) (j := 125) (r := 4862) (A := 24433981) (B := 5778487) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s125 hb,
    excluded_residue (m := 529) (j := 525) (r := 4862) (A := 24433981) (B := 24254087) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s525 hb,
    excluded_residue (m := 529) (j := 205) (r := 4862) (A := 24433981) (B := 9473607) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r4862_s205 hb⟩


theorem count_4862 : ((List.range 529).countP (fun t => decide (allowed_4862 t))) = 382 := by decide +kernel


def allowed_5291 (t : ℕ) : Prop := t % 23 ≠ 5 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 19 ∧ t % 23 ≠ 20 ∧ t % 529 ≠ 230 ∧ t % 529 ≠ 70 ∧ t % 529 ≠ 439 ∧ t % 529 ≠ 141 ∧ t % 529 ≠ 279 ∧ t % 529 ≠ 510 ∧ t % 529 ≠ 30 ∧ t % 529 ≠ 425 ∧ t % 529 ≠ 430 ∧ t % 529 ≠ 110
instance (t : ℕ) : Decidable (allowed_5291 t) := by unfold allowed_5291; infer_instance
theorem remaining_5291 (t : ℕ) (hb : Budget (2520*(46189*t+5291))) : allowed_5291 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 5) (r := 5291) (A := 1062347) (B := 236236) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r5291_c5 hb,
    excluded_residue (m := 23) (j := 6) (r := 5291) (A := 1062347) (B := 282425) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r5291_c6 hb,
    excluded_residue (m := 23) (j := 8) (r := 5291) (A := 1062347) (B := 374803) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r5291_c8 hb,
    excluded_residue (m := 23) (j := 14) (r := 5291) (A := 1062347) (B := 651937) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r5291_c14 hb,
    excluded_residue (m := 23) (j := 19) (r := 5291) (A := 1062347) (B := 882882) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r5291_c19 hb,
    excluded_residue (m := 23) (j := 20) (r := 5291) (A := 1062347) (B := 929071) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r5291_c20 hb,
    excluded_residue (m := 529) (j := 230) (r := 5291) (A := 24433981) (B := 10628761) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s230 hb,
    excluded_residue (m := 529) (j := 70) (r := 5291) (A := 24433981) (B := 3238521) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s70 hb,
    excluded_residue (m := 529) (j := 439) (r := 5291) (A := 24433981) (B := 20282262) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s439 hb,
    excluded_residue (m := 529) (j := 141) (r := 5291) (A := 24433981) (B := 6517940) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s141 hb,
    excluded_residue (m := 529) (j := 279) (r := 5291) (A := 24433981) (B := 12892022) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s279 hb,
    excluded_residue (m := 529) (j := 510) (r := 5291) (A := 24433981) (B := 23561681) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s510 hb,
    excluded_residue (m := 529) (j := 30) (r := 5291) (A := 24433981) (B := 1390961) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s30 hb,
    excluded_residue (m := 529) (j := 425) (r := 5291) (A := 24433981) (B := 19635616) (k := 84) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s425 hb,
    excluded_residue (m := 529) (j := 430) (r := 5291) (A := 24433981) (B := 19866561) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s430 hb,
    excluded_residue (m := 529) (j := 110) (r := 5291) (A := 24433981) (B := 5086081) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r5291_s110 hb⟩


theorem count_5291 : ((List.range 529).countP (fun t => decide (allowed_5291 t))) = 381 := by decide +kernel


def allowed_6149 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 2 ∧ t % 23 ≠ 7 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 14 ∧ t % 529 ≠ 369 ∧ t % 529 ≠ 489 ∧ t % 529 ≠ 240 ∧ t % 529 ≠ 449 ∧ t % 529 ≠ 409 ∧ t % 529 ≠ 249 ∧ t % 529 ≠ 89 ∧ t % 529 ≠ 480 ∧ t % 529 ≠ 320
instance (t : ℕ) : Decidable (allowed_6149 t) := by unfold allowed_6149; infer_instance
theorem remaining_6149 (t : ℕ) (hb : Budget (2520*(46189*t+6149))) : allowed_6149 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 6149) (A := 1062347) (B := 6149) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r6149_c0 hb,
    excluded_residue (m := 23) (j := 2) (r := 6149) (A := 1062347) (B := 98527) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r6149_c2 hb,
    excluded_residue (m := 23) (j := 7) (r := 6149) (A := 1062347) (B := 329472) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r6149_c7 hb,
    excluded_residue (m := 23) (j := 8) (r := 6149) (A := 1062347) (B := 375661) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r6149_c8 hb,
    excluded_residue (m := 23) (j := 11) (r := 6149) (A := 1062347) (B := 514228) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r6149_c11 hb,
    excluded_residue (m := 23) (j := 13) (r := 6149) (A := 1062347) (B := 606606) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r6149_c13 hb,
    excluded_residue (m := 23) (j := 14) (r := 6149) (A := 1062347) (B := 652795) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r6149_c14 hb,
    excluded_residue (m := 529) (j := 369) (r := 6149) (A := 24433981) (B := 17049890) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s369 hb,
    excluded_residue (m := 529) (j := 489) (r := 6149) (A := 24433981) (B := 22592570) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s489 hb,
    excluded_residue (m := 529) (j := 240) (r := 6149) (A := 24433981) (B := 11091509) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s240 hb,
    excluded_residue (m := 529) (j := 449) (r := 6149) (A := 24433981) (B := 20745010) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s449 hb,
    excluded_residue (m := 529) (j := 409) (r := 6149) (A := 24433981) (B := 18897450) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s409 hb,
    excluded_residue (m := 529) (j := 249) (r := 6149) (A := 24433981) (B := 11507210) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s249 hb,
    excluded_residue (m := 529) (j := 89) (r := 6149) (A := 24433981) (B := 4116970) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s89 hb,
    excluded_residue (m := 529) (j := 480) (r := 6149) (A := 24433981) (B := 22176869) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s480 hb,
    excluded_residue (m := 529) (j := 320) (r := 6149) (A := 24433981) (B := 14786629) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r6149_s320 hb⟩


theorem count_6149 : ((List.range 529).countP (fun t => decide (allowed_6149 t))) = 359 := by decide +kernel


def allowed_8151 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 142 ∧ t % 529 ≠ 511 ∧ t % 529 ≠ 213 ∧ t % 529 ≠ 351 ∧ t % 529 ≠ 53 ∧ t % 529 ≠ 102 ∧ t % 529 ≠ 502 ∧ t % 529 ≠ 182
instance (t : ℕ) : Decidable (allowed_8151 t) := by unfold allowed_8151; infer_instance
theorem remaining_8151 (t : ℕ) (hb : Budget (2520*(46189*t+8151))) : allowed_8151 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 8151) (A := 1062347) (B := 8151) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r8151_c0 hb,
    excluded_residue (m := 23) (j := 9) (r := 8151) (A := 1062347) (B := 423852) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r8151_c9 hb,
    excluded_residue (m := 23) (j := 11) (r := 8151) (A := 1062347) (B := 516230) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r8151_c11 hb,
    excluded_residue (m := 23) (j := 14) (r := 8151) (A := 1062347) (B := 654797) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r8151_c14 hb,
    excluded_residue (m := 23) (j := 17) (r := 8151) (A := 1062347) (B := 793364) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r8151_c17 hb,
    excluded_residue (m := 23) (j := 22) (r := 8151) (A := 1062347) (B := 1024309) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r8151_c22 hb,
    excluded_residue (m := 529) (j := 142) (r := 8151) (A := 24433981) (B := 6566989) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s142 hb,
    excluded_residue (m := 529) (j := 511) (r := 8151) (A := 24433981) (B := 23610730) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s511 hb,
    excluded_residue (m := 529) (j := 213) (r := 8151) (A := 24433981) (B := 9846408) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s213 hb,
    excluded_residue (m := 529) (j := 351) (r := 8151) (A := 24433981) (B := 16220490) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s351 hb,
    excluded_residue (m := 529) (j := 53) (r := 8151) (A := 24433981) (B := 2456168) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s53 hb,
    excluded_residue (m := 529) (j := 102) (r := 8151) (A := 24433981) (B := 4719429) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s102 hb,
    excluded_residue (m := 529) (j := 502) (r := 8151) (A := 24433981) (B := 23195029) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s502 hb,
    excluded_residue (m := 529) (j := 182) (r := 8151) (A := 24433981) (B := 8414549) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r8151_s182 hb⟩


theorem count_8151 : ((List.range 529).countP (fun t => decide (allowed_8151 t))) = 383 := by decide +kernel


def allowed_9009 (t : ℕ) : Prop := t % 23 ≠ 3 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 20 ∧ t % 529 ≠ 23 ∧ t % 529 ≠ 161 ∧ t % 529 ≠ 392 ∧ t % 529 ≠ 441 ∧ t % 529 ≠ 312 ∧ t % 529 ≠ 521 ∧ t % 529 ≠ 481 ∧ t % 529 ≠ 321
instance (t : ℕ) : Decidable (allowed_9009 t) := by unfold allowed_9009; infer_instance
theorem remaining_9009 (t : ℕ) (hb : Budget (2520*(46189*t+9009))) : allowed_9009 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 3) (r := 9009) (A := 1062347) (B := 147576) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9009_c3 hb,
    excluded_residue (m := 23) (j := 5) (r := 9009) (A := 1062347) (B := 239954) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9009_c5 hb,
    excluded_residue (m := 23) (j := 10) (r := 9009) (A := 1062347) (B := 470899) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9009_c10 hb,
    excluded_residue (m := 23) (j := 11) (r := 9009) (A := 1062347) (B := 517088) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9009_c11 hb,
    excluded_residue (m := 23) (j := 16) (r := 9009) (A := 1062347) (B := 748033) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9009_c16 hb,
    excluded_residue (m := 23) (j := 17) (r := 9009) (A := 1062347) (B := 794222) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9009_c17 hb,
    excluded_residue (m := 23) (j := 20) (r := 9009) (A := 1062347) (B := 932789) (k := 36) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9009_c20 hb,
    excluded_residue (m := 529) (j := 23) (r := 9009) (A := 24433981) (B := 1071356) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s23 hb,
    excluded_residue (m := 529) (j := 161) (r := 9009) (A := 24433981) (B := 7445438) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s161 hb,
    excluded_residue (m := 529) (j := 392) (r := 9009) (A := 24433981) (B := 18115097) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s392 hb,
    excluded_residue (m := 529) (j := 441) (r := 9009) (A := 24433981) (B := 20378358) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s441 hb,
    excluded_residue (m := 529) (j := 312) (r := 9009) (A := 24433981) (B := 14419977) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s312 hb,
    excluded_residue (m := 529) (j := 521) (r := 9009) (A := 24433981) (B := 24073478) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s521 hb,
    excluded_residue (m := 529) (j := 481) (r := 9009) (A := 24433981) (B := 22225918) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s481 hb,
    excluded_residue (m := 529) (j := 321) (r := 9009) (A := 24433981) (B := 14835678) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9009_s321 hb⟩


theorem count_9009 : ((List.range 529).countP (fun t => decide (allowed_9009 t))) = 360 := by decide +kernel


def allowed_9867 (t : ℕ) : Prop := t % 23 ≠ 2 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 20 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 371 ∧ t % 529 ≠ 144 ∧ t % 529 ≠ 122 ∧ t % 529 ≠ 331 ∧ t % 529 ≠ 291 ∧ t % 529 ≠ 362 ∧ t % 529 ≠ 500 ∧ t % 529 ≠ 202 ∧ t % 529 ≠ 251
instance (t : ℕ) : Decidable (allowed_9867 t) := by unfold allowed_9867; infer_instance
theorem remaining_9867 (t : ℕ) (hb : Budget (2520*(46189*t+9867))) : allowed_9867 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 2) (r := 9867) (A := 1062347) (B := 102245) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9867_c2 hb,
    excluded_residue (m := 23) (j := 5) (r := 9867) (A := 1062347) (B := 240812) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9867_c5 hb,
    excluded_residue (m := 23) (j := 10) (r := 9867) (A := 1062347) (B := 471757) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9867_c10 hb,
    excluded_residue (m := 23) (j := 11) (r := 9867) (A := 1062347) (B := 517946) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9867_c11 hb,
    excluded_residue (m := 23) (j := 16) (r := 9867) (A := 1062347) (B := 748891) (k := 28) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9867_c16 hb,
    excluded_residue (m := 23) (j := 20) (r := 9867) (A := 1062347) (B := 933647) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9867_c20 hb,
    excluded_residue (m := 23) (j := 22) (r := 9867) (A := 1062347) (B := 1026025) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r9867_c22 hb,
    excluded_residue (m := 529) (j := 371) (r := 9867) (A := 24433981) (B := 17145986) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s371 hb,
    excluded_residue (m := 529) (j := 144) (r := 9867) (A := 24433981) (B := 6661083) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s144 hb,
    excluded_residue (m := 529) (j := 122) (r := 9867) (A := 24433981) (B := 5644925) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s122 hb,
    excluded_residue (m := 529) (j := 331) (r := 9867) (A := 24433981) (B := 15298426) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s331 hb,
    excluded_residue (m := 529) (j := 291) (r := 9867) (A := 24433981) (B := 13450866) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s291 hb,
    excluded_residue (m := 529) (j := 362) (r := 9867) (A := 24433981) (B := 16730285) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s362 hb,
    excluded_residue (m := 529) (j := 500) (r := 9867) (A := 24433981) (B := 23104367) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s500 hb,
    excluded_residue (m := 529) (j := 202) (r := 9867) (A := 24433981) (B := 9340045) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s202 hb,
    excluded_residue (m := 529) (j := 251) (r := 9867) (A := 24433981) (B := 11603306) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r9867_s251 hb⟩


theorem count_9867 : ((List.range 529).countP (fun t => decide (allowed_9867 t))) = 359 := by decide +kernel


def allowed_10582 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 20 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 162 ∧ t % 529 ≠ 140 ∧ t % 529 ≠ 349 ∧ t % 529 ≠ 309 ∧ t % 529 ≠ 149 ∧ t % 529 ≠ 380 ∧ t % 529 ≠ 518 ∧ t % 529 ≠ 220 ∧ t % 529 ≠ 269
instance (t : ℕ) : Decidable (allowed_10582 t) := by unfold allowed_10582; infer_instance
theorem remaining_10582 (t : ℕ) (hb : Budget (2520*(46189*t+10582))) : allowed_10582 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 10582) (A := 1062347) (B := 10582) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r10582_c0 hb,
    excluded_residue (m := 23) (j := 5) (r := 10582) (A := 1062347) (B := 241527) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r10582_c5 hb,
    excluded_residue (m := 23) (j := 6) (r := 10582) (A := 1062347) (B := 287716) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r10582_c6 hb,
    excluded_residue (m := 23) (j := 15) (r := 10582) (A := 1062347) (B := 703417) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r10582_c15 hb,
    excluded_residue (m := 23) (j := 17) (r := 10582) (A := 1062347) (B := 795795) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r10582_c17 hb,
    excluded_residue (m := 23) (j := 20) (r := 10582) (A := 1062347) (B := 934362) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r10582_c20 hb,
    excluded_residue (m := 23) (j := 22) (r := 10582) (A := 1062347) (B := 1026740) (k := 7) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r10582_c22 hb,
    excluded_residue (m := 529) (j := 162) (r := 10582) (A := 24433981) (B := 7493200) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s162 hb,
    excluded_residue (m := 529) (j := 140) (r := 10582) (A := 24433981) (B := 6477042) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s140 hb,
    excluded_residue (m := 529) (j := 349) (r := 10582) (A := 24433981) (B := 16130543) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s349 hb,
    excluded_residue (m := 529) (j := 309) (r := 10582) (A := 24433981) (B := 14282983) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s309 hb,
    excluded_residue (m := 529) (j := 149) (r := 10582) (A := 24433981) (B := 6892743) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s149 hb,
    excluded_residue (m := 529) (j := 380) (r := 10582) (A := 24433981) (B := 17562402) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s380 hb,
    excluded_residue (m := 529) (j := 518) (r := 10582) (A := 24433981) (B := 23936484) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s518 hb,
    excluded_residue (m := 529) (j := 220) (r := 10582) (A := 24433981) (B := 10172162) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s220 hb,
    excluded_residue (m := 529) (j := 269) (r := 10582) (A := 24433981) (B := 12435423) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r10582_s269 hb⟩


theorem count_10582 : ((List.range 529).countP (fun t => decide (allowed_10582 t))) = 359 := by decide +kernel


def allowed_12155 (t : ℕ) : Prop := t % 23 ≠ 3 ∧ t % 23 ≠ 4 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 18 ∧ t % 529 ≠ 506 ∧ t % 529 ≠ 208 ∧ t % 529 ≠ 346 ∧ t % 529 ≠ 48 ∧ t % 529 ≠ 97 ∧ t % 529 ≠ 497 ∧ t % 529 ≠ 177 ∧ t % 529 ≠ 137
instance (t : ℕ) : Decidable (allowed_12155 t) := by unfold allowed_12155; infer_instance
theorem remaining_12155 (t : ℕ) (hb : Budget (2520*(46189*t+12155))) : allowed_12155 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 3) (r := 12155) (A := 1062347) (B := 150722) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12155_c3 hb,
    excluded_residue (m := 23) (j := 4) (r := 12155) (A := 1062347) (B := 196911) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12155_c4 hb,
    excluded_residue (m := 23) (j := 6) (r := 12155) (A := 1062347) (B := 289289) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12155_c6 hb,
    excluded_residue (m := 23) (j := 12) (r := 12155) (A := 1062347) (B := 566423) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12155_c12 hb,
    excluded_residue (m := 23) (j := 17) (r := 12155) (A := 1062347) (B := 797368) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12155_c17 hb,
    excluded_residue (m := 23) (j := 18) (r := 12155) (A := 1062347) (B := 843557) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12155_c18 hb,
    excluded_residue (m := 529) (j := 506) (r := 12155) (A := 24433981) (B := 23383789) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s506 hb,
    excluded_residue (m := 529) (j := 208) (r := 12155) (A := 24433981) (B := 9619467) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s208 hb,
    excluded_residue (m := 529) (j := 346) (r := 12155) (A := 24433981) (B := 15993549) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s346 hb,
    excluded_residue (m := 529) (j := 48) (r := 12155) (A := 24433981) (B := 2229227) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s48 hb,
    excluded_residue (m := 529) (j := 97) (r := 12155) (A := 24433981) (B := 4492488) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s97 hb,
    excluded_residue (m := 529) (j := 497) (r := 12155) (A := 24433981) (B := 22968088) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s497 hb,
    excluded_residue (m := 529) (j := 177) (r := 12155) (A := 24433981) (B := 8187608) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s177 hb,
    excluded_residue (m := 529) (j := 137) (r := 12155) (A := 24433981) (B := 6340048) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12155_s137 hb⟩


theorem count_12155 : ((List.range 529).countP (fun t => decide (allowed_12155 t))) = 383 := by decide +kernel


def allowed_12584 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 1 ∧ t % 23 ≠ 3 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 15 ∧ t % 529 ≠ 2 ∧ t % 529 ≠ 402 ∧ t % 529 ≠ 82 ∧ t % 529 ≠ 42 ∧ t % 529 ≠ 411 ∧ t % 529 ≠ 113 ∧ t % 529 ≠ 251 ∧ t % 529 ≠ 482
instance (t : ℕ) : Decidable (allowed_12584 t) := by unfold allowed_12584; infer_instance
theorem remaining_12584 (t : ℕ) (hb : Budget (2520*(46189*t+12584))) : allowed_12584 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 12584) (A := 1062347) (B := 12584) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12584_c0 hb,
    excluded_residue (m := 23) (j := 1) (r := 12584) (A := 1062347) (B := 58773) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12584_c1 hb,
    excluded_residue (m := 23) (j := 3) (r := 12584) (A := 1062347) (B := 151151) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12584_c3 hb,
    excluded_residue (m := 23) (j := 6) (r := 12584) (A := 1062347) (B := 289718) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12584_c6 hb,
    excluded_residue (m := 23) (j := 9) (r := 12584) (A := 1062347) (B := 428285) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12584_c9 hb,
    excluded_residue (m := 23) (j := 14) (r := 12584) (A := 1062347) (B := 659230) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12584_c14 hb,
    excluded_residue (m := 23) (j := 15) (r := 12584) (A := 1062347) (B := 705419) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r12584_c15 hb,
    excluded_residue (m := 529) (j := 2) (r := 12584) (A := 24433981) (B := 104962) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s2 hb,
    excluded_residue (m := 529) (j := 402) (r := 12584) (A := 24433981) (B := 18580562) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s402 hb,
    excluded_residue (m := 529) (j := 82) (r := 12584) (A := 24433981) (B := 3800082) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s82 hb,
    excluded_residue (m := 529) (j := 42) (r := 12584) (A := 24433981) (B := 1952522) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s42 hb,
    excluded_residue (m := 529) (j := 411) (r := 12584) (A := 24433981) (B := 18996263) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s411 hb,
    excluded_residue (m := 529) (j := 113) (r := 12584) (A := 24433981) (B := 5231941) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s113 hb,
    excluded_residue (m := 529) (j := 251) (r := 12584) (A := 24433981) (B := 11606023) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s251 hb,
    excluded_residue (m := 529) (j := 482) (r := 12584) (A := 24433981) (B := 22275682) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r12584_s482 hb⟩


theorem count_12584 : ((List.range 529).countP (fun t => decide (allowed_12584 t))) = 360 := by decide +kernel


def allowed_13013 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 3 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 21 ∧ t % 529 ≠ 307 ∧ t % 529 ≠ 516 ∧ t % 529 ≠ 13 ∧ t % 529 ≠ 476 ∧ t % 529 ≠ 316 ∧ t % 529 ≠ 18 ∧ t % 529 ≠ 156 ∧ t % 529 ≠ 387 ∧ t % 529 ≠ 436
instance (t : ℕ) : Decidable (allowed_13013 t) := by unfold allowed_13013; infer_instance
theorem remaining_13013 (t : ℕ) (hb : Budget (2520*(46189*t+13013))) : allowed_13013 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 13013) (A := 1062347) (B := 13013) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13013_c0 hb,
    excluded_residue (m := 23) (j := 3) (r := 13013) (A := 1062347) (B := 151580) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13013_c3 hb,
    excluded_residue (m := 23) (j := 6) (r := 13013) (A := 1062347) (B := 290147) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13013_c6 hb,
    excluded_residue (m := 23) (j := 9) (r := 13013) (A := 1062347) (B := 428714) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13013_c9 hb,
    excluded_residue (m := 23) (j := 11) (r := 13013) (A := 1062347) (B := 521092) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13013_c11 hb,
    excluded_residue (m := 23) (j := 12) (r := 13013) (A := 1062347) (B := 567281) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13013_c12 hb,
    excluded_residue (m := 23) (j := 21) (r := 13013) (A := 1062347) (B := 982982) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13013_c21 hb,
    excluded_residue (m := 529) (j := 307) (r := 13013) (A := 24433981) (B := 14193036) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s307 hb,
    excluded_residue (m := 529) (j := 516) (r := 13013) (A := 24433981) (B := 23846537) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s516 hb,
    excluded_residue (m := 529) (j := 13) (r := 13013) (A := 24433981) (B := 613470) (k := 90) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s13 hb,
    excluded_residue (m := 529) (j := 476) (r := 13013) (A := 24433981) (B := 21998977) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s476 hb,
    excluded_residue (m := 529) (j := 316) (r := 13013) (A := 24433981) (B := 14608737) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s316 hb,
    excluded_residue (m := 529) (j := 18) (r := 13013) (A := 24433981) (B := 844415) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s18 hb,
    excluded_residue (m := 529) (j := 156) (r := 13013) (A := 24433981) (B := 7218497) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s156 hb,
    excluded_residue (m := 529) (j := 387) (r := 13013) (A := 24433981) (B := 17888156) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s387 hb,
    excluded_residue (m := 529) (j := 436) (r := 13013) (A := 24433981) (B := 20151417) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13013_s436 hb⟩


theorem count_13013 : ((List.range 529).countP (fun t => decide (allowed_13013 t))) = 359 := by decide +kernel


def allowed_13442 (t : ℕ) : Prop := t % 23 ≠ 3 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 20 ∧ t % 529 ≠ 212 ∧ t % 529 ≠ 421 ∧ t % 529 ≠ 12 ∧ t % 529 ≠ 381 ∧ t % 529 ≠ 221 ∧ t % 529 ≠ 61 ∧ t % 529 ≠ 452 ∧ t % 529 ≠ 292 ∧ t % 529 ≠ 341
instance (t : ℕ) : Decidable (allowed_13442 t) := by unfold allowed_13442; infer_instance
theorem remaining_13442 (t : ℕ) (hb : Budget (2520*(46189*t+13442))) : allowed_13442 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 3) (r := 13442) (A := 1062347) (B := 152009) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13442_c3 hb,
    excluded_residue (m := 23) (j := 6) (r := 13442) (A := 1062347) (B := 290576) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13442_c6 hb,
    excluded_residue (m := 23) (j := 8) (r := 13442) (A := 1062347) (B := 382954) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13442_c8 hb,
    excluded_residue (m := 23) (j := 9) (r := 13442) (A := 1062347) (B := 429143) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13442_c9 hb,
    excluded_residue (m := 23) (j := 18) (r := 13442) (A := 1062347) (B := 844844) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13442_c18 hb,
    excluded_residue (m := 23) (j := 20) (r := 13442) (A := 1062347) (B := 937222) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r13442_c20 hb,
    excluded_residue (m := 529) (j := 212) (r := 13442) (A := 24433981) (B := 9805510) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s212 hb,
    excluded_residue (m := 529) (j := 421) (r := 13442) (A := 24433981) (B := 19459011) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s421 hb,
    excluded_residue (m := 529) (j := 12) (r := 13442) (A := 24433981) (B := 567710) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s12 hb,
    excluded_residue (m := 529) (j := 381) (r := 13442) (A := 24433981) (B := 17611451) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s381 hb,
    excluded_residue (m := 529) (j := 221) (r := 13442) (A := 24433981) (B := 10221211) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s221 hb,
    excluded_residue (m := 529) (j := 61) (r := 13442) (A := 24433981) (B := 2830971) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s61 hb,
    excluded_residue (m := 529) (j := 452) (r := 13442) (A := 24433981) (B := 20890870) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s452 hb,
    excluded_residue (m := 529) (j := 292) (r := 13442) (A := 24433981) (B := 13500630) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s292 hb,
    excluded_residue (m := 529) (j := 341) (r := 13442) (A := 24433981) (B := 15763891) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r13442_s341 hb⟩


theorem count_13442 : ((List.range 529).countP (fun t => decide (allowed_13442 t))) = 382 := by decide +kernel


def allowed_16302 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 21 ∧ t % 529 ≠ 284 ∧ t % 529 ≠ 493 ∧ t % 529 ≠ 84 ∧ t % 529 ≠ 453 ∧ t % 529 ≠ 293 ∧ t % 529 ≠ 133 ∧ t % 529 ≠ 524 ∧ t % 529 ≠ 364 ∧ t % 529 ≠ 413
instance (t : ℕ) : Decidable (allowed_16302 t) := by unfold allowed_16302; infer_instance
theorem remaining_16302 (t : ℕ) (hb : Budget (2520*(46189*t+16302))) : allowed_16302 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 16302) (A := 1062347) (B := 16302) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r16302_c0 hb,
    excluded_residue (m := 23) (j := 5) (r := 16302) (A := 1062347) (B := 247247) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r16302_c5 hb,
    excluded_residue (m := 23) (j := 6) (r := 16302) (A := 1062347) (B := 293436) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r16302_c6 hb,
    excluded_residue (m := 23) (j := 11) (r := 16302) (A := 1062347) (B := 524381) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r16302_c11 hb,
    excluded_residue (m := 23) (j := 12) (r := 16302) (A := 1062347) (B := 570570) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r16302_c12 hb,
    excluded_residue (m := 23) (j := 21) (r := 16302) (A := 1062347) (B := 986271) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r16302_c21 hb,
    excluded_residue (m := 529) (j := 284) (r := 16302) (A := 24433981) (B := 13133978) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s284 hb,
    excluded_residue (m := 529) (j := 493) (r := 16302) (A := 24433981) (B := 22787479) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s493 hb,
    excluded_residue (m := 529) (j := 84) (r := 16302) (A := 24433981) (B := 3896178) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s84 hb,
    excluded_residue (m := 529) (j := 453) (r := 16302) (A := 24433981) (B := 20939919) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s453 hb,
    excluded_residue (m := 529) (j := 293) (r := 16302) (A := 24433981) (B := 13549679) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s293 hb,
    excluded_residue (m := 529) (j := 133) (r := 16302) (A := 24433981) (B := 6159439) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s133 hb,
    excluded_residue (m := 529) (j := 524) (r := 16302) (A := 24433981) (B := 24219338) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s524 hb,
    excluded_residue (m := 529) (j := 364) (r := 16302) (A := 24433981) (B := 16829098) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s364 hb,
    excluded_residue (m := 529) (j := 413) (r := 16302) (A := 24433981) (B := 19092359) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r16302_s413 hb⟩


theorem count_16302 : ((List.range 529).countP (fun t => decide (allowed_16302 t))) = 382 := by decide +kernel


def allowed_17017 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 1 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 7 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 18 ∧ t % 529 ≠ 302 ∧ t % 529 ≠ 511 ∧ t % 529 ≠ 471 ∧ t % 529 ≠ 311 ∧ t % 529 ≠ 13 ∧ t % 529 ≠ 151 ∧ t % 529 ≠ 382 ∧ t % 529 ≠ 431 ∧ t % 529 ≠ 22
instance (t : ℕ) : Decidable (allowed_17017 t) := by unfold allowed_17017; infer_instance
theorem remaining_17017 (t : ℕ) (hb : Budget (2520*(46189*t+17017))) : allowed_17017 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 17017) (A := 1062347) (B := 17017) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17017_c0 hb,
    excluded_residue (m := 23) (j := 1) (r := 17017) (A := 1062347) (B := 63206) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17017_c1 hb,
    excluded_residue (m := 23) (j := 6) (r := 17017) (A := 1062347) (B := 294151) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17017_c6 hb,
    excluded_residue (m := 23) (j := 7) (r := 17017) (A := 1062347) (B := 340340) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17017_c7 hb,
    excluded_residue (m := 23) (j := 16) (r := 17017) (A := 1062347) (B := 756041) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17017_c16 hb,
    excluded_residue (m := 23) (j := 18) (r := 17017) (A := 1062347) (B := 848419) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17017_c18 hb,
    excluded_residue (m := 529) (j := 302) (r := 17017) (A := 24433981) (B := 13966095) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s302 hb,
    excluded_residue (m := 529) (j := 511) (r := 17017) (A := 24433981) (B := 23619596) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s511 hb,
    excluded_residue (m := 529) (j := 471) (r := 17017) (A := 24433981) (B := 21772036) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s471 hb,
    excluded_residue (m := 529) (j := 311) (r := 17017) (A := 24433981) (B := 14381796) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s311 hb,
    excluded_residue (m := 529) (j := 13) (r := 17017) (A := 24433981) (B := 617474) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s13 hb,
    excluded_residue (m := 529) (j := 151) (r := 17017) (A := 24433981) (B := 6991556) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s151 hb,
    excluded_residue (m := 529) (j := 382) (r := 17017) (A := 24433981) (B := 17661215) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s382 hb,
    excluded_residue (m := 529) (j := 431) (r := 17017) (A := 24433981) (B := 19924476) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s431 hb,
    excluded_residue (m := 529) (j := 22) (r := 17017) (A := 24433981) (B := 1033175) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17017_s22 hb⟩


theorem count_17017 : ((List.range 529).countP (fun t => decide (allowed_17017 t))) = 382 := by decide +kernel


def allowed_17160 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 17 ∧ t % 529 ≠ 116 ∧ t % 529 ≠ 94 ∧ t % 529 ≠ 303 ∧ t % 529 ≠ 263 ∧ t % 529 ≠ 334 ∧ t % 529 ≠ 472 ∧ t % 529 ≠ 174 ∧ t % 529 ≠ 223 ∧ t % 529 ≠ 343
instance (t : ℕ) : Decidable (allowed_17160 t) := by unfold allowed_17160; infer_instance
theorem remaining_17160 (t : ℕ) (hb : Budget (2520*(46189*t+17160))) : allowed_17160 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 17160) (A := 1062347) (B := 17160) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17160_c0 hb,
    excluded_residue (m := 23) (j := 5) (r := 17160) (A := 1062347) (B := 248105) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17160_c5 hb,
    excluded_residue (m := 23) (j := 6) (r := 17160) (A := 1062347) (B := 294294) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17160_c6 hb,
    excluded_residue (m := 23) (j := 9) (r := 17160) (A := 1062347) (B := 432861) (k := 36) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17160_c9 hb,
    excluded_residue (m := 23) (j := 11) (r := 17160) (A := 1062347) (B := 525239) (k := 28) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17160_c11 hb,
    excluded_residue (m := 23) (j := 15) (r := 17160) (A := 1062347) (B := 709995) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17160_c15 hb,
    excluded_residue (m := 23) (j := 17) (r := 17160) (A := 1062347) (B := 802373) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r17160_c17 hb,
    excluded_residue (m := 529) (j := 116) (r := 17160) (A := 24433981) (B := 5375084) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s116 hb,
    excluded_residue (m := 529) (j := 94) (r := 17160) (A := 24433981) (B := 4358926) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s94 hb,
    excluded_residue (m := 529) (j := 303) (r := 17160) (A := 24433981) (B := 14012427) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s303 hb,
    excluded_residue (m := 529) (j := 263) (r := 17160) (A := 24433981) (B := 12164867) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s263 hb,
    excluded_residue (m := 529) (j := 334) (r := 17160) (A := 24433981) (B := 15444286) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s334 hb,
    excluded_residue (m := 529) (j := 472) (r := 17160) (A := 24433981) (B := 21818368) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s472 hb,
    excluded_residue (m := 529) (j := 174) (r := 17160) (A := 24433981) (B := 8054046) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s174 hb,
    excluded_residue (m := 529) (j := 223) (r := 17160) (A := 24433981) (B := 10317307) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s223 hb,
    excluded_residue (m := 529) (j := 343) (r := 17160) (A := 24433981) (B := 15859987) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r17160_s343 hb⟩


theorem count_17160 : ((List.range 529).countP (fun t => decide (allowed_17160 t))) = 359 := by decide +kernel


def allowed_18733 (t : ℕ) : Prop := t % 23 ≠ 4 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 18 ∧ t % 529 ≠ 460 ∧ t % 529 ≠ 162 ∧ t % 529 ≠ 300 ∧ t % 529 ≠ 2 ∧ t % 529 ≠ 51 ∧ t % 529 ≠ 473 ∧ t % 529 ≠ 451 ∧ t % 529 ≠ 131 ∧ t % 529 ≠ 251 ∧ t % 529 ≠ 91
instance (t : ℕ) : Decidable (allowed_18733 t) := by unfold allowed_18733; infer_instance
theorem remaining_18733 (t : ℕ) (hb : Budget (2520*(46189*t+18733))) : allowed_18733 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 4) (r := 18733) (A := 1062347) (B := 203489) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r18733_c4 hb,
    excluded_residue (m := 23) (j := 6) (r := 18733) (A := 1062347) (B := 295867) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r18733_c6 hb,
    excluded_residue (m := 23) (j := 11) (r := 18733) (A := 1062347) (B := 526812) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r18733_c11 hb,
    excluded_residue (m := 23) (j := 12) (r := 18733) (A := 1062347) (B := 573001) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r18733_c12 hb,
    excluded_residue (m := 23) (j := 17) (r := 18733) (A := 1062347) (B := 803946) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r18733_c17 hb,
    excluded_residue (m := 23) (j := 18) (r := 18733) (A := 1062347) (B := 850135) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r18733_c18 hb,
    excluded_residue (m := 529) (j := 460) (r := 18733) (A := 24433981) (B := 21265673) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s460 hb,
    excluded_residue (m := 529) (j := 162) (r := 18733) (A := 24433981) (B := 7501351) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s162 hb,
    excluded_residue (m := 529) (j := 300) (r := 18733) (A := 24433981) (B := 13875433) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s300 hb,
    excluded_residue (m := 529) (j := 2) (r := 18733) (A := 24433981) (B := 111111) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s2 hb,
    excluded_residue (m := 529) (j := 51) (r := 18733) (A := 24433981) (B := 2374372) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s51 hb,
    excluded_residue (m := 529) (j := 473) (r := 18733) (A := 24433981) (B := 21866130) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s473 hb,
    excluded_residue (m := 529) (j := 451) (r := 18733) (A := 24433981) (B := 20849972) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s451 hb,
    excluded_residue (m := 529) (j := 131) (r := 18733) (A := 24433981) (B := 6069492) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s131 hb,
    excluded_residue (m := 529) (j := 251) (r := 18733) (A := 24433981) (B := 11612172) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s251 hb,
    excluded_residue (m := 529) (j := 91) (r := 18733) (A := 24433981) (B := 4221932) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r18733_s91 hb⟩


theorem count_18733 : ((List.range 529).countP (fun t => decide (allowed_18733 t))) = 381 := by decide +kernel


def allowed_19877 (t : ℕ) : Prop := t % 23 ≠ 4 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 19 ∧ t % 23 ≠ 21 ∧ t % 529 ≠ 369 ∧ t % 529 ≠ 374 ∧ t % 529 ≠ 54 ∧ t % 529 ≠ 14 ∧ t % 529 ≠ 383 ∧ t % 529 ≠ 85 ∧ t % 529 ≠ 223 ∧ t % 529 ≠ 454 ∧ t % 529 ≠ 503
instance (t : ℕ) : Decidable (allowed_19877 t) := by unfold allowed_19877; infer_instance
theorem remaining_19877 (t : ℕ) (hb : Budget (2520*(46189*t+19877))) : allowed_19877 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 4) (r := 19877) (A := 1062347) (B := 204633) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r19877_c4 hb,
    excluded_residue (m := 23) (j := 9) (r := 19877) (A := 1062347) (B := 435578) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r19877_c9 hb,
    excluded_residue (m := 23) (j := 10) (r := 19877) (A := 1062347) (B := 481767) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r19877_c10 hb,
    excluded_residue (m := 23) (j := 13) (r := 19877) (A := 1062347) (B := 620334) (k := 36) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r19877_c13 hb,
    excluded_residue (m := 23) (j := 18) (r := 19877) (A := 1062347) (B := 851279) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r19877_c18 hb,
    excluded_residue (m := 23) (j := 19) (r := 19877) (A := 1062347) (B := 897468) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r19877_c19 hb,
    excluded_residue (m := 23) (j := 21) (r := 19877) (A := 1062347) (B := 989846) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r19877_c21 hb,
    excluded_residue (m := 529) (j := 369) (r := 19877) (A := 24433981) (B := 17063618) (k := 84) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s369 hb,
    excluded_residue (m := 529) (j := 374) (r := 19877) (A := 24433981) (B := 17294563) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s374 hb,
    excluded_residue (m := 529) (j := 54) (r := 19877) (A := 24433981) (B := 2514083) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s54 hb,
    excluded_residue (m := 529) (j := 14) (r := 19877) (A := 24433981) (B := 666523) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s14 hb,
    excluded_residue (m := 529) (j := 383) (r := 19877) (A := 24433981) (B := 17710264) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s383 hb,
    excluded_residue (m := 529) (j := 85) (r := 19877) (A := 24433981) (B := 3945942) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s85 hb,
    excluded_residue (m := 529) (j := 223) (r := 19877) (A := 24433981) (B := 10320024) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s223 hb,
    excluded_residue (m := 529) (j := 454) (r := 19877) (A := 24433981) (B := 20989683) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s454 hb,
    excluded_residue (m := 529) (j := 503) (r := 19877) (A := 24433981) (B := 23252944) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r19877_s503 hb⟩


theorem count_19877 : ((List.range 529).countP (fun t => decide (allowed_19877 t))) = 359 := by decide +kernel


def allowed_20306 (t : ℕ) : Prop := t % 23 ≠ 1 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 7 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 21 ∧ t % 529 ≠ 279 ∧ t % 529 ≠ 488 ∧ t % 529 ≠ 448 ∧ t % 529 ≠ 288 ∧ t % 529 ≠ 128 ∧ t % 529 ≠ 519 ∧ t % 529 ≠ 359 ∧ t % 529 ≠ 408
instance (t : ℕ) : Decidable (allowed_20306 t) := by unfold allowed_20306; infer_instance
theorem remaining_20306 (t : ℕ) (hb : Budget (2520*(46189*t+20306))) : allowed_20306 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 1) (r := 20306) (A := 1062347) (B := 66495) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20306_c1 hb,
    excluded_residue (m := 23) (j := 6) (r := 20306) (A := 1062347) (B := 297440) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20306_c6 hb,
    excluded_residue (m := 23) (j := 7) (r := 20306) (A := 1062347) (B := 343629) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20306_c7 hb,
    excluded_residue (m := 23) (j := 15) (r := 20306) (A := 1062347) (B := 713141) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20306_c15 hb,
    excluded_residue (m := 23) (j := 16) (r := 20306) (A := 1062347) (B := 759330) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20306_c16 hb,
    excluded_residue (m := 23) (j := 18) (r := 20306) (A := 1062347) (B := 851708) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20306_c18 hb,
    excluded_residue (m := 23) (j := 21) (r := 20306) (A := 1062347) (B := 990275) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20306_c21 hb,
    excluded_residue (m := 529) (j := 279) (r := 20306) (A := 24433981) (B := 12907037) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s279 hb,
    excluded_residue (m := 529) (j := 488) (r := 20306) (A := 24433981) (B := 22560538) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s488 hb,
    excluded_residue (m := 529) (j := 448) (r := 20306) (A := 24433981) (B := 20712978) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s448 hb,
    excluded_residue (m := 529) (j := 288) (r := 20306) (A := 24433981) (B := 13322738) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s288 hb,
    excluded_residue (m := 529) (j := 128) (r := 20306) (A := 24433981) (B := 5932498) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s128 hb,
    excluded_residue (m := 529) (j := 519) (r := 20306) (A := 24433981) (B := 23992397) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s519 hb,
    excluded_residue (m := 529) (j := 359) (r := 20306) (A := 24433981) (B := 16602157) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s359 hb,
    excluded_residue (m := 529) (j := 408) (r := 20306) (A := 24433981) (B := 18865418) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20306_s408 hb⟩


theorem count_20306 : ((List.range 529).countP (fun t => decide (allowed_20306 t))) = 360 := by decide +kernel


def allowed_20735 (t : ℕ) : Prop := t % 23 ≠ 1 ∧ t % 23 ≠ 3 ∧ t % 23 ≠ 4 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 21 ∧ t % 529 ≠ 184 ∧ t % 529 ≠ 393 ∧ t % 529 ≠ 353 ∧ t % 529 ≠ 193 ∧ t % 529 ≠ 33 ∧ t % 529 ≠ 424 ∧ t % 529 ≠ 264 ∧ t % 529 ≠ 313
instance (t : ℕ) : Decidable (allowed_20735 t) := by unfold allowed_20735; infer_instance
theorem remaining_20735 (t : ℕ) (hb : Budget (2520*(46189*t+20735))) : allowed_20735 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 1) (r := 20735) (A := 1062347) (B := 66924) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20735_c1 hb,
    excluded_residue (m := 23) (j := 3) (r := 20735) (A := 1062347) (B := 159302) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20735_c3 hb,
    excluded_residue (m := 23) (j := 4) (r := 20735) (A := 1062347) (B := 205491) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20735_c4 hb,
    excluded_residue (m := 23) (j := 13) (r := 20735) (A := 1062347) (B := 621192) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20735_c13 hb,
    excluded_residue (m := 23) (j := 15) (r := 20735) (A := 1062347) (B := 713570) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20735_c15 hb,
    excluded_residue (m := 23) (j := 18) (r := 20735) (A := 1062347) (B := 852137) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20735_c18 hb,
    excluded_residue (m := 23) (j := 21) (r := 20735) (A := 1062347) (B := 990704) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r20735_c21 hb,
    excluded_residue (m := 529) (j := 184) (r := 20735) (A := 24433981) (B := 8519511) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s184 hb,
    excluded_residue (m := 529) (j := 393) (r := 20735) (A := 24433981) (B := 18173012) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s393 hb,
    excluded_residue (m := 529) (j := 353) (r := 20735) (A := 24433981) (B := 16325452) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s353 hb,
    excluded_residue (m := 529) (j := 193) (r := 20735) (A := 24433981) (B := 8935212) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s193 hb,
    excluded_residue (m := 529) (j := 33) (r := 20735) (A := 24433981) (B := 1544972) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s33 hb,
    excluded_residue (m := 529) (j := 424) (r := 20735) (A := 24433981) (B := 19604871) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s424 hb,
    excluded_residue (m := 529) (j := 264) (r := 20735) (A := 24433981) (B := 12214631) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s264 hb,
    excluded_residue (m := 529) (j := 313) (r := 20735) (A := 24433981) (B := 14477892) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r20735_s313 hb⟩


theorem count_20735 : ((List.range 529).countP (fun t => decide (allowed_20735 t))) = 360 := by decide +kernel


def allowed_21164 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 1 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 21 ∧ t % 529 ≠ 324 ∧ t % 529 ≠ 418 ∧ t % 529 ≠ 258 ∧ t % 529 ≠ 98 ∧ t % 529 ≠ 329 ∧ t % 529 ≠ 467 ∧ t % 529 ≠ 169 ∧ t % 529 ≠ 218 ∧ t % 529 ≠ 89 ∧ t % 529 ≠ 298
instance (t : ℕ) : Decidable (allowed_21164 t) := by unfold allowed_21164; infer_instance
theorem remaining_21164 (t : ℕ) (hb : Budget (2520*(46189*t+21164))) : allowed_21164 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 21164) (A := 1062347) (B := 21164) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r21164_c0 hb,
    excluded_residue (m := 23) (j := 1) (r := 21164) (A := 1062347) (B := 67353) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r21164_c1 hb,
    excluded_residue (m := 23) (j := 10) (r := 21164) (A := 1062347) (B := 483054) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r21164_c10 hb,
    excluded_residue (m := 23) (j := 12) (r := 21164) (A := 1062347) (B := 575432) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r21164_c12 hb,
    excluded_residue (m := 23) (j := 17) (r := 21164) (A := 1062347) (B := 806377) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r21164_c17 hb,
    excluded_residue (m := 23) (j := 18) (r := 21164) (A := 1062347) (B := 852566) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r21164_c18 hb,
    excluded_residue (m := 23) (j := 21) (r := 21164) (A := 1062347) (B := 991133) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r21164_c21 hb,
    excluded_residue (m := 529) (j := 324) (r := 21164) (A := 24433981) (B := 14986400) (k := 90) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s324 hb,
    excluded_residue (m := 529) (j := 418) (r := 21164) (A := 24433981) (B := 19328166) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s418 hb,
    excluded_residue (m := 529) (j := 258) (r := 21164) (A := 24433981) (B := 11937926) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s258 hb,
    excluded_residue (m := 529) (j := 98) (r := 21164) (A := 24433981) (B := 4547686) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s98 hb,
    excluded_residue (m := 529) (j := 329) (r := 21164) (A := 24433981) (B := 15217345) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s329 hb,
    excluded_residue (m := 529) (j := 467) (r := 21164) (A := 24433981) (B := 21591427) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s467 hb,
    excluded_residue (m := 529) (j := 169) (r := 21164) (A := 24433981) (B := 7827105) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s169 hb,
    excluded_residue (m := 529) (j := 218) (r := 21164) (A := 24433981) (B := 10090366) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s218 hb,
    excluded_residue (m := 529) (j := 89) (r := 21164) (A := 24433981) (B := 4131985) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s89 hb,
    excluded_residue (m := 529) (j := 298) (r := 21164) (A := 24433981) (B := 13785486) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r21164_s298 hb⟩


theorem count_21164 : ((List.range 529).countP (fun t => decide (allowed_21164 t))) = 358 := by decide +kernel


def allowed_24310 (t : ℕ) : Prop := t % 23 ≠ 1 ∧ t % 23 ≠ 2 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 19 ∧ t % 529 ≠ 483 ∧ t % 529 ≠ 74 ∧ t % 529 ≠ 443 ∧ t % 529 ≠ 283 ∧ t % 529 ≠ 123 ∧ t % 529 ≠ 514 ∧ t % 529 ≠ 354 ∧ t % 529 ≠ 403 ∧ t % 529 ≠ 274
instance (t : ℕ) : Decidable (allowed_24310 t) := by unfold allowed_24310; infer_instance
theorem remaining_24310 (t : ℕ) (hb : Budget (2520*(46189*t+24310))) : allowed_24310 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 1) (r := 24310) (A := 1062347) (B := 70499) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24310_c1 hb,
    excluded_residue (m := 23) (j := 2) (r := 24310) (A := 1062347) (B := 116688) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24310_c2 hb,
    excluded_residue (m := 23) (j := 11) (r := 24310) (A := 1062347) (B := 532389) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24310_c11 hb,
    excluded_residue (m := 23) (j := 13) (r := 24310) (A := 1062347) (B := 624767) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24310_c13 hb,
    excluded_residue (m := 23) (j := 19) (r := 24310) (A := 1062347) (B := 901901) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24310_c19 hb,
    excluded_residue (m := 529) (j := 483) (r := 24310) (A := 24433981) (B := 22333597) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s483 hb,
    excluded_residue (m := 529) (j := 74) (r := 24310) (A := 24433981) (B := 3442296) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s74 hb,
    excluded_residue (m := 529) (j := 443) (r := 24310) (A := 24433981) (B := 20486037) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s443 hb,
    excluded_residue (m := 529) (j := 283) (r := 24310) (A := 24433981) (B := 13095797) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s283 hb,
    excluded_residue (m := 529) (j := 123) (r := 24310) (A := 24433981) (B := 5705557) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s123 hb,
    excluded_residue (m := 529) (j := 514) (r := 24310) (A := 24433981) (B := 23765456) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s514 hb,
    excluded_residue (m := 529) (j := 354) (r := 24310) (A := 24433981) (B := 16375216) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s354 hb,
    excluded_residue (m := 529) (j := 403) (r := 24310) (A := 24433981) (B := 18638477) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s403 hb,
    excluded_residue (m := 529) (j := 274) (r := 24310) (A := 24433981) (B := 12680096) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24310_s274 hb⟩


theorem count_24310 : ((List.range 529).countP (fun t => decide (allowed_24310 t))) = 405 := by decide +kernel


def allowed_24453 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 1 ∧ t % 23 ≠ 6 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 18 ∧ t % 529 ≠ 235 ∧ t % 529 ≠ 306 ∧ t % 529 ≠ 444 ∧ t % 529 ≠ 146 ∧ t % 529 ≠ 195 ∧ t % 529 ≠ 315 ∧ t % 529 ≠ 88 ∧ t % 529 ≠ 66 ∧ t % 529 ≠ 275
instance (t : ℕ) : Decidable (allowed_24453 t) := by unfold allowed_24453; infer_instance
theorem remaining_24453 (t : ℕ) (hb : Budget (2520*(46189*t+24453))) : allowed_24453 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 24453) (A := 1062347) (B := 24453) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24453_c0 hb,
    excluded_residue (m := 23) (j := 1) (r := 24453) (A := 1062347) (B := 70642) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24453_c1 hb,
    excluded_residue (m := 23) (j := 6) (r := 24453) (A := 1062347) (B := 301587) (k := 28) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24453_c6 hb,
    excluded_residue (m := 23) (j := 10) (r := 24453) (A := 1062347) (B := 486343) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24453_c10 hb,
    excluded_residue (m := 23) (j := 12) (r := 24453) (A := 1062347) (B := 578721) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24453_c12 hb,
    excluded_residue (m := 23) (j := 18) (r := 24453) (A := 1062347) (B := 855855) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r24453_c18 hb,
    excluded_residue (m := 529) (j := 235) (r := 24453) (A := 24433981) (B := 10878868) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s235 hb,
    excluded_residue (m := 529) (j := 306) (r := 24453) (A := 24433981) (B := 14158287) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s306 hb,
    excluded_residue (m := 529) (j := 444) (r := 24453) (A := 24433981) (B := 20532369) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s444 hb,
    excluded_residue (m := 529) (j := 146) (r := 24453) (A := 24433981) (B := 6768047) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s146 hb,
    excluded_residue (m := 529) (j := 195) (r := 24453) (A := 24433981) (B := 9031308) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s195 hb,
    excluded_residue (m := 529) (j := 315) (r := 24453) (A := 24433981) (B := 14573988) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s315 hb,
    excluded_residue (m := 529) (j := 88) (r := 24453) (A := 24433981) (B := 4089085) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s88 hb,
    excluded_residue (m := 529) (j := 66) (r := 24453) (A := 24433981) (B := 3072927) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s66 hb,
    excluded_residue (m := 529) (j := 275) (r := 24453) (A := 24433981) (B := 12726428) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r24453_s275 hb⟩


theorem count_24453 : ((List.range 529).countP (fun t => decide (allowed_24453 t))) = 382 := by decide +kernel


def allowed_25168 (t : ℕ) : Prop := t % 23 ≠ 5 ∧ t % 23 ≠ 7 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 19 ∧ t % 529 ≠ 253 ∧ t % 529 ≠ 93 ∧ t % 529 ≠ 324 ∧ t % 529 ≠ 462 ∧ t % 529 ≠ 164 ∧ t % 529 ≠ 213 ∧ t % 529 ≠ 333 ∧ t % 529 ≠ 84 ∧ t % 529 ≠ 293
instance (t : ℕ) : Decidable (allowed_25168 t) := by unfold allowed_25168; infer_instance
theorem remaining_25168 (t : ℕ) (hb : Budget (2520*(46189*t+25168))) : allowed_25168 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 5) (r := 25168) (A := 1062347) (B := 256113) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r25168_c5 hb,
    excluded_residue (m := 23) (j := 7) (r := 25168) (A := 1062347) (B := 348491) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r25168_c7 hb,
    excluded_residue (m := 23) (j := 10) (r := 25168) (A := 1062347) (B := 487058) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r25168_c10 hb,
    excluded_residue (m := 23) (j := 12) (r := 25168) (A := 1062347) (B := 579436) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r25168_c12 hb,
    excluded_residue (m := 23) (j := 13) (r := 25168) (A := 1062347) (B := 625625) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r25168_c13 hb,
    excluded_residue (m := 23) (j := 18) (r := 25168) (A := 1062347) (B := 856570) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r25168_c18 hb,
    excluded_residue (m := 23) (j := 19) (r := 25168) (A := 1062347) (B := 902759) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r25168_c19 hb,
    excluded_residue (m := 529) (j := 253) (r := 25168) (A := 24433981) (B := 11710985) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s253 hb,
    excluded_residue (m := 529) (j := 93) (r := 25168) (A := 24433981) (B := 4320745) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s93 hb,
    excluded_residue (m := 529) (j := 324) (r := 25168) (A := 24433981) (B := 14990404) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s324 hb,
    excluded_residue (m := 529) (j := 462) (r := 25168) (A := 24433981) (B := 21364486) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s462 hb,
    excluded_residue (m := 529) (j := 164) (r := 25168) (A := 24433981) (B := 7600164) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s164 hb,
    excluded_residue (m := 529) (j := 213) (r := 25168) (A := 24433981) (B := 9863425) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s213 hb,
    excluded_residue (m := 529) (j := 333) (r := 25168) (A := 24433981) (B := 15406105) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s333 hb,
    excluded_residue (m := 529) (j := 84) (r := 25168) (A := 24433981) (B := 3905044) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s84 hb,
    excluded_residue (m := 529) (j := 293) (r := 25168) (A := 24433981) (B := 13558545) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r25168_s293 hb⟩


theorem count_25168 : ((List.range 529).countP (fun t => decide (allowed_25168 t))) = 359 := by decide +kernel


def allowed_27170 (t : ℕ) : Prop := t % 23 ≠ 4 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 346 ∧ t % 529 ≠ 26 ∧ t % 529 ≠ 515 ∧ t % 529 ≠ 355 ∧ t % 529 ≠ 57 ∧ t % 529 ≠ 195 ∧ t % 529 ≠ 426 ∧ t % 529 ≠ 475 ∧ t % 529 ≠ 341
instance (t : ℕ) : Decidable (allowed_27170 t) := by unfold allowed_27170; infer_instance
theorem remaining_27170 (t : ℕ) (hb : Budget (2520*(46189*t+27170))) : allowed_27170 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 4) (r := 27170) (A := 1062347) (B := 211926) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r27170_c4 hb,
    excluded_residue (m := 23) (j := 5) (r := 27170) (A := 1062347) (B := 258115) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r27170_c5 hb,
    excluded_residue (m := 23) (j := 13) (r := 27170) (A := 1062347) (B := 627627) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r27170_c13 hb,
    excluded_residue (m := 23) (j := 14) (r := 27170) (A := 1062347) (B := 673816) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r27170_c14 hb,
    excluded_residue (m := 23) (j := 16) (r := 27170) (A := 1062347) (B := 766194) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r27170_c16 hb,
    excluded_residue (m := 23) (j := 22) (r := 27170) (A := 1062347) (B := 1043328) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r27170_c22 hb,
    excluded_residue (m := 529) (j := 346) (r := 27170) (A := 24433981) (B := 16008564) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s346 hb,
    excluded_residue (m := 529) (j := 26) (r := 27170) (A := 24433981) (B := 1228084) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s26 hb,
    excluded_residue (m := 529) (j := 515) (r := 27170) (A := 24433981) (B := 23814505) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s515 hb,
    excluded_residue (m := 529) (j := 355) (r := 27170) (A := 24433981) (B := 16424265) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s355 hb,
    excluded_residue (m := 529) (j := 57) (r := 27170) (A := 24433981) (B := 2659943) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s57 hb,
    excluded_residue (m := 529) (j := 195) (r := 27170) (A := 24433981) (B := 9034025) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s195 hb,
    excluded_residue (m := 529) (j := 426) (r := 27170) (A := 24433981) (B := 19703684) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s426 hb,
    excluded_residue (m := 529) (j := 475) (r := 27170) (A := 24433981) (B := 21966945) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s475 hb,
    excluded_residue (m := 529) (j := 341) (r := 27170) (A := 24433981) (B := 15777619) (k := 84) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r27170_s341 hb⟩


theorem count_27170 : ((List.range 529).countP (fun t => decide (allowed_27170 t))) = 382 := by decide +kernel


def allowed_28028 (t : ℕ) : Prop := t % 23 ≠ 2 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 19 ∧ t % 23 ≠ 21 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 325 ∧ t % 529 ≠ 165 ∧ t % 529 ≠ 5 ∧ t % 529 ≠ 396 ∧ t % 529 ≠ 236 ∧ t % 529 ≠ 285 ∧ t % 529 ≠ 156 ∧ t % 529 ≠ 365
instance (t : ℕ) : Decidable (allowed_28028 t) := by unfold allowed_28028; infer_instance
theorem remaining_28028 (t : ℕ) (hb : Budget (2520*(46189*t+28028))) : allowed_28028 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 2) (r := 28028) (A := 1062347) (B := 120406) (k := 36) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28028_c2 hb,
    excluded_residue (m := 23) (j := 8) (r := 28028) (A := 1062347) (B := 397540) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28028_c8 hb,
    excluded_residue (m := 23) (j := 10) (r := 28028) (A := 1062347) (B := 489918) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28028_c10 hb,
    excluded_residue (m := 23) (j := 16) (r := 28028) (A := 1062347) (B := 767052) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28028_c16 hb,
    excluded_residue (m := 23) (j := 19) (r := 28028) (A := 1062347) (B := 905619) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28028_c19 hb,
    excluded_residue (m := 23) (j := 21) (r := 28028) (A := 1062347) (B := 997997) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28028_c21 hb,
    excluded_residue (m := 23) (j := 22) (r := 28028) (A := 1062347) (B := 1044186) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28028_c22 hb,
    excluded_residue (m := 529) (j := 325) (r := 28028) (A := 24433981) (B := 15039453) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s325 hb,
    excluded_residue (m := 529) (j := 165) (r := 28028) (A := 24433981) (B := 7649213) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s165 hb,
    excluded_residue (m := 529) (j := 5) (r := 28028) (A := 24433981) (B := 258973) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s5 hb,
    excluded_residue (m := 529) (j := 396) (r := 28028) (A := 24433981) (B := 18318872) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s396 hb,
    excluded_residue (m := 529) (j := 236) (r := 28028) (A := 24433981) (B := 10928632) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s236 hb,
    excluded_residue (m := 529) (j := 285) (r := 28028) (A := 24433981) (B := 13191893) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s285 hb,
    excluded_residue (m := 529) (j := 156) (r := 28028) (A := 24433981) (B := 7233512) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s156 hb,
    excluded_residue (m := 529) (j := 365) (r := 28028) (A := 24433981) (B := 16887013) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28028_s365 hb⟩


theorem count_28028 : ((List.range 529).countP (fun t => decide (allowed_28028 t))) = 360 := by decide +kernel


def allowed_28457 (t : ℕ) : Prop := t % 23 ≠ 4 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 7 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 19 ∧ t % 529 ≠ 230 ∧ t % 529 ≠ 70 ∧ t % 529 ≠ 301 ∧ t % 529 ≠ 439 ∧ t % 529 ≠ 141 ∧ t % 529 ≠ 190 ∧ t % 529 ≠ 61 ∧ t % 529 ≠ 270 ∧ t % 529 ≠ 390
instance (t : ℕ) : Decidable (allowed_28457 t) := by unfold allowed_28457; infer_instance
theorem remaining_28457 (t : ℕ) (hb : Budget (2520*(46189*t+28457))) : allowed_28457 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 4) (r := 28457) (A := 1062347) (B := 213213) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28457_c4 hb,
    excluded_residue (m := 23) (j := 5) (r := 28457) (A := 1062347) (B := 259402) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28457_c5 hb,
    excluded_residue (m := 23) (j := 7) (r := 28457) (A := 1062347) (B := 351780) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28457_c7 hb,
    excluded_residue (m := 23) (j := 12) (r := 28457) (A := 1062347) (B := 582725) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28457_c12 hb,
    excluded_residue (m := 23) (j := 13) (r := 28457) (A := 1062347) (B := 628914) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28457_c13 hb,
    excluded_residue (m := 23) (j := 18) (r := 28457) (A := 1062347) (B := 859859) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28457_c18 hb,
    excluded_residue (m := 23) (j := 19) (r := 28457) (A := 1062347) (B := 906048) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r28457_c19 hb,
    excluded_residue (m := 529) (j := 230) (r := 28457) (A := 24433981) (B := 10651927) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s230 hb,
    excluded_residue (m := 529) (j := 70) (r := 28457) (A := 24433981) (B := 3261687) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s70 hb,
    excluded_residue (m := 529) (j := 301) (r := 28457) (A := 24433981) (B := 13931346) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s301 hb,
    excluded_residue (m := 529) (j := 439) (r := 28457) (A := 24433981) (B := 20305428) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s439 hb,
    excluded_residue (m := 529) (j := 141) (r := 28457) (A := 24433981) (B := 6541106) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s141 hb,
    excluded_residue (m := 529) (j := 190) (r := 28457) (A := 24433981) (B := 8804367) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s190 hb,
    excluded_residue (m := 529) (j := 61) (r := 28457) (A := 24433981) (B := 2845986) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s61 hb,
    excluded_residue (m := 529) (j := 270) (r := 28457) (A := 24433981) (B := 12499487) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s270 hb,
    excluded_residue (m := 529) (j := 390) (r := 28457) (A := 24433981) (B := 18042167) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r28457_s390 hb⟩


theorem count_28457 : ((List.range 529).countP (fun t => decide (allowed_28457 t))) = 359 := by decide +kernel


def allowed_29315 (t : ℕ) : Prop := t % 23 ≠ 1 ∧ t % 23 ≠ 7 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 18 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 0 ∧ t % 529 ≠ 120 ∧ t % 529 ≠ 422 ∧ t % 529 ≠ 400 ∧ t % 529 ≠ 80 ∧ t % 529 ≠ 106 ∧ t % 529 ≠ 40 ∧ t % 529 ≠ 111 ∧ t % 529 ≠ 249 ∧ t % 529 ≠ 480
instance (t : ℕ) : Decidable (allowed_29315 t) := by unfold allowed_29315; infer_instance
theorem remaining_29315 (t : ℕ) (hb : Budget (2520*(46189*t+29315))) : allowed_29315 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 1) (r := 29315) (A := 1062347) (B := 75504) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29315_c1 hb,
    excluded_residue (m := 23) (j := 7) (r := 29315) (A := 1062347) (B := 352638) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29315_c7 hb,
    excluded_residue (m := 23) (j := 10) (r := 29315) (A := 1062347) (B := 491205) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29315_c10 hb,
    excluded_residue (m := 23) (j := 12) (r := 29315) (A := 1062347) (B := 583583) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29315_c12 hb,
    excluded_residue (m := 23) (j := 13) (r := 29315) (A := 1062347) (B := 629772) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29315_c13 hb,
    excluded_residue (m := 23) (j := 18) (r := 29315) (A := 1062347) (B := 860717) (k := 28) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29315_c18 hb,
    excluded_residue (m := 23) (j := 22) (r := 29315) (A := 1062347) (B := 1045473) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29315_c22 hb,
    excluded_residue (m := 529) (j := 0) (r := 29315) (A := 24433981) (B := 29315) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s0 hb,
    excluded_residue (m := 529) (j := 120) (r := 29315) (A := 24433981) (B := 5571995) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s120 hb,
    excluded_residue (m := 529) (j := 422) (r := 29315) (A := 24433981) (B := 19521073) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s422 hb,
    excluded_residue (m := 529) (j := 400) (r := 29315) (A := 24433981) (B := 18504915) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s400 hb,
    excluded_residue (m := 529) (j := 80) (r := 29315) (A := 24433981) (B := 3724435) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s80 hb,
    excluded_residue (m := 529) (j := 106) (r := 29315) (A := 24433981) (B := 4925349) (k := 90) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s106 hb,
    excluded_residue (m := 529) (j := 40) (r := 29315) (A := 24433981) (B := 1876875) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s40 hb,
    excluded_residue (m := 529) (j := 111) (r := 29315) (A := 24433981) (B := 5156294) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s111 hb,
    excluded_residue (m := 529) (j := 249) (r := 29315) (A := 24433981) (B := 11530376) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s249 hb,
    excluded_residue (m := 529) (j := 480) (r := 29315) (A := 24433981) (B := 22200035) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29315_s480 hb⟩


theorem count_29315 : ((List.range 529).countP (fun t => decide (allowed_29315 t))) = 358 := by decide +kernel


def allowed_29601 (t : ℕ) : Prop := t % 23 ≠ 4 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 19 ∧ t % 23 ≠ 20 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 508 ∧ t % 529 ≠ 6 ∧ t % 529 ≠ 513 ∧ t % 529 ≠ 193 ∧ t % 529 ≠ 153 ∧ t % 529 ≠ 522 ∧ t % 529 ≠ 224 ∧ t % 529 ≠ 362 ∧ t % 529 ≠ 64 ∧ t % 529 ≠ 113
instance (t : ℕ) : Decidable (allowed_29601 t) := by unfold allowed_29601; infer_instance
theorem remaining_29601 (t : ℕ) (hb : Budget (2520*(46189*t+29601))) : allowed_29601 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 4) (r := 29601) (A := 1062347) (B := 214357) (k := 7) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29601_c4 hb,
    excluded_residue (m := 23) (j := 5) (r := 29601) (A := 1062347) (B := 260546) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29601_c5 hb,
    excluded_residue (m := 23) (j := 10) (r := 29601) (A := 1062347) (B := 491491) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29601_c10 hb,
    excluded_residue (m := 23) (j := 11) (r := 29601) (A := 1062347) (B := 537680) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29601_c11 hb,
    excluded_residue (m := 23) (j := 19) (r := 29601) (A := 1062347) (B := 907192) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29601_c19 hb,
    excluded_residue (m := 23) (j := 20) (r := 29601) (A := 1062347) (B := 953381) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29601_c20 hb,
    excluded_residue (m := 23) (j := 22) (r := 29601) (A := 1062347) (B := 1045759) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r29601_c22 hb,
    excluded_residue (m := 529) (j := 508) (r := 29601) (A := 24433981) (B := 23493613) (k := 84) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s508 hb,
    excluded_residue (m := 529) (j := 6) (r := 29601) (A := 24433981) (B := 306735) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s6 hb,
    excluded_residue (m := 529) (j := 513) (r := 29601) (A := 24433981) (B := 23724558) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s513 hb,
    excluded_residue (m := 529) (j := 193) (r := 29601) (A := 24433981) (B := 8944078) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s193 hb,
    excluded_residue (m := 529) (j := 153) (r := 29601) (A := 24433981) (B := 7096518) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s153 hb,
    excluded_residue (m := 529) (j := 522) (r := 29601) (A := 24433981) (B := 24140259) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s522 hb,
    excluded_residue (m := 529) (j := 224) (r := 29601) (A := 24433981) (B := 10375937) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s224 hb,
    excluded_residue (m := 529) (j := 362) (r := 29601) (A := 24433981) (B := 16750019) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s362 hb,
    excluded_residue (m := 529) (j := 64) (r := 29601) (A := 24433981) (B := 2985697) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s64 hb,
    excluded_residue (m := 529) (j := 113) (r := 29601) (A := 24433981) (B := 5248958) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r29601_s113 hb⟩


theorem count_29601 : ((List.range 529).countP (fun t => decide (allowed_29601 t))) = 358 := by decide +kernel


def allowed_31603 (t : ℕ) : Prop := t % 23 ≠ 6 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 19 ∧ t % 23 ≠ 20 ∧ t % 529 ≠ 415 ∧ t % 529 ≠ 255 ∧ t % 529 ≠ 95 ∧ t % 529 ≠ 486 ∧ t % 529 ≠ 326 ∧ t % 529 ≠ 375 ∧ t % 529 ≠ 246 ∧ t % 529 ≠ 455
instance (t : ℕ) : Decidable (allowed_31603 t) := by unfold allowed_31603; infer_instance
theorem remaining_31603 (t : ℕ) (hb : Budget (2520*(46189*t+31603))) : allowed_31603 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 6) (r := 31603) (A := 1062347) (B := 308737) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r31603_c6 hb,
    excluded_residue (m := 23) (j := 8) (r := 31603) (A := 1062347) (B := 401115) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r31603_c8 hb,
    excluded_residue (m := 23) (j := 11) (r := 31603) (A := 1062347) (B := 539682) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r31603_c11 hb,
    excluded_residue (m := 23) (j := 14) (r := 31603) (A := 1062347) (B := 678249) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r31603_c14 hb,
    excluded_residue (m := 23) (j := 19) (r := 31603) (A := 1062347) (B := 909194) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r31603_c19 hb,
    excluded_residue (m := 23) (j := 20) (r := 31603) (A := 1062347) (B := 955383) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r31603_c20 hb,
    excluded_residue (m := 529) (j := 415) (r := 31603) (A := 24433981) (B := 19200038) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s415 hb,
    excluded_residue (m := 529) (j := 255) (r := 31603) (A := 24433981) (B := 11809798) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s255 hb,
    excluded_residue (m := 529) (j := 95) (r := 31603) (A := 24433981) (B := 4419558) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s95 hb,
    excluded_residue (m := 529) (j := 486) (r := 31603) (A := 24433981) (B := 22479457) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s486 hb,
    excluded_residue (m := 529) (j := 326) (r := 31603) (A := 24433981) (B := 15089217) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s326 hb,
    excluded_residue (m := 529) (j := 375) (r := 31603) (A := 24433981) (B := 17352478) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s375 hb,
    excluded_residue (m := 529) (j := 246) (r := 31603) (A := 24433981) (B := 11394097) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s246 hb,
    excluded_residue (m := 529) (j := 455) (r := 31603) (A := 24433981) (B := 21047598) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r31603_s455 hb⟩


theorem count_31603 : ((List.range 529).countP (fun t => decide (allowed_31603 t))) = 383 := by decide +kernel


def allowed_32032 (t : ℕ) : Prop := t % 23 ≠ 2 ∧ t % 23 ≠ 3 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 17 ∧ t % 529 ≠ 0 ∧ t % 529 ≠ 391 ∧ t % 529 ≠ 231 ∧ t % 529 ≠ 280 ∧ t % 529 ≠ 146 ∧ t % 529 ≠ 151 ∧ t % 529 ≠ 386 ∧ t % 529 ≠ 320 ∧ t % 529 ≠ 160
instance (t : ℕ) : Decidable (allowed_32032 t) := by unfold allowed_32032; infer_instance
theorem remaining_32032 (t : ℕ) (hb : Budget (2520*(46189*t+32032))) : allowed_32032 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 2) (r := 32032) (A := 1062347) (B := 124410) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c2 hb,
    excluded_residue (m := 23) (j := 3) (r := 32032) (A := 1062347) (B := 170599) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c3 hb,
    excluded_residue (m := 23) (j := 5) (r := 32032) (A := 1062347) (B := 262977) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c5 hb,
    excluded_residue (m := 23) (j := 11) (r := 32032) (A := 1062347) (B := 540111) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c11 hb,
    excluded_residue (m := 23) (j := 14) (r := 32032) (A := 1062347) (B := 678678) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c14 hb,
    excluded_residue (m := 23) (j := 15) (r := 32032) (A := 1062347) (B := 724867) (k := 33) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c15 hb,
    excluded_residue (m := 23) (j := 16) (r := 32032) (A := 1062347) (B := 771056) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c16 hb,
    excluded_residue (m := 23) (j := 17) (r := 32032) (A := 1062347) (B := 817245) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32032_c17 hb,
    excluded_residue (m := 529) (j := 0) (r := 32032) (A := 24433981) (B := 32032) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s0 hb,
    excluded_residue (m := 529) (j := 391) (r := 32032) (A := 24433981) (B := 18091931) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s391 hb,
    excluded_residue (m := 529) (j := 231) (r := 32032) (A := 24433981) (B := 10701691) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s231 hb,
    excluded_residue (m := 529) (j := 280) (r := 32032) (A := 24433981) (B := 12964952) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s280 hb,
    excluded_residue (m := 529) (j := 146) (r := 32032) (A := 24433981) (B := 6775626) (k := 84) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s146 hb,
    excluded_residue (m := 529) (j := 151) (r := 32032) (A := 24433981) (B := 7006571) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s151 hb,
    excluded_residue (m := 529) (j := 386) (r := 32032) (A := 24433981) (B := 17860986) (k := 90) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s386 hb,
    excluded_residue (m := 529) (j := 320) (r := 32032) (A := 24433981) (B := 14812512) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s320 hb,
    excluded_residue (m := 529) (j := 160) (r := 32032) (A := 24433981) (B := 7422272) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32032_s160 hb⟩


theorem count_32032 : ((List.range 529).countP (fun t => decide (allowed_32032 t))) = 336 := by decide +kernel


def allowed_32461 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 2 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 18 ∧ t % 529 ≠ 185 ∧ t % 529 ≠ 56 ∧ t % 529 ≠ 265 ∧ t % 529 ≠ 385 ∧ t % 529 ≠ 65 ∧ t % 529 ≠ 296 ∧ t % 529 ≠ 434 ∧ t % 529 ≠ 136
instance (t : ℕ) : Decidable (allowed_32461 t) := by unfold allowed_32461; infer_instance
theorem remaining_32461 (t : ℕ) (hb : Budget (2520*(46189*t+32461))) : allowed_32461 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 32461) (A := 1062347) (B := 32461) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32461_c0 hb,
    excluded_residue (m := 23) (j := 2) (r := 32461) (A := 1062347) (B := 124839) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32461_c2 hb,
    excluded_residue (m := 23) (j := 5) (r := 32461) (A := 1062347) (B := 263406) (k := 15) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32461_c5 hb,
    excluded_residue (m := 23) (j := 8) (r := 32461) (A := 1062347) (B := 401973) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32461_c8 hb,
    excluded_residue (m := 23) (j := 13) (r := 32461) (A := 1062347) (B := 632918) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32461_c13 hb,
    excluded_residue (m := 23) (j := 14) (r := 32461) (A := 1062347) (B := 679107) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32461_c14 hb,
    excluded_residue (m := 23) (j := 18) (r := 32461) (A := 1062347) (B := 863863) (k := 32) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r32461_c18 hb,
    excluded_residue (m := 529) (j := 185) (r := 32461) (A := 24433981) (B := 8577426) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s185 hb,
    excluded_residue (m := 529) (j := 56) (r := 32461) (A := 24433981) (B := 2619045) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s56 hb,
    excluded_residue (m := 529) (j := 265) (r := 32461) (A := 24433981) (B := 12272546) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s265 hb,
    excluded_residue (m := 529) (j := 385) (r := 32461) (A := 24433981) (B := 17815226) (k := 13) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s385 hb,
    excluded_residue (m := 529) (j := 65) (r := 32461) (A := 24433981) (B := 3034746) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s65 hb,
    excluded_residue (m := 529) (j := 296) (r := 32461) (A := 24433981) (B := 13704405) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s296 hb,
    excluded_residue (m := 529) (j := 434) (r := 32461) (A := 24433981) (B := 20078487) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s434 hb,
    excluded_residue (m := 529) (j := 136) (r := 32461) (A := 24433981) (B := 6314165) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r32461_s136 hb⟩


theorem count_32461 : ((List.range 529).countP (fun t => decide (allowed_32461 t))) = 360 := by decide +kernel


def allowed_35321 (t : ℕ) : Prop := t % 23 ≠ 3 ∧ t % 23 ≠ 5 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 17 ∧ t % 529 ≠ 368 ∧ t % 529 ≠ 506 ∧ t % 529 ≠ 208 ∧ t % 529 ≠ 257 ∧ t % 529 ≠ 128 ∧ t % 529 ≠ 337 ∧ t % 529 ≠ 297 ∧ t % 529 ≠ 137
instance (t : ℕ) : Decidable (allowed_35321 t) := by unfold allowed_35321; infer_instance
theorem remaining_35321 (t : ℕ) (hb : Budget (2520*(46189*t+35321))) : allowed_35321 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 3) (r := 35321) (A := 1062347) (B := 173888) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r35321_c3 hb,
    excluded_residue (m := 23) (j := 5) (r := 35321) (A := 1062347) (B := 266266) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r35321_c5 hb,
    excluded_residue (m := 23) (j := 11) (r := 35321) (A := 1062347) (B := 543400) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r35321_c11 hb,
    excluded_residue (m := 23) (j := 14) (r := 35321) (A := 1062347) (B := 681967) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r35321_c14 hb,
    excluded_residue (m := 23) (j := 16) (r := 35321) (A := 1062347) (B := 774345) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r35321_c16 hb,
    excluded_residue (m := 23) (j := 17) (r := 35321) (A := 1062347) (B := 820534) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r35321_c17 hb,
    excluded_residue (m := 529) (j := 368) (r := 35321) (A := 24433981) (B := 17032873) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s368 hb,
    excluded_residue (m := 529) (j := 506) (r := 35321) (A := 24433981) (B := 23406955) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s506 hb,
    excluded_residue (m := 529) (j := 208) (r := 35321) (A := 24433981) (B := 9642633) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s208 hb,
    excluded_residue (m := 529) (j := 257) (r := 35321) (A := 24433981) (B := 11905894) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s257 hb,
    excluded_residue (m := 529) (j := 128) (r := 35321) (A := 24433981) (B := 5947513) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s128 hb,
    excluded_residue (m := 529) (j := 337) (r := 35321) (A := 24433981) (B := 15601014) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s337 hb,
    excluded_residue (m := 529) (j := 297) (r := 35321) (A := 24433981) (B := 13753454) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s297 hb,
    excluded_residue (m := 529) (j := 137) (r := 35321) (A := 24433981) (B := 6363214) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r35321_s137 hb⟩


theorem count_35321 : ((List.range 529).countP (fun t => decide (allowed_35321 t))) = 383 := by decide +kernel


def allowed_36608 (t : ℕ) : Prop := t % 23 ≠ 2 ∧ t % 23 ≠ 7 ∧ t % 23 ≠ 8 ∧ t % 23 ≠ 13 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 19 ∧ t % 529 ≠ 92 ∧ t % 529 ≠ 394 ∧ t % 529 ≠ 372 ∧ t % 529 ≠ 52 ∧ t % 529 ≠ 12 ∧ t % 529 ≠ 83 ∧ t % 529 ≠ 221 ∧ t % 529 ≠ 452 ∧ t % 529 ≠ 501
instance (t : ℕ) : Decidable (allowed_36608 t) := by unfold allowed_36608; infer_instance
theorem remaining_36608 (t : ℕ) (hb : Budget (2520*(46189*t+36608))) : allowed_36608 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 2) (r := 36608) (A := 1062347) (B := 128986) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r36608_c2 hb,
    excluded_residue (m := 23) (j := 7) (r := 36608) (A := 1062347) (B := 359931) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r36608_c7 hb,
    excluded_residue (m := 23) (j := 8) (r := 36608) (A := 1062347) (B := 406120) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r36608_c8 hb,
    excluded_residue (m := 23) (j := 13) (r := 36608) (A := 1062347) (B := 637065) (k := 28) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r36608_c13 hb,
    excluded_residue (m := 23) (j := 16) (r := 36608) (A := 1062347) (B := 775632) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r36608_c16 hb,
    excluded_residue (m := 23) (j := 17) (r := 36608) (A := 1062347) (B := 821821) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r36608_c17 hb,
    excluded_residue (m := 23) (j := 19) (r := 36608) (A := 1062347) (B := 914199) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r36608_c19 hb,
    excluded_residue (m := 529) (j := 92) (r := 36608) (A := 24433981) (B := 4285996) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s92 hb,
    excluded_residue (m := 529) (j := 394) (r := 36608) (A := 24433981) (B := 18235074) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s394 hb,
    excluded_residue (m := 529) (j := 372) (r := 36608) (A := 24433981) (B := 17218916) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s372 hb,
    excluded_residue (m := 529) (j := 52) (r := 36608) (A := 24433981) (B := 2438436) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s52 hb,
    excluded_residue (m := 529) (j := 12) (r := 36608) (A := 24433981) (B := 590876) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s12 hb,
    excluded_residue (m := 529) (j := 83) (r := 36608) (A := 24433981) (B := 3870295) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s83 hb,
    excluded_residue (m := 529) (j := 221) (r := 36608) (A := 24433981) (B := 10244377) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s221 hb,
    excluded_residue (m := 529) (j := 452) (r := 36608) (A := 24433981) (B := 20914036) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s452 hb,
    excluded_residue (m := 529) (j := 501) (r := 36608) (A := 24433981) (B := 23177297) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r36608_s501 hb⟩


theorem count_36608 : ((List.range 529).countP (fun t => decide (allowed_36608 t))) = 359 := by decide +kernel


def allowed_37752 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 11 ∧ t % 23 ≠ 16 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 20 ∧ t % 23 ≠ 22 ∧ t % 529 ≠ 464 ∧ t % 529 ≠ 304 ∧ t % 529 ≠ 6 ∧ t % 529 ≠ 144 ∧ t % 529 ≠ 375 ∧ t % 529 ≠ 424 ∧ t % 529 ≠ 317 ∧ t % 529 ≠ 295 ∧ t % 529 ≠ 504
instance (t : ℕ) : Decidable (allowed_37752 t) := by unfold allowed_37752; infer_instance
theorem remaining_37752 (t : ℕ) (hb : Budget (2520*(46189*t+37752))) : allowed_37752 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 37752) (A := 1062347) (B := 37752) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r37752_c0 hb,
    excluded_residue (m := 23) (j := 9) (r := 37752) (A := 1062347) (B := 453453) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r37752_c9 hb,
    excluded_residue (m := 23) (j := 11) (r := 37752) (A := 1062347) (B := 545831) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r37752_c11 hb,
    excluded_residue (m := 23) (j := 16) (r := 37752) (A := 1062347) (B := 776776) (k := 7) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r37752_c16 hb,
    excluded_residue (m := 23) (j := 17) (r := 37752) (A := 1062347) (B := 822965) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r37752_c17 hb,
    excluded_residue (m := 23) (j := 20) (r := 37752) (A := 1062347) (B := 961532) (k := 14) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r37752_c20 hb,
    excluded_residue (m := 23) (j := 22) (r := 37752) (A := 1062347) (B := 1053910) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r37752_c22 hb,
    excluded_residue (m := 529) (j := 464) (r := 37752) (A := 24433981) (B := 21469448) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s464 hb,
    excluded_residue (m := 529) (j := 304) (r := 37752) (A := 24433981) (B := 14079208) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s304 hb,
    excluded_residue (m := 529) (j := 6) (r := 37752) (A := 24433981) (B := 314886) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s6 hb,
    excluded_residue (m := 529) (j := 144) (r := 37752) (A := 24433981) (B := 6688968) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s144 hb,
    excluded_residue (m := 529) (j := 375) (r := 37752) (A := 24433981) (B := 17358627) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s375 hb,
    excluded_residue (m := 529) (j := 424) (r := 37752) (A := 24433981) (B := 19621888) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s424 hb,
    excluded_residue (m := 529) (j := 317) (r := 37752) (A := 24433981) (B := 14679665) (k := 45) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s317 hb,
    excluded_residue (m := 529) (j := 295) (r := 37752) (A := 24433981) (B := 13663507) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s295 hb,
    excluded_residue (m := 529) (j := 504) (r := 37752) (A := 24433981) (B := 23317008) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r37752_s504 hb⟩


theorem count_37752 : ((List.range 529).countP (fun t => decide (allowed_37752 t))) = 359 := by decide +kernel


def allowed_38896 (t : ℕ) : Prop := t % 23 ≠ 1 ∧ t % 23 ≠ 3 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 14 ∧ t % 23 ≠ 15 ∧ t % 23 ≠ 18 ∧ t % 529 ≠ 347 ∧ t % 529 ≠ 218 ∧ t % 529 ≠ 427 ∧ t % 529 ≠ 387 ∧ t % 529 ≠ 227 ∧ t % 529 ≠ 67 ∧ t % 529 ≠ 458 ∧ t % 529 ≠ 298
instance (t : ℕ) : Decidable (allowed_38896 t) := by unfold allowed_38896; infer_instance
theorem remaining_38896 (t : ℕ) (hb : Budget (2520*(46189*t+38896))) : allowed_38896 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 1) (r := 38896) (A := 1062347) (B := 85085) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r38896_c1 hb,
    excluded_residue (m := 23) (j := 3) (r := 38896) (A := 1062347) (B := 177463) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r38896_c3 hb,
    excluded_residue (m := 23) (j := 9) (r := 38896) (A := 1062347) (B := 454597) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r38896_c9 hb,
    excluded_residue (m := 23) (j := 14) (r := 38896) (A := 1062347) (B := 685542) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r38896_c14 hb,
    excluded_residue (m := 23) (j := 15) (r := 38896) (A := 1062347) (B := 731731) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r38896_c15 hb,
    excluded_residue (m := 23) (j := 18) (r := 38896) (A := 1062347) (B := 870298) (k := 36) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r38896_c18 hb,
    excluded_residue (m := 529) (j := 347) (r := 38896) (A := 24433981) (B := 16066479) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s347 hb,
    excluded_residue (m := 529) (j := 218) (r := 38896) (A := 24433981) (B := 10108098) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s218 hb,
    excluded_residue (m := 529) (j := 427) (r := 38896) (A := 24433981) (B := 19761599) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s427 hb,
    excluded_residue (m := 529) (j := 387) (r := 38896) (A := 24433981) (B := 17914039) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s387 hb,
    excluded_residue (m := 529) (j := 227) (r := 38896) (A := 24433981) (B := 10523799) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s227 hb,
    excluded_residue (m := 529) (j := 67) (r := 38896) (A := 24433981) (B := 3133559) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s67 hb,
    excluded_residue (m := 529) (j := 458) (r := 38896) (A := 24433981) (B := 21193458) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s458 hb,
    excluded_residue (m := 529) (j := 298) (r := 38896) (A := 24433981) (B := 13803218) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r38896_s298 hb⟩


theorem count_38896 : ((List.range 529).countP (fun t => decide (allowed_38896 t))) = 383 := by decide +kernel


def allowed_44187 (t : ℕ) : Prop := t % 23 ≠ 0 ∧ t % 23 ≠ 1 ∧ t % 23 ≠ 9 ∧ t % 23 ≠ 10 ∧ t % 23 ≠ 12 ∧ t % 23 ≠ 17 ∧ t % 23 ≠ 18 ∧ t % 529 ≠ 97 ∧ t % 529 ≠ 466 ∧ t % 529 ≠ 168 ∧ t % 529 ≠ 306 ∧ t % 529 ≠ 8 ∧ t % 529 ≠ 57 ∧ t % 529 ≠ 452 ∧ t % 529 ≠ 177 ∧ t % 529 ≠ 457 ∧ t % 529 ≠ 137
instance (t : ℕ) : Decidable (allowed_44187 t) := by unfold allowed_44187; infer_instance
theorem remaining_44187 (t : ℕ) (hb : Budget (2520*(46189*t+44187))) : allowed_44187 t := by
  exact ⟨
    excluded_residue (m := 23) (j := 0) (r := 44187) (A := 1062347) (B := 44187) (k := 6) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r44187_c0 hb,
    excluded_residue (m := 23) (j := 1) (r := 44187) (A := 1062347) (B := 90376) (k := 2) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r44187_c1 hb,
    excluded_residue (m := 23) (j := 9) (r := 44187) (A := 1062347) (B := 459888) (k := 16) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r44187_c9 hb,
    excluded_residue (m := 23) (j := 10) (r := 44187) (A := 1062347) (B := 506077) (k := 12) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r44187_c10 hb,
    excluded_residue (m := 23) (j := 12) (r := 44187) (A := 1062347) (B := 598455) (k := 4) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r44187_c12 hb,
    excluded_residue (m := 23) (j := 17) (r := 44187) (A := 1062347) (B := 829400) (k := 30) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r44187_c17 hb,
    excluded_residue (m := 23) (j := 18) (r := 44187) (A := 1062347) (B := 875589) (k := 3) (by decide) (by decide) (by decide) Batch.mod23_rootline_partial_r44187_c18 hb,
    excluded_residue (m := 529) (j := 97) (r := 44187) (A := 24433981) (B := 4524520) (k := 9) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s97 hb,
    excluded_residue (m := 529) (j := 466) (r := 44187) (A := 24433981) (B := 21568261) (k := 5) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s466 hb,
    excluded_residue (m := 529) (j := 168) (r := 44187) (A := 24433981) (B := 7803939) (k := 24) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s168 hb,
    excluded_residue (m := 529) (j := 306) (r := 44187) (A := 24433981) (B := 14178021) (k := 1) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s306 hb,
    excluded_residue (m := 529) (j := 8) (r := 44187) (A := 24433981) (B := 413699) (k := 20) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s8 hb,
    excluded_residue (m := 529) (j := 57) (r := 44187) (A := 24433981) (B := 2676960) (k := 8) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s57 hb,
    excluded_residue (m := 529) (j := 452) (r := 44187) (A := 24433981) (B := 20921615) (k := 84) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s452 hb,
    excluded_residue (m := 529) (j := 177) (r := 44187) (A := 24433981) (B := 8219640) (k := 11) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s177 hb,
    excluded_residue (m := 529) (j := 457) (r := 44187) (A := 24433981) (B := 21152560) (k := 18) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s457 hb,
    excluded_residue (m := 529) (j := 137) (r := 44187) (A := 24433981) (B := 6372080) (k := 10) (by decide) (by decide) (by decide) Batch.mod529_rootline_partial_r44187_s137 hb⟩


theorem count_44187 : ((List.range 529).countP (fun t => decide (allowed_44187 t))) = 358 := by decide +kernel


def remains (r t : ℕ) : Bool := match r with
  | 0 => decide (allowed_0 t)
  | 858 => decide (allowed_858 t)
  | 1287 => decide (allowed_1287 t)
  | 1716 => decide (allowed_1716 t)
  | 2431 => decide (allowed_2431 t)
  | 2574 => decide (allowed_2574 t)
  | 4862 => decide (allowed_4862 t)
  | 5291 => decide (allowed_5291 t)
  | 6149 => decide (allowed_6149 t)
  | 8151 => decide (allowed_8151 t)
  | 9009 => decide (allowed_9009 t)
  | 9867 => decide (allowed_9867 t)
  | 10582 => decide (allowed_10582 t)
  | 12155 => decide (allowed_12155 t)
  | 12584 => decide (allowed_12584 t)
  | 13013 => decide (allowed_13013 t)
  | 13442 => decide (allowed_13442 t)
  | 16302 => decide (allowed_16302 t)
  | 17017 => decide (allowed_17017 t)
  | 17160 => decide (allowed_17160 t)
  | 18733 => decide (allowed_18733 t)
  | 19877 => decide (allowed_19877 t)
  | 20306 => decide (allowed_20306 t)
  | 20735 => decide (allowed_20735 t)
  | 21164 => decide (allowed_21164 t)
  | 24310 => decide (allowed_24310 t)
  | 24453 => decide (allowed_24453 t)
  | 25168 => decide (allowed_25168 t)
  | 27170 => decide (allowed_27170 t)
  | 28028 => decide (allowed_28028 t)
  | 28457 => decide (allowed_28457 t)
  | 29315 => decide (allowed_29315 t)
  | 29601 => decide (allowed_29601 t)
  | 31603 => decide (allowed_31603 t)
  | 32032 => decide (allowed_32032 t)
  | 32461 => decide (allowed_32461 t)
  | 35321 => decide (allowed_35321 t)
  | 36608 => decide (allowed_36608 t)
  | 37752 => decide (allowed_37752 t)
  | 38896 => decide (allowed_38896 t)
  | 44187 => decide (allowed_44187 t)
  | _ => false


theorem remaining_of_known_residues (r t : ℕ) (hr : r ∈ ([0,858,1287,1716,2431,2574,4862,5291,6149,8151,9009,9867,10582,12155,12584,13013,13442,16302,17017,17160,18733,19877,20306,20735,21164,24310,24453,25168,27170,28028,28457,29315,29601,31603,32032,32461,35321,36608,37752,38896,44187] : List ℕ)) (hb : Budget (2520*(46189*t+r))) : remains r t = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decide_eq_true (remaining_0 t hb)
  · exact decide_eq_true (remaining_858 t hb)
  · exact decide_eq_true (remaining_1287 t hb)
  · exact decide_eq_true (remaining_1716 t hb)
  · exact decide_eq_true (remaining_2431 t hb)
  · exact decide_eq_true (remaining_2574 t hb)
  · exact decide_eq_true (remaining_4862 t hb)
  · exact decide_eq_true (remaining_5291 t hb)
  · exact decide_eq_true (remaining_6149 t hb)
  · exact decide_eq_true (remaining_8151 t hb)
  · exact decide_eq_true (remaining_9009 t hb)
  · exact decide_eq_true (remaining_9867 t hb)
  · exact decide_eq_true (remaining_10582 t hb)
  · exact decide_eq_true (remaining_12155 t hb)
  · exact decide_eq_true (remaining_12584 t hb)
  · exact decide_eq_true (remaining_13013 t hb)
  · exact decide_eq_true (remaining_13442 t hb)
  · exact decide_eq_true (remaining_16302 t hb)
  · exact decide_eq_true (remaining_17017 t hb)
  · exact decide_eq_true (remaining_17160 t hb)
  · exact decide_eq_true (remaining_18733 t hb)
  · exact decide_eq_true (remaining_19877 t hb)
  · exact decide_eq_true (remaining_20306 t hb)
  · exact decide_eq_true (remaining_20735 t hb)
  · exact decide_eq_true (remaining_21164 t hb)
  · exact decide_eq_true (remaining_24310 t hb)
  · exact decide_eq_true (remaining_24453 t hb)
  · exact decide_eq_true (remaining_25168 t hb)
  · exact decide_eq_true (remaining_27170 t hb)
  · exact decide_eq_true (remaining_28028 t hb)
  · exact decide_eq_true (remaining_28457 t hb)
  · exact decide_eq_true (remaining_29315 t hb)
  · exact decide_eq_true (remaining_29601 t hb)
  · exact decide_eq_true (remaining_31603 t hb)
  · exact decide_eq_true (remaining_32032 t hb)
  · exact decide_eq_true (remaining_32461 t hb)
  · exact decide_eq_true (remaining_35321 t hb)
  · exact decide_eq_true (remaining_36608 t hb)
  · exact decide_eq_true (remaining_37752 t hb)
  · exact decide_eq_true (remaining_38896 t hb)
  · exact decide_eq_true (remaining_44187 t hb)

theorem remains_period (r t : ℕ) : remains r (t % 529) = remains r t := by
  have h23 : t % 529 % 23 = t % 23 := Nat.mod_mod_of_dvd t (by decide : 23 ∣ 529)
  by_cases hr : r ∈ ([0,858,1287,1716,2431,2574,4862,5291,6149,8151,9009,9867,10582,12155,12584,13013,13442,16302,17017,17160,18733,19877,20306,20735,21164,24310,24453,25168,27170,28028,28457,29315,29601,31603,32032,32461,35321,36608,37752,38896,44187] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change decide (allowed_0 (t % 529)) = decide (allowed_0 t); simp only [allowed_0, h23, Nat.mod_mod]
    · change decide (allowed_858 (t % 529)) = decide (allowed_858 t); simp only [allowed_858, h23, Nat.mod_mod]
    · change decide (allowed_1287 (t % 529)) = decide (allowed_1287 t); simp only [allowed_1287, h23, Nat.mod_mod]
    · change decide (allowed_1716 (t % 529)) = decide (allowed_1716 t); simp only [allowed_1716, h23, Nat.mod_mod]
    · change decide (allowed_2431 (t % 529)) = decide (allowed_2431 t); simp only [allowed_2431, h23, Nat.mod_mod]
    · change decide (allowed_2574 (t % 529)) = decide (allowed_2574 t); simp only [allowed_2574, h23, Nat.mod_mod]
    · change decide (allowed_4862 (t % 529)) = decide (allowed_4862 t); simp only [allowed_4862, h23, Nat.mod_mod]
    · change decide (allowed_5291 (t % 529)) = decide (allowed_5291 t); simp only [allowed_5291, h23, Nat.mod_mod]
    · change decide (allowed_6149 (t % 529)) = decide (allowed_6149 t); simp only [allowed_6149, h23, Nat.mod_mod]
    · change decide (allowed_8151 (t % 529)) = decide (allowed_8151 t); simp only [allowed_8151, h23, Nat.mod_mod]
    · change decide (allowed_9009 (t % 529)) = decide (allowed_9009 t); simp only [allowed_9009, h23, Nat.mod_mod]
    · change decide (allowed_9867 (t % 529)) = decide (allowed_9867 t); simp only [allowed_9867, h23, Nat.mod_mod]
    · change decide (allowed_10582 (t % 529)) = decide (allowed_10582 t); simp only [allowed_10582, h23, Nat.mod_mod]
    · change decide (allowed_12155 (t % 529)) = decide (allowed_12155 t); simp only [allowed_12155, h23, Nat.mod_mod]
    · change decide (allowed_12584 (t % 529)) = decide (allowed_12584 t); simp only [allowed_12584, h23, Nat.mod_mod]
    · change decide (allowed_13013 (t % 529)) = decide (allowed_13013 t); simp only [allowed_13013, h23, Nat.mod_mod]
    · change decide (allowed_13442 (t % 529)) = decide (allowed_13442 t); simp only [allowed_13442, h23, Nat.mod_mod]
    · change decide (allowed_16302 (t % 529)) = decide (allowed_16302 t); simp only [allowed_16302, h23, Nat.mod_mod]
    · change decide (allowed_17017 (t % 529)) = decide (allowed_17017 t); simp only [allowed_17017, h23, Nat.mod_mod]
    · change decide (allowed_17160 (t % 529)) = decide (allowed_17160 t); simp only [allowed_17160, h23, Nat.mod_mod]
    · change decide (allowed_18733 (t % 529)) = decide (allowed_18733 t); simp only [allowed_18733, h23, Nat.mod_mod]
    · change decide (allowed_19877 (t % 529)) = decide (allowed_19877 t); simp only [allowed_19877, h23, Nat.mod_mod]
    · change decide (allowed_20306 (t % 529)) = decide (allowed_20306 t); simp only [allowed_20306, h23, Nat.mod_mod]
    · change decide (allowed_20735 (t % 529)) = decide (allowed_20735 t); simp only [allowed_20735, h23, Nat.mod_mod]
    · change decide (allowed_21164 (t % 529)) = decide (allowed_21164 t); simp only [allowed_21164, h23, Nat.mod_mod]
    · change decide (allowed_24310 (t % 529)) = decide (allowed_24310 t); simp only [allowed_24310, h23, Nat.mod_mod]
    · change decide (allowed_24453 (t % 529)) = decide (allowed_24453 t); simp only [allowed_24453, h23, Nat.mod_mod]
    · change decide (allowed_25168 (t % 529)) = decide (allowed_25168 t); simp only [allowed_25168, h23, Nat.mod_mod]
    · change decide (allowed_27170 (t % 529)) = decide (allowed_27170 t); simp only [allowed_27170, h23, Nat.mod_mod]
    · change decide (allowed_28028 (t % 529)) = decide (allowed_28028 t); simp only [allowed_28028, h23, Nat.mod_mod]
    · change decide (allowed_28457 (t % 529)) = decide (allowed_28457 t); simp only [allowed_28457, h23, Nat.mod_mod]
    · change decide (allowed_29315 (t % 529)) = decide (allowed_29315 t); simp only [allowed_29315, h23, Nat.mod_mod]
    · change decide (allowed_29601 (t % 529)) = decide (allowed_29601 t); simp only [allowed_29601, h23, Nat.mod_mod]
    · change decide (allowed_31603 (t % 529)) = decide (allowed_31603 t); simp only [allowed_31603, h23, Nat.mod_mod]
    · change decide (allowed_32032 (t % 529)) = decide (allowed_32032 t); simp only [allowed_32032, h23, Nat.mod_mod]
    · change decide (allowed_32461 (t % 529)) = decide (allowed_32461 t); simp only [allowed_32461, h23, Nat.mod_mod]
    · change decide (allowed_35321 (t % 529)) = decide (allowed_35321 t); simp only [allowed_35321, h23, Nat.mod_mod]
    · change decide (allowed_36608 (t % 529)) = decide (allowed_36608 t); simp only [allowed_36608, h23, Nat.mod_mod]
    · change decide (allowed_37752 (t % 529)) = decide (allowed_37752 t); simp only [allowed_37752, h23, Nat.mod_mod]
    · change decide (allowed_38896 (t % 529)) = decide (allowed_38896 t); simp only [allowed_38896, h23, Nat.mod_mod]
    · change decide (allowed_44187 (t % 529)) = decide (allowed_44187 t); simp only [allowed_44187, h23, Nat.mod_mod]
  · unfold remains; split <;> simp_all
#print axioms remaining_of_known_residues
/-- At shift one, 1, 23, q, and 23*q exceed the budget of three. -/
theorem reject_one_mod23 (n : ℕ) (hn : 530 < n) (hr : n % 23 = 1) :
    4^6 ≤ 139^6*(n-1) ∧ 3 < σ 0 (n-1) := by
  let q := n / 23
  have he := Nat.mod_add_div n 23
  rw [hr] at he
  change 1 + 23*q = n at he
  have hq : 23 < q := by omega
  have hf : n-1 = 23*q := by omega
  rw [hf]
  have bound := paired_divisors (d := 23) (q := q) (lo := 23) (hi := 1)
    ({1,23} : Finset ℕ) ({1,23} : Finset ℕ) (by decide) (by omega)
    (by decide) (by decide) (by simpa using hq)
  refine ⟨le_trans (by decide : (4 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  exact lt_of_lt_of_le (by decide) bound

theorem reject_class_mod23 (u b : ℕ) (hb : 530 < b) (hr : b % 23 = 1) :
    ¬ Budget (61573632120*u+b) := by
  let n := 61573632120*u+b
  have hn : 530 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 23 = 1 := by
    simp [n, Nat.add_mod, Nat.mul_mod, hr]
  intro h
  exact (not_lt_of_ge (h 1 (by decide) (by dsimp [n] at *; omega))) (reject_one_mod23 n hn hm).2

#print axioms reject_class_mod23
theorem stage3_count_0 : ((List.range 529).countP (fun t => decide (allowed_0 t ∧ 530 < 2520*(46189*t+0) ∧ (2520*(46189*t+0)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_858 : ((List.range 529).countP (fun t => decide (allowed_858 t ∧ 530 < 2520*(46189*t+858) ∧ (2520*(46189*t+858)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_1287 : ((List.range 529).countP (fun t => decide (allowed_1287 t ∧ 530 < 2520*(46189*t+1287) ∧ (2520*(46189*t+1287)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_1716 : ((List.range 529).countP (fun t => decide (allowed_1716 t ∧ 530 < 2520*(46189*t+1716) ∧ (2520*(46189*t+1716)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_2431 : ((List.range 529).countP (fun t => decide (allowed_2431 t ∧ 530 < 2520*(46189*t+2431) ∧ (2520*(46189*t+2431)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_2574 : ((List.range 529).countP (fun t => decide (allowed_2574 t ∧ 530 < 2520*(46189*t+2574) ∧ (2520*(46189*t+2574)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_4862 : ((List.range 529).countP (fun t => decide (allowed_4862 t ∧ 530 < 2520*(46189*t+4862) ∧ (2520*(46189*t+4862)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_5291 : ((List.range 529).countP (fun t => decide (allowed_5291 t ∧ 530 < 2520*(46189*t+5291) ∧ (2520*(46189*t+5291)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_6149 : ((List.range 529).countP (fun t => decide (allowed_6149 t ∧ 530 < 2520*(46189*t+6149) ∧ (2520*(46189*t+6149)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_8151 : ((List.range 529).countP (fun t => decide (allowed_8151 t ∧ 530 < 2520*(46189*t+8151) ∧ (2520*(46189*t+8151)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_9009 : ((List.range 529).countP (fun t => decide (allowed_9009 t ∧ 530 < 2520*(46189*t+9009) ∧ (2520*(46189*t+9009)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_9867 : ((List.range 529).countP (fun t => decide (allowed_9867 t ∧ 530 < 2520*(46189*t+9867) ∧ (2520*(46189*t+9867)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_10582 : ((List.range 529).countP (fun t => decide (allowed_10582 t ∧ 530 < 2520*(46189*t+10582) ∧ (2520*(46189*t+10582)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_12155 : ((List.range 529).countP (fun t => decide (allowed_12155 t ∧ 530 < 2520*(46189*t+12155) ∧ (2520*(46189*t+12155)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_12584 : ((List.range 529).countP (fun t => decide (allowed_12584 t ∧ 530 < 2520*(46189*t+12584) ∧ (2520*(46189*t+12584)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_13013 : ((List.range 529).countP (fun t => decide (allowed_13013 t ∧ 530 < 2520*(46189*t+13013) ∧ (2520*(46189*t+13013)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_13442 : ((List.range 529).countP (fun t => decide (allowed_13442 t ∧ 530 < 2520*(46189*t+13442) ∧ (2520*(46189*t+13442)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_16302 : ((List.range 529).countP (fun t => decide (allowed_16302 t ∧ 530 < 2520*(46189*t+16302) ∧ (2520*(46189*t+16302)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_17017 : ((List.range 529).countP (fun t => decide (allowed_17017 t ∧ 530 < 2520*(46189*t+17017) ∧ (2520*(46189*t+17017)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_17160 : ((List.range 529).countP (fun t => decide (allowed_17160 t ∧ 530 < 2520*(46189*t+17160) ∧ (2520*(46189*t+17160)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_18733 : ((List.range 529).countP (fun t => decide (allowed_18733 t ∧ 530 < 2520*(46189*t+18733) ∧ (2520*(46189*t+18733)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_19877 : ((List.range 529).countP (fun t => decide (allowed_19877 t ∧ 530 < 2520*(46189*t+19877) ∧ (2520*(46189*t+19877)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_20306 : ((List.range 529).countP (fun t => decide (allowed_20306 t ∧ 530 < 2520*(46189*t+20306) ∧ (2520*(46189*t+20306)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_20735 : ((List.range 529).countP (fun t => decide (allowed_20735 t ∧ 530 < 2520*(46189*t+20735) ∧ (2520*(46189*t+20735)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_21164 : ((List.range 529).countP (fun t => decide (allowed_21164 t ∧ 530 < 2520*(46189*t+21164) ∧ (2520*(46189*t+21164)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_24310 : ((List.range 529).countP (fun t => decide (allowed_24310 t ∧ 530 < 2520*(46189*t+24310) ∧ (2520*(46189*t+24310)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_24453 : ((List.range 529).countP (fun t => decide (allowed_24453 t ∧ 530 < 2520*(46189*t+24453) ∧ (2520*(46189*t+24453)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_25168 : ((List.range 529).countP (fun t => decide (allowed_25168 t ∧ 530 < 2520*(46189*t+25168) ∧ (2520*(46189*t+25168)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_27170 : ((List.range 529).countP (fun t => decide (allowed_27170 t ∧ 530 < 2520*(46189*t+27170) ∧ (2520*(46189*t+27170)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_28028 : ((List.range 529).countP (fun t => decide (allowed_28028 t ∧ 530 < 2520*(46189*t+28028) ∧ (2520*(46189*t+28028)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_28457 : ((List.range 529).countP (fun t => decide (allowed_28457 t ∧ 530 < 2520*(46189*t+28457) ∧ (2520*(46189*t+28457)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_29315 : ((List.range 529).countP (fun t => decide (allowed_29315 t ∧ 530 < 2520*(46189*t+29315) ∧ (2520*(46189*t+29315)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_29601 : ((List.range 529).countP (fun t => decide (allowed_29601 t ∧ 530 < 2520*(46189*t+29601) ∧ (2520*(46189*t+29601)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_31603 : ((List.range 529).countP (fun t => decide (allowed_31603 t ∧ 530 < 2520*(46189*t+31603) ∧ (2520*(46189*t+31603)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_32032 : ((List.range 529).countP (fun t => decide (allowed_32032 t ∧ 530 < 2520*(46189*t+32032) ∧ (2520*(46189*t+32032)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_32461 : ((List.range 529).countP (fun t => decide (allowed_32461 t ∧ 530 < 2520*(46189*t+32461) ∧ (2520*(46189*t+32461)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_35321 : ((List.range 529).countP (fun t => decide (allowed_35321 t ∧ 530 < 2520*(46189*t+35321) ∧ (2520*(46189*t+35321)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_36608 : ((List.range 529).countP (fun t => decide (allowed_36608 t ∧ 530 < 2520*(46189*t+36608) ∧ (2520*(46189*t+36608)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_37752 : ((List.range 529).countP (fun t => decide (allowed_37752 t ∧ 530 < 2520*(46189*t+37752) ∧ (2520*(46189*t+37752)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_38896 : ((List.range 529).countP (fun t => decide (allowed_38896 t ∧ 530 < 2520*(46189*t+38896) ∧ (2520*(46189*t+38896)) % 23 = 1))) = 21 := by decide +kernel
theorem stage3_count_44187 : ((List.range 529).countP (fun t => decide (allowed_44187 t ∧ 530 < 2520*(46189*t+44187) ∧ (2520*(46189*t+44187)) % 23 = 1))) = 21 := by decide +kernel
/-- A whole remaining class fails the budget at shift eight. -/
theorem reject_class_shift8 (u b : ℕ) (hb : 8472 < b) (hr : b % 184 = 8) :
    let n := 61573632120*u+b
    24 < n ∧ 8 ≤ n ∧ 11^6 ≤ 139^6*(n-8) ∧ 10 < σ 0 (n-8) := by
  let n := 61573632120*u+b
  let q := n / 184
  have hn : 8472 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 184 = 8 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 184
  rw [hm] at he
  change 8 + 184*q = n at he
  have hq : 46 < q := by omega
  change 24 < n ∧ 8 ≤ n ∧ 11^6 ≤ 139^6*(n-8) ∧ 10 < σ 0 (n-8)
  have hf : n-8 = 184*q := by omega
  rw [hf]
  have bound := paired_divisors (d := 184) (q := q) (lo := 46) (hi := 4)
    ({1,2,4,8,23,46} : Finset ℕ) ({4,8,23,46,92,184} : Finset ℕ)
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (11 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩

#print axioms reject_class_shift8
theorem shift8_count_0 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+0); decide (allowed_0 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_858 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+858); decide (allowed_858 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_1287 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1287); decide (allowed_1287 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_1716 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1716); decide (allowed_1716 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_2431 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2431); decide (allowed_2431 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_2574 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2574); decide (allowed_2574 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_4862 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+4862); decide (allowed_4862 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_5291 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+5291); decide (allowed_5291 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_6149 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+6149); decide (allowed_6149 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_8151 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+8151); decide (allowed_8151 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_9009 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9009); decide (allowed_9009 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_9867 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9867); decide (allowed_9867 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_10582 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+10582); decide (allowed_10582 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_12155 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12155); decide (allowed_12155 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_12584 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12584); decide (allowed_12584 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_13013 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13013); decide (allowed_13013 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_13442 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13442); decide (allowed_13442 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_16302 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+16302); decide (allowed_16302 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_17017 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17017); decide (allowed_17017 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_17160 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17160); decide (allowed_17160 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_18733 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+18733); decide (allowed_18733 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_19877 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+19877); decide (allowed_19877 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_20306 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20306); decide (allowed_20306 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_20735 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20735); decide (allowed_20735 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_21164 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+21164); decide (allowed_21164 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_24310 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24310); decide (allowed_24310 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_24453 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24453); decide (allowed_24453 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_25168 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+25168); decide (allowed_25168 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_27170 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+27170); decide (allowed_27170 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_28028 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28028); decide (allowed_28028 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_28457 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28457); decide (allowed_28457 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_29315 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29315); decide (allowed_29315 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_29601 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29601); decide (allowed_29601 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_31603 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+31603); decide (allowed_31603 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_32032 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32032); decide (allowed_32032 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_32461 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32461); decide (allowed_32461 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_35321 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+35321); decide (allowed_35321 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_36608 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+36608); decide (allowed_36608 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_37752 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+37752); decide (allowed_37752 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_38896 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+38896); decide (allowed_38896 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
theorem shift8_count_44187 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+44187); decide (allowed_44187 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ 8472 < b ∧ b % 184 = 8))) = 22 := by decide +kernel
/-- A whole remaining class fails the budget at shift eighteen. -/
theorem reject_class_shift18 (u b : ℕ) (hb : 171414 < b) (hr : b % 414 = 18) :
    let n := 61573632120*u+b
    24 < n ∧ 18 ≤ n ∧ 21^6 ≤ 139^6*(n-18) ∧ 20 < σ 0 (n-18) := by
  let n := 61573632120*u+b
  let q := n / 414
  have hn : 171414 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 414 = 18 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 414
  rw [hm] at he
  change 18 + 414*q = n at he
  have hq : 414 < q := by omega
  change 24 < n ∧ 18 ≤ n ∧ 21^6 ≤ 139^6*(n-18) ∧ 20 < σ 0 (n-18)
  have hf : n-18 = 414*q := by omega
  rw [hf]
  have bound := paired_divisors (d := 414) (q := q) (lo := 414) (hi := 1)
    ({1,2,3,6,9,18,23,46,69,138,207,414} : Finset ℕ) ({1,2,3,6,9,18,23,46,69,138,207,414} : Finset ℕ)
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (21 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩


#print axioms reject_class_shift18
theorem shift18_count_0 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+0); decide (allowed_0 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_858 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+858); decide (allowed_858 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_1287 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1287); decide (allowed_1287 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_1716 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1716); decide (allowed_1716 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_2431 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2431); decide (allowed_2431 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_2574 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2574); decide (allowed_2574 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_4862 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+4862); decide (allowed_4862 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_5291 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+5291); decide (allowed_5291 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_6149 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+6149); decide (allowed_6149 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_8151 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+8151); decide (allowed_8151 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_9009 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9009); decide (allowed_9009 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_9867 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9867); decide (allowed_9867 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_10582 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+10582); decide (allowed_10582 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_12155 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12155); decide (allowed_12155 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_12584 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12584); decide (allowed_12584 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_13013 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13013); decide (allowed_13013 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_13442 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13442); decide (allowed_13442 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_16302 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+16302); decide (allowed_16302 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_17017 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17017); decide (allowed_17017 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_17160 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17160); decide (allowed_17160 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_18733 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+18733); decide (allowed_18733 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_19877 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+19877); decide (allowed_19877 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_20306 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20306); decide (allowed_20306 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_20735 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20735); decide (allowed_20735 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_21164 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+21164); decide (allowed_21164 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_24310 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24310); decide (allowed_24310 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_24453 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24453); decide (allowed_24453 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_25168 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+25168); decide (allowed_25168 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_27170 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+27170); decide (allowed_27170 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_28028 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28028); decide (allowed_28028 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_28457 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28457); decide (allowed_28457 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_29315 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29315); decide (allowed_29315 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_29601 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29601); decide (allowed_29601 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_31603 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+31603); decide (allowed_31603 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_32032 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32032); decide (allowed_32032 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_32461 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32461); decide (allowed_32461 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_35321 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+35321); decide (allowed_35321 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_36608 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+36608); decide (allowed_36608 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_37752 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+37752); decide (allowed_37752 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_38896 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+38896); decide (allowed_38896 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
theorem shift18_count_44187 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+44187); decide (allowed_44187 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ 171414 < b ∧ b % 414 = 18))) = 22 := by decide +kernel
/-- A whole remaining class fails the budget at shift twenty. -/
theorem reject_class_shift20 (u b : ℕ) (hb : 211620 < b) (hr : b % 460 = 20) :
    let n := 61573632120*u+b
    24 < n ∧ 20 ≤ n ∧ 23^6 ≤ 139^6*(n-20) ∧ 22 < σ 0 (n-20) := by
  let n := 61573632120*u+b
  let q := n / 460
  have hn : 211620 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 460 = 20 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 460
  rw [hm] at he
  change 20 + 460*q = n at he
  have hq : 460 < q := by omega
  change 24 < n ∧ 20 ≤ n ∧ 23^6 ≤ 139^6*(n-20) ∧ 22 < σ 0 (n-20)
  have hf : n-20 = 460*q := by omega
  rw [hf]
  have bound := paired_divisors (d := 460) (q := q) (lo := 460) (hi := 1)
    ({1,2,4,5,10,20,23,46,92,115,230,460} : Finset ℕ) ({1,2,4,5,10,20,23,46,92,115,230,460} : Finset ℕ)
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (23 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩



#print axioms reject_class_shift20
theorem shift20_count_0 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+0); decide (allowed_0 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_858 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+858); decide (allowed_858 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_1287 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1287); decide (allowed_1287 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_1716 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1716); decide (allowed_1716 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_2431 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2431); decide (allowed_2431 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_2574 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2574); decide (allowed_2574 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_4862 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+4862); decide (allowed_4862 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_5291 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+5291); decide (allowed_5291 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_6149 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+6149); decide (allowed_6149 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_8151 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+8151); decide (allowed_8151 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_9009 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9009); decide (allowed_9009 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_9867 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9867); decide (allowed_9867 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_10582 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+10582); decide (allowed_10582 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_12155 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12155); decide (allowed_12155 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_12584 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12584); decide (allowed_12584 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_13013 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13013); decide (allowed_13013 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_13442 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13442); decide (allowed_13442 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_16302 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+16302); decide (allowed_16302 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_17017 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17017); decide (allowed_17017 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_17160 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17160); decide (allowed_17160 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_18733 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+18733); decide (allowed_18733 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_19877 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+19877); decide (allowed_19877 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_20306 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20306); decide (allowed_20306 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_20735 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20735); decide (allowed_20735 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_21164 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+21164); decide (allowed_21164 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_24310 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24310); decide (allowed_24310 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_24453 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24453); decide (allowed_24453 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_25168 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+25168); decide (allowed_25168 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_27170 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+27170); decide (allowed_27170 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_28028 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28028); decide (allowed_28028 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_28457 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28457); decide (allowed_28457 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_29315 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29315); decide (allowed_29315 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_29601 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29601); decide (allowed_29601 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_31603 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+31603); decide (allowed_31603 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_32032 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32032); decide (allowed_32032 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_32461 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32461); decide (allowed_32461 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_35321 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+35321); decide (allowed_35321 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_36608 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+36608); decide (allowed_36608 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_37752 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+37752); decide (allowed_37752 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_38896 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+38896); decide (allowed_38896 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
theorem shift20_count_44187 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+44187); decide (allowed_44187 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ 211620 < b ∧ b % 460 = 20))) = 22 := by decide +kernel
/-- A whole remaining class fails the budget at shift nine. -/
theorem reject_class_shift9 (u b : ℕ) (hb : 42858 < b) (hr : b % 207 = 9) :
    let n := 61573632120*u+b
    24 < n ∧ 9 ≤ n ∧ 12^6 ≤ 139^6*(n-9) ∧ 11 < σ 0 (n-9) := by
  let n := 61573632120*u+b
  let q := n / 207
  have hn : 42858 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 207 = 9 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 207
  rw [hm] at he
  change 9 + 207*q = n at he
  have hq : 207 < q := by omega
  change 24 < n ∧ 9 ≤ n ∧ 12^6 ≤ 139^6*(n-9) ∧ 11 < σ 0 (n-9)
  have hf : n-9 = 207*q := by omega
  rw [hf]
  have bound := paired_divisors (d := 207) (q := q) (lo := 207) (hi := 1)
    ({1,3,9,23,69,207} : Finset ℕ) ({1,3,9,23,69,207} : Finset ℕ)
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (12 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩




#print axioms reject_class_shift9
theorem shift9_count_0 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+0); decide (allowed_0 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_858 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+858); decide (allowed_858 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_1287 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1287); decide (allowed_1287 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_1716 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1716); decide (allowed_1716 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_2431 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2431); decide (allowed_2431 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_2574 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2574); decide (allowed_2574 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_4862 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+4862); decide (allowed_4862 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_5291 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+5291); decide (allowed_5291 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_6149 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+6149); decide (allowed_6149 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_8151 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+8151); decide (allowed_8151 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_9009 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9009); decide (allowed_9009 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_9867 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9867); decide (allowed_9867 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_10582 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+10582); decide (allowed_10582 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_12155 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12155); decide (allowed_12155 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_12584 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12584); decide (allowed_12584 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_13013 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13013); decide (allowed_13013 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_13442 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13442); decide (allowed_13442 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_16302 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+16302); decide (allowed_16302 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_17017 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17017); decide (allowed_17017 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_17160 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17160); decide (allowed_17160 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_18733 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+18733); decide (allowed_18733 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_19877 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+19877); decide (allowed_19877 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_20306 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20306); decide (allowed_20306 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_20735 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20735); decide (allowed_20735 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_21164 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+21164); decide (allowed_21164 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_24310 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24310); decide (allowed_24310 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_24453 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24453); decide (allowed_24453 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_25168 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+25168); decide (allowed_25168 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_27170 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+27170); decide (allowed_27170 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_28028 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28028); decide (allowed_28028 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_28457 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28457); decide (allowed_28457 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_29315 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29315); decide (allowed_29315 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_29601 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29601); decide (allowed_29601 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_31603 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+31603); decide (allowed_31603 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_32032 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32032); decide (allowed_32032 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_32461 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32461); decide (allowed_32461 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 0 := by decide +kernel
theorem shift9_count_35321 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+35321); decide (allowed_35321 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_36608 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+36608); decide (allowed_36608 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_37752 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+37752); decide (allowed_37752 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_38896 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+38896); decide (allowed_38896 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
theorem shift9_count_44187 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+44187); decide (allowed_44187 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ 42858 < b ∧ b % 207 = 9))) = 22 := by decide +kernel
/-- Exclude a whole progression at shift ten using the eight divisors of 230. -/
theorem reject_class_shift10 (u b : ℕ) (hb : 52910 < b) (hr : b % 230 = 10) :
    let n := 61573632120*u+b
    24 < n ∧ 10 ≤ n ∧ 13^6 ≤ 139^6*(n-10) ∧ 12 < σ 0 (n-10) := by
  let n := 61573632120*u+b
  let q := n / 230
  have hn : 52910 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 230 = 10 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 230
  rw [hm] at he
  change 10 + 230*q = n at he
  have hq : 230 < q := by omega
  change 24 < n ∧ 10 ≤ n ∧ 13^6 ≤ 139^6*(n-10) ∧ 12 < σ 0 (n-10)
  have hf : n-10 = 230*q := by omega
  rw [hf]
  let D : Finset ℕ := {1,2,5,10,23,46,115,230}
  have bound := paired_divisors (d := 230) (q := q) (lo := 230) (hi := 1) D D
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (13 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩

#print axioms reject_class_shift10
theorem shift10_count_0 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+0); decide (allowed_0 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_858 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+858); decide (allowed_858 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_1287 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1287); decide (allowed_1287 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_1716 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1716); decide (allowed_1716 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_2431 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2431); decide (allowed_2431 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_2574 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2574); decide (allowed_2574 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_4862 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+4862); decide (allowed_4862 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_5291 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+5291); decide (allowed_5291 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_6149 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+6149); decide (allowed_6149 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_8151 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+8151); decide (allowed_8151 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_9009 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9009); decide (allowed_9009 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_9867 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9867); decide (allowed_9867 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_10582 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+10582); decide (allowed_10582 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_12155 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12155); decide (allowed_12155 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_12584 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12584); decide (allowed_12584 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_13013 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13013); decide (allowed_13013 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_13442 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13442); decide (allowed_13442 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_16302 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+16302); decide (allowed_16302 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_17017 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17017); decide (allowed_17017 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_17160 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17160); decide (allowed_17160 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_18733 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+18733); decide (allowed_18733 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_19877 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+19877); decide (allowed_19877 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_20306 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20306); decide (allowed_20306 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_20735 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20735); decide (allowed_20735 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_21164 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+21164); decide (allowed_21164 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_24310 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24310); decide (allowed_24310 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_24453 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24453); decide (allowed_24453 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_25168 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+25168); decide (allowed_25168 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_27170 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+27170); decide (allowed_27170 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_28028 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28028); decide (allowed_28028 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_28457 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28457); decide (allowed_28457 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_29315 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29315); decide (allowed_29315 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_29601 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29601); decide (allowed_29601 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_31603 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+31603); decide (allowed_31603 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_32032 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32032); decide (allowed_32032 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 0 := by decide +kernel
theorem shift10_count_32461 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32461); decide (allowed_32461 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_35321 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+35321); decide (allowed_35321 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_36608 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+36608); decide (allowed_36608 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_37752 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+37752); decide (allowed_37752 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_38896 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+38896); decide (allowed_38896 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
theorem shift10_count_44187 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+44187); decide (allowed_44187 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ 52910 < b ∧ b % 230 = 10))) = 22 := by decide +kernel
/-- The shift-five exclusion for a full residue class. -/
theorem reject_class_shift5 (u b : ℕ) (hb : 13230 < b) (hr : b % 115 = 5) :
    let n := 61573632120*u+b
    24 < n ∧ 5 ≤ n ∧ 8^6 ≤ 139^6*(n-5) ∧ 7 < σ 0 (n-5) := by
  let n := 61573632120*u+b
  let q := n / 115
  have hn : 13230 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 115 = 5 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 115
  rw [hm] at he
  change 5 + 115*q = n at he
  have hq : 115 < q := by omega
  change 24 < n ∧ 5 ≤ n ∧ 8^6 ≤ 139^6*(n-5) ∧ 7 < σ 0 (n-5)
  have hf : n-5 = 115*q := by omega
  rw [hf]
  let D : Finset ℕ := {1,5,23,115}
  have bound := paired_divisors (d := 115) (q := q) (lo := 115) (hi := 1) D D
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (8 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩

#print axioms reject_class_shift5
theorem shift5_count_0 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+0); decide (allowed_0 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_858 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+858); decide (allowed_858 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_1287 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1287); decide (allowed_1287 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_1716 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1716); decide (allowed_1716 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_2431 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2431); decide (allowed_2431 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_2574 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2574); decide (allowed_2574 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 0 := by decide +kernel
theorem shift5_count_4862 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+4862); decide (allowed_4862 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_5291 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+5291); decide (allowed_5291 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_6149 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+6149); decide (allowed_6149 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_8151 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+8151); decide (allowed_8151 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_9009 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9009); decide (allowed_9009 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_9867 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9867); decide (allowed_9867 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 0 := by decide +kernel
theorem shift5_count_10582 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+10582); decide (allowed_10582 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_12155 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12155); decide (allowed_12155 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_12584 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12584); decide (allowed_12584 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_13013 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13013); decide (allowed_13013 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_13442 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13442); decide (allowed_13442 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_16302 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+16302); decide (allowed_16302 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_17017 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17017); decide (allowed_17017 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_17160 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17160); decide (allowed_17160 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 0 := by decide +kernel
theorem shift5_count_18733 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+18733); decide (allowed_18733 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_19877 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+19877); decide (allowed_19877 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_20306 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20306); decide (allowed_20306 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_20735 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20735); decide (allowed_20735 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_21164 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+21164); decide (allowed_21164 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_24310 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24310); decide (allowed_24310 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_24453 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24453); decide (allowed_24453 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 0 := by decide +kernel
theorem shift5_count_25168 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+25168); decide (allowed_25168 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_27170 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+27170); decide (allowed_27170 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_28028 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28028); decide (allowed_28028 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_28457 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28457); decide (allowed_28457 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_29315 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29315); decide (allowed_29315 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 0 := by decide +kernel
theorem shift5_count_29601 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29601); decide (allowed_29601 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_31603 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+31603); decide (allowed_31603 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_32032 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32032); decide (allowed_32032 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_32461 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32461); decide (allowed_32461 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_35321 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+35321); decide (allowed_35321 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_36608 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+36608); decide (allowed_36608 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 0 := by decide +kernel
theorem shift5_count_37752 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+37752); decide (allowed_37752 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_38896 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+38896); decide (allowed_38896 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem shift5_count_44187 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+44187); decide (allowed_44187 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ 13230 < b ∧ b % 115 = 5))) = 22 := by decide +kernel
theorem reject_class_shift45_17595 (u b : ℕ) (hb : 309584070 < b) (hr : b % 17595 = 45) :
    let n := 61573632120*u+b
    24 < n ∧ 45 ≤ n ∧ 48^6 ≤ 139^6*(n-45) ∧ 47 < σ 0 (n-45) := by
  let n := 61573632120*u+b
  let q := n / 17595
  have hn : 309584070 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 17595 = 45 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 17595
  rw [hm] at he
  change 45 + 17595*q = n at he
  have hq : 17595 < q := by omega
  change 24 < n ∧ 45 ≤ n ∧ 48^6 ≤ 139^6*(n-45) ∧ 47 < σ 0 (n-45)
  have hf : n-45 = 17595*q := by omega
  rw [hf]
  let D : Finset ℕ := {1,3,5,9,15,17,23,45,51,69,85,115,153,207,255,345,391,765,1035,1173,1955,3519,5865,17595}
  have bound := paired_divisors (d := 17595) (q := q) (lo := 17595) (hi := 1) D D
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (48 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩

#print axioms reject_class_shift45_17595

theorem reject_class_shift45_19665 (u b : ℕ) (hb : 386712270 < b) (hr : b % 19665 = 45) :
    let n := 61573632120*u+b
    24 < n ∧ 45 ≤ n ∧ 48^6 ≤ 139^6*(n-45) ∧ 47 < σ 0 (n-45) := by
  let n := 61573632120*u+b
  let q := n / 19665
  have hn : 386712270 < n := hb.trans_le (Nat.le_add_left _ _)
  have hm : n % 19665 = 45 := by simp [n, Nat.add_mod, Nat.mul_mod, hr]
  have he := Nat.mod_add_div n 19665
  rw [hm] at he
  change 45 + 19665*q = n at he
  have hq : 19665 < q := by omega
  change 24 < n ∧ 45 ≤ n ∧ 48^6 ≤ 139^6*(n-45) ∧ 47 < σ 0 (n-45)
  have hf : n-45 = 19665*q := by omega
  rw [hf]
  let D : Finset ℕ := {1,3,5,9,15,19,23,45,57,69,95,115,171,207,285,345,437,855,1035,1311,2185,3933,6555,19665}
  have bound := paired_divisors (d := 19665) (q := q) (lo := 19665) (hi := 1) D D
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact ⟨by omega, by omega, le_trans (by decide : (48 : ℕ)^6 ≤ 139^6*1)
    (Nat.mul_le_mul_left _ (by omega)), lt_of_lt_of_le (by decide) bound⟩

#print axioms reject_class_shift45_19665
theorem shift45_count_0 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+0); decide (allowed_0 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_858 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+858); decide (allowed_858 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_1287 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1287); decide (allowed_1287 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_1716 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+1716); decide (allowed_1716 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_2431 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2431); decide (allowed_2431 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_2574 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+2574); decide (allowed_2574 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_4862 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+4862); decide (allowed_4862 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_5291 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+5291); decide (allowed_5291 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_6149 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+6149); decide (allowed_6149 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_8151 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+8151); decide (allowed_8151 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_9009 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9009); decide (allowed_9009 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_9867 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+9867); decide (allowed_9867 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_10582 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+10582); decide (allowed_10582 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 21 := by decide +kernel
theorem shift45_count_12155 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12155); decide (allowed_12155 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_12584 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+12584); decide (allowed_12584 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_13013 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13013); decide (allowed_13013 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_13442 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+13442); decide (allowed_13442 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_16302 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+16302); decide (allowed_16302 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_17017 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17017); decide (allowed_17017 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_17160 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+17160); decide (allowed_17160 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 21 := by decide +kernel
theorem shift45_count_18733 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+18733); decide (allowed_18733 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_19877 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+19877); decide (allowed_19877 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_20306 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20306); decide (allowed_20306 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_20735 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+20735); decide (allowed_20735 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_21164 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+21164); decide (allowed_21164 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_24310 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24310); decide (allowed_24310 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_24453 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+24453); decide (allowed_24453 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_25168 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+25168); decide (allowed_25168 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_27170 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+27170); decide (allowed_27170 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_28028 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28028); decide (allowed_28028 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_28457 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+28457); decide (allowed_28457 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_29315 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29315); decide (allowed_29315 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_29601 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+29601); decide (allowed_29601 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_31603 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+31603); decide (allowed_31603 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_32032 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32032); decide (allowed_32032 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_32461 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+32461); decide (allowed_32461 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_35321 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+35321); decide (allowed_35321 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_36608 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+36608); decide (allowed_36608 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_37752 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+37752); decide (allowed_37752 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 22 := by decide +kernel
theorem shift45_count_38896 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+38896); decide (allowed_38896 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
theorem shift45_count_44187 : ((List.range 529).countP (fun t => let b := 2520*(46189*t+44187); decide (allowed_44187 t ∧ ¬ (530 < b ∧ b % 23 = 1) ∧ ¬ (8472 < b ∧ b % 184 = 8) ∧ ¬ (171414 < b ∧ b % 414 = 18) ∧ ¬ (211620 < b ∧ b % 460 = 20) ∧ ¬ (42858 < b ∧ b % 207 = 9) ∧ ¬ (52910 < b ∧ b % 230 = 10) ∧ ¬ (13230 < b ∧ b % 115 = 5) ∧ ((309584070 < b ∧ b % 17595 = 45) ∨ (386712270 < b ∧ b % 19665 = 45))))) = 0 := by decide +kernel
namespace ShortShiftBatch

private theorem exclude_factor {d k floor b : ℕ} (hd : 0 < d) (hk : k < d)
    (hperiod : 61573632120 % d = 0) (hb : d*floor+k ≤ b) (hr : b % d = k)
    (hn : 24 < d*floor) (hg : (k+3)^6 ≤ 139^6*(d*floor))
    (hcount : ∀ q ≥ floor, k+2 < σ 0 (d*q)) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  let n := 61573632120*u+b
  let q := n / d
  have hm : n % d = k := by simp [n, Nat.add_mod, Nat.mul_mod, hperiod, hr, Nat.mod_eq_of_lt hk]
  have he := Nat.mod_add_div n d
  rw [hm] at he
  change k + d*q = n at he
  have hbase := hb.trans (show b ≤ n from Nat.le_add_left _ _)
  have hprod : d*floor ≤ d*q := by omega
  have hf : floor ≤ q := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h hd
    omega
  change 24 < n ∧ k ≤ n ∧ (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k)
  rw [show n-k = d*q by omega]
  exact ⟨by omega, by omega, hg.trans (Nat.mul_le_mul_left _ hprod), hcount q hf⟩

/-- Representatives newly removed at shift 11 with fixed divisor 4301. -/
def bases_11_4301 : List ℕ := [937656720,3614771160,6291885600,8969000040,11646114480,14323228920,17000343360,19677457800,22354572240,25031686680,27708801120,30385915560,33063030000,35740144440,38417258880,41094373320,43771487760,49125716640,51802831080,54479945520,57157059960,59834174400,374053680,3051168120,5728282560,8405397000,11082511440,13759625880,16436740320,19113854760,21790969200,24468083640,27145198080,29822312520,32499426960,35176541400,37853655840,40530770280,45884999160,48562113600,51239228040,53916342480,56593456920,59270571360,2487565080,5164679520,7841793960,10518908400,13196022840,15873137280,18550251720,21227366160,23904480600,26581595040,29258709480,31935823920,34612938360,37290052800,42644281680,45321396120,47998510560,50675625000,53352739440,56029853880,58706968320,61384082760,1923962040,4601076480,7278190920,9955305360,12632419800,15309534240,17986648680,20663763120,23340877560,26017992000,28695106440,31372220880,34049335320,39403564200,42080678640,44757793080,47434907520,50112021960,52789136400,55466250840,58143365280,60820479720,655855200,3332969640,6010084080,8687198520,11364312960,16718541840,19395656280,22072770720,24749885160,27426999600,30104114040,32781228480,35458342920,38135457360,40812571800,43489686240,46166800680,48843915120,51521029560,54198144000,56875258440,59552372880,92252160,2769366600,5446481040,8123595480,13477824360,16154938800,18832053240,21509167680,24186282120,26863396560,29540511000,32217625440,34894739880,37571854320,40248968760,42926083200,45603197640,48280312080,50957426520,53634540960,56311655400,58988769840]

theorem rejected_11_4301 (b : ℕ) (hb : b ∈ bases_11_4301) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 11 ≤ n ∧ (11+3)^6 ≤ 139^6*(n-11) ∧ 11+2 < σ 0 (n-11) := by
  have cert : ∀ x ∈ bases_11_4301, 4301*21449+11 ≤ x ∧ x % 4301 = 11 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 4301) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,11,17,23,187,253,391}
  let T : Finset ℕ := {11,17,23,187,253,391,4301}
  have bound := paired_divisors (d := 4301) (q := q) (lo := 391) (hi := 11) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 11 with fixed divisor 4807. -/
def bases_11_4807 : List ℕ := [713873160,3390987600,6068102040,8745216480,11422330920,14099445360,16776559800,19453674240,22130788680,24807903120,27485017560,30162132000,32839246440,35516360880,38193475320,40870589760,43547704200,46224818640,48901933080,51579047520,54256161960,59610390840,5280715440,7957829880,10634944320,13312058760,15989173200,18666287640,21343402080,24020516520,26697630960,29374745400,32051859840,34728974280,37406088720,40083203160,42760317600,45437432040,48114546480,50791660920,53468775360,56145889800,58823004240,61500118680,1343782440,4020896880,6698011320,9375125760,12052240200,14729354640,17406469080,20083583520,22760697960,25437812400,28114926840,30792041280,33469155720,36146270160,41500499040,44177613480,46854727920,49531842360,52208956800,54886071240,57563185680,60240300120,1973691720,4650806160,7327920600,10005035040,12682149480,15359263920,18036378360,23390607240,26067721680,28744836120,31421950560,34099065000,36776179440,39453293880,42130408320,44807522760,47484637200,50161751640,52838866080,55515980520,58193094960,60870209400]

theorem rejected_11_4807 (b : ℕ) (hb : b ∈ bases_11_4807) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 11 ≤ n ∧ (11+3)^6 ≤ 139^6*(n-11) ∧ 11+2 < σ 0 (n-11) := by
  have cert : ∀ x ∈ bases_11_4807, 4807*148507+11 ≤ x ∧ x % 4807 = 11 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 4807) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,11,19,23,209,253,437}
  let T : Finset ℕ := {11,19,23,209,253,437,4807}
  have bound := paired_divisors (d := 4807) (q := q) (lo := 437) (hi := 11) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 13 with fixed divisor 5083. -/
def bases_13_5083 : List ℕ := [237116880,2914231320,5591345760,8268460200,10945574640,13622689080,18976917960,21654032400,24331146840,27008261280,29685375720,32362490160,35039604600,37716719040,40393833480,43070947920,45748062360,48425176800,51102291240,53779405680,56456520120,59133634560,1787025240,4464139680,7141254120,12495483000,15172597440,17849711880,20526826320,23203940760,25881055200,28558169640,31235284080,33912398520,36589512960,39266627400,41943741840,44620856280,47297970720,49975085160,52652199600,55329314040,58006428480,60683542920,2491529040,5168643480,7845757920,10522872360,13199986800,15877101240,18554215680,21231330120,23908444560,26585559000,31939787880,34616902320,37294016760,39971131200,42648245640,45325360080,48002474520,50679588960,53356703400,56033817840,58710932280,61388046720,518918400,3196032840,5873147280,8550261720,11227376160,13904490600,16581605040,19258719480,21935833920,24612948360,27290062800,29967177240,32644291680,35321406120,37998520560,40675635000,43352749440,46029863880,51384092760,54061207200,56738321640,59415436080,2632429800,5309544240,7986658680,10663773120,13340887560,16018002000,18695116440,21372230880,24049345320,26726459760,29403574200,32080688640,34757803080,37434917520,40112031960,42789146400,48143375280,50820489720,53497604160,56174718600,58851833040,61528947480]

theorem rejected_13_5083 (b : ℕ) (hb : b ∈ bases_13_5083) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 13 ≤ n ∧ (13+3)^6 ≤ 139^6*(n-13) ∧ 13+2 < σ 0 (n-13) := by
  have cert : ∀ x ∈ bases_13_5083, 5083*46649+13 ≤ x ∧ x % 5083 = 13 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 5083) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,13,17,23,221,299,391,5083}
  let T : Finset ℕ := {1,13,17,23,221,299,391,5083}
  have bound := paired_divisors (d := 5083) (q := q) (lo := 5083) (hi := 1) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 13 with fixed divisor 5681. -/
def bases_13_5681 : List ℕ := [2218015800,4895130240,7572244680,10249359120,12926473560,15603588000,18280702440,20957816880,23634931320,26312045760,28989160200,31666274640,34343389080,37020503520,39697617960,42374732400,45051846840,47728961280,50406075720,53083190160,58437419040,61114533480,2690447760,5367562200,8044676640,10721791080,13398905520,16076019960,18753134400,21430248840,24107363280,29461592160,32138706600,34815821040,37492935480,40170049920,42847164360,45524278800,48201393240,50878507680,53555622120,56232736560,58909851000,4107743640,6784858080,9461972520,12139086960,14816201400,17493315840,20170430280,22847544720,25524659160,28201773600,30878888040,33556002480,36233116920,38910231360,41587345800,44264460240,46941574680,49618689120,52295803560,54972918000,57650032440,60327146880,643242600,3320357040,5997471480,11351700360,14028814800,16705929240,19383043680,22060158120,24737272560,27414387000,30091501440,32768615880,35445730320,38122844760,40799959200,43477073640,46154188080,48831302520,51508416960,54185531400,56862645840,59539760280,2060538480,4737652920,7414767360,10091881800,12768996240,15446110680,18123225120,20800339560,23477454000,26154568440,28831682880,31508797320,34185911760,36863026200,39540140640,42217255080,47571483960,50248598400,52925712840,55602827280,58279941720,60957056160]

theorem rejected_13_5681 (b : ℕ) (hb : b ∈ bases_13_5681) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 13 ≤ n ∧ (13+3)^6 ≤ 139^6*(n-13) ∧ 13+2 < σ 0 (n-13) := by
  have cert : ∀ x ∈ bases_13_5681, 5681*113227+13 ≤ x ∧ x % 5681 = 13 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 5681) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,13,19,23,247,299,437,5681}
  let T : Finset ℕ := {1,13,19,23,247,299,437,5681}
  have bound := paired_divisors (d := 5681) (q := q) (lo := 5681) (hi := 1) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 84 with fixed divisor 32844. -/
def bases_84_32844 : List ℕ := [1293692400,3970806840,6647921280,9325035720,12002150160,14679264600,17356379040,20033493480,22710607920,25387722360,28064836800,30741951240,33419065680,36096180120,38773294560,41450409000,44127523440,46804637880,52158866760,54835981200,57513095640,60190210080,166486320,2843600760,5520715200,8197829640,10874944080,13552058520,16229172960,18906287400,21583401840,24260516280,26937630720,29614745160,32291859600,34968974040,37646088480,40323202920,45677431800,48354546240,51031660680,53708775120,56385889560,59063004000,2279997720,4957112160,7634226600,10311341040,12988455480,15665569920,18342684360,21019798800,23696913240,26374027680,29051142120,31728256560,34405371000,37082485440,42436714320,45113828760,47790943200,50468057640,53145172080,55822286520,58499400960,61176515400,307387080,2984501520,5661615960,8338730400,11015844840,13692959280,16370073720,19047188160,21724302600,24401417040,27078531480,29755645920,32432760360,35109874800,37786989240,40464103680,43141218120,45818332560,48495447000,51172561440,53849675880,56526790320,1011890880,3689005320,6366119760,9043234200,11720348640,14397463080,19751691960,22428806400,25105920840,27783035280,30460149720,33137264160,35814378600,38491493040,41168607480,43845721920,46522836360,49199950800,51877065240,54554179680,57231294120,59908408560,1857295440,4534409880,7211524320,9888638760,12565753200,15242867640,17919982080,20597096520,23274210960,25951325400,28628439840,31305554280,33982668720,36659783160,39336897600,42014012040,44691126480,47368240920,50045355360,55399584240,58076698680,60753813120]

theorem rejected_84_32844 (b : ℕ) (hb : b ∈ bases_84_32844) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 84 ≤ n ∧ (84+3)^6 ≤ 139^6*(n-84) ∧ 84+2 < σ 0 (n-84) := by
  have cert : ∀ x ∈ bases_84_32844, 32844*5069+84 ≤ x ∧ x % 32844 = 84 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 32844) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,3,4,6,7,12,14,17,21,23,28,34,42,46,51,68,69,84,92,102,119,138,161,204,238,276,322,357,391,476,483,644,714,782,966,1173,1428,1564,1932,2346,2737,4692,5474}
  let T : Finset ℕ := {6,7,12,14,17,21,23,28,34,42,46,51,68,69,84,92,102,119,138,161,204,238,276,322,357,391,476,483,644,714,782,966,1173,1428,1564,1932,2346,2737,4692,5474,8211,10948,16422,32844}
  have bound := paired_divisors (d := 32844) (q := q) (lo := 5474) (hi := 6) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 90 with fixed divisor 39330. -/
def bases_90_39330 : List ℕ := [2805762960,5482877400,8159991840,10837106280,13514220720,16191335160,18868449600,21545564040,24222678480,29576907360,32254021800,34931136240,37608250680,40285365120,42962479560,45639594000,48316708440,50993822880,53670937320,56348051760,59025166200,4223058840,6900173280,9577287720,12254402160,14931516600,17608631040,20285745480,22962859920,25639974360,28317088800,30994203240,33671317680,36348432120,39025546560,41702661000,44379775440,47056889880,49734004320,52411118760,55088233200,57765347640,60442462080,2963240280,5640354720,8317469160,10994583600,13671698040,16348812480,19025926920,21703041360,24380155800,27057270240,29734384680,32411499120,35088613560,40442842440,43119956880,45797071320,48474185760,51151300200,53828414640,56505529080,59182643520,1703421720,4380536160,7057650600,9734765040,15088993920,17766108360,20443222800,23120337240,25797451680,28474566120,31151680560,33828795000,36505909440,39183023880,41860138320,44537252760,47214367200,49891481640,52568596080,55245710520,57922824960,60599939400,2175853680,4852968120,7530082560,10207197000,12884311440,15561425880,18238540320,20915654760,23592769200,26269883640,28946998080,31624112520,34301226960,36978341400,39655455840,42332570280,47686799160,50363913600,53041028040,55718142480,58395256920,61072371360]

theorem rejected_90_39330 (b : ℕ) (hb : b ∈ bases_90_39330) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 90 ≤ n ∧ (90+3)^6 ≤ 139^6*(n-90) ∧ 90+2 < σ 0 (n-90) := by
  have cert : ∀ x ∈ bases_90_39330, 39330*43311+90 ≤ x ∧ x % 39330 = 90 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 39330) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,3,5,6,9,10,15,18,19,23,30,38,45,46,57,69,90,95,114,115,138,171,190,207,230,285,342,345,414,437,570,690,855,874,1035,1311,1710,2070,2185,2622,3933,4370,6555,7866,13110,19665}
  let T : Finset ℕ := {2,3,5,6,9,10,15,18,19,23,30,38,45,46,57,69,90,95,114,115,138,171,190,207,230,285,342,345,414,437,570,690,855,874,1035,1311,1710,2070,2185,2622,3933,4370,6555,7866,13110,19665,39330}
  have bound := paired_divisors (d := 39330) (q := q) (lo := 19665) (hi := 2) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 40 with fixed divisor 21160. -/
def bases_40_21160 : List ℕ := [1513151640,40973652720,29917087200,18860521680,20957456520,58321022760,40401761400,29345195880,7232064840,37732935240,15619804200,55080305280,57177240120,37161043920,26104478400,15047912880,3991347360,12379086720,14476021560,51839587800,31823391600,22863760920,11807195400,750629880,51267696480,11235304080,48598870320,50695805160,19623043440,59083544520,48026979000,25913847960,39067348320,7994586600,58511653200,47455087680,55842827040,22673130480,13713499800,4753869120,32585913360]

theorem rejected_40_21160 (b : ℕ) (hb : b ∈ bases_40_21160) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 40 ≤ n ∧ (40+3)^6 ≤ 139^6*(n-40) ∧ 40+2 < σ 0 (n-40) := by
  have cert : ∀ x ∈ bases_40_21160, 21160*35474+40 ≤ x ∧ x % 21160 = 40 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 21160) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,4,5,8,10,20,23,40,46,92,115,184,230,460,529,920,1058,2116,2645,4232,5290}
  let T : Finset ℕ := {4,5,8,10,20,23,40,46,92,115,184,230,460,529,920,1058,2116,2645,4232,5290,10580,21160}
  have bound := paired_divisors (d := 21160) (q := q) (lo := 5290) (hi := 4) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 42 with fixed divisor 22218. -/
def bases_42_22218 : List ℕ := [10824854040,50285355120,39228789600,28172224080,30269158920,6059093040,49713463800,38656898280,16543767240,47044637640,24931506600,2818375560,4915310400,46472746320,35416180800,24359615280,13303049760,21690789120,23787723960,61151290200,41135094000,32175463320,21118897800,10062332280,60579398880,20547006480,57910572720,60007507560,28934745840,6821614800,57338681400,35225550360,48379050720,17306289000,6249723480,56766790080,3580897320,31984832880,23025202200,14065571520,41897615760]

theorem rejected_42_22218 (b : ℕ) (hb : b ∈ bases_42_22218) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 42 ≤ n ∧ (42+3)^6 ≤ 139^6*(n-42) ∧ 42+2 < σ 0 (n-42) := by
  have cert : ∀ x ∈ bases_42_22218, 22218*126851+42 ≤ x ∧ x % 22218 = 42 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 22218) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,3,6,7,14,21,23,42,46,69,138,161,322,483,529,966,1058,1587,3174,3703,7406,11109}
  let T : Finset ℕ := {2,3,6,7,14,21,23,42,46,69,138,161,322,483,529,966,1058,1587,3174,3703,7406,11109,22218}
  have bound := paired_divisors (d := 22218) (q := q) (lo := 11109) (hi := 2) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 21 with fixed divisor 11109. -/
def bases_21_11109 : List ℕ := [36199243080,14086112040,3029546520,53546613120,55643547960,31433482080,2457655200,41918156280,10845394560,50305895640,28192764600,30289699440,10273503240,60790569840,38677438800,47065178160,49162113000,24952047120,4935850920,57549852360,46493286840,35436721320,45921395520,21711329640,23808264480,54309134880,32196003840,21139438320,12179807640,42680678040,20567547000,28955286360,57359221920,48399591240,39439960560,5698372680]

theorem rejected_21_11109 (b : ℕ) (hb : b ∈ bases_21_11109) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 21 ≤ n ∧ (21+3)^6 ≤ 139^6*(n-21) ∧ 21+2 < σ 0 (n-21) := by
  have cert : ∀ x ∈ bases_21_11109, 11109*221231+21 ≤ x ∧ x % 11109 = 21 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 11109) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,3,7,21,23,69,161,483,529,1587,3703,11109}
  let T : Finset ℕ := {1,3,7,21,23,69,161,483,529,1587,3703,11109}
  have bound := paired_divisors (d := 11109) (q := q) (lo := 11109) (hi := 1) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 14 with fixed divisor 7406. -/
def bases_14_7406 : List ℕ := [3608284680,43068785760,20955654720,23052589560,60416155800,31440328920,39828068280,17714937240,57175438320,59272373160,39256176960,28199611440,14474219760,16571154600,53934720840,33918524640,24958893960,13902328440,13330437120,50694003360,52790938200,21718176480,50122112040,41162481360,10089719640,49550220720,24768263520,6849002160,34681046400]

theorem rejected_14_7406 (b : ℕ) (hb : b ∈ bases_14_7406) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 14 ≤ n ∧ (14+3)^6 ≤ 139^6*(n-14) ∧ 14+2 < σ 0 (n-14) := by
  have cert : ∀ x ∈ bases_14_7406, 7406*487211+14 ≤ x ∧ x % 7406 = 14 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 7406) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,7,14,23,46,161,322,529}
  let T : Finset ℕ := {14,23,46,161,322,529,1058,3703,7406}
  have bound := paired_divisors (d := 7406) (q := q) (lo := 529) (hi := 14) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 16 with fixed divisor 4232. -/
def bases_16_4232 : List ℕ := [12919987080,52380488160,30267357120,32364291960,8154226080,51808596840,18638900280,49139770680,27026639640,4913508600,7010443440,26454748320,15398182800,23785922160,25882857000,1672791120,43230227040,12157465320,1100899800,22642139520,60005705760,529008480,8916747840,37320683400,19401422040,58861923120,5676030360,25120335240,16160704560]

theorem rejected_16_4232 (b : ℕ) (hb : b ∈ bases_16_4232) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 16 ≤ n ∧ (16+3)^6 ≤ 139^6*(n-16) ∧ 16+2 < σ 0 (n-16) := by
  have cert : ∀ x ∈ bases_16_4232, 4232*125002+16 ≤ x ∧ x % 4232 = 16 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 4232) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,4,8,23,46,92,184,529,1058}
  let T : Finset ℕ := {4,8,23,46,92,184,529,1058,2116,4232}
  have bound := paired_divisors (d := 4232) (q := q) (lo := 1058) (hi := 4) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 60 with fixed divisor 31740. -/
def bases_60_31740 : List ℕ := [33056543520,10943412480,50403913560,52500848400,28290782520,60888587760,7702695000,47163196080,25050065040,27146999880,7130803680,57647870280,43922478600,46019413440,21809347560,1793151360,54407152800,43350587280,42778695960,18568630080,20665564920,51166435320,17996738760,9037108080,39537978480,17424847440,54216522360,36297261000,2555673120]

theorem rejected_60_31740 (b : ℕ) (hb : b ∈ bases_60_31740) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 60 ≤ n ∧ (60+3)^6 ≤ 139^6*(n-60) ∧ 60+2 < σ 0 (n-60) := by
  have cert : ∀ x ∈ bases_60_31740, 31740*56495+60 ≤ x ∧ x % 31740 = 60 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 31740) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,3,4,5,6,10,12,15,20,23,30,46,60,69,92,115,138,230,276,345,460,529,690,1058,1380,1587,2116,2645,3174,5290,6348}
  let T : Finset ℕ := {5,6,10,12,15,20,23,30,46,60,69,92,115,138,230,276,345,460,529,690,1058,1380,1587,2116,2645,3174,5290,6348,7935,10580,15870,31740}
  have bound := paired_divisors (d := 31740) (q := q) (lo := 6348) (hi := 5) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 7 with fixed divisor 3703. -/
def bases_7_3703 : List ℕ := [32590958400,10477827360,60994893960,27825197400,9905936040,60423002640,7237109880,24584479920,6665218560,57182285160,46125719640,35069154120,21343762440,53941567680,42885002160,31828436640,42313110840,18103044960,50700850200,28587719160,56991654720,39072393360,28015827840,16959262320,25347001680,53750937240,35831675880]

theorem rejected_7_3703 (b : ℕ) (hb : b ∈ bases_7_3703) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 7 ≤ n ∧ (7+3)^6 ≤ 139^6*(n-7) ∧ 7+2 < σ 0 (n-7) := by
  have cert : ∀ x ∈ bases_7_3703, 3703*1799951+7 ≤ x ∧ x % 3703 = 7 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 3703) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,7,23,161,529}
  let T : Finset ℕ := {7,23,161,529,3703}
  have bound := paired_divisors (d := 3703) (q := q) (lo := 529) (hi := 7) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 30 with fixed divisor 15870. -/
def bases_30_15870 : List ℕ := [16528271760,55988772840,44932207320,11762510760,55416881520,44360316000,52748055360,8521793280,52176164040,41119598520,30063033000,19006467480,5281075800,37878881040,26822315520,15765750000,26250424200,2040358320,34638163560,12525032520,40928968080,23009706720,11953141200,896575680,9284315040,37688250600,19768989240]

theorem rejected_30_15870 (b : ℕ) (hb : b ∈ bases_30_15870) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 30 ≤ n ∧ (30+3)^6 ≤ 139^6*(n-30) ∧ 30+2 < σ 0 (n-30) := by
  have cert : ∀ x ∈ bases_30_15870, 15870*56495+30 ≤ x ∧ x % 15870 = 30 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 15870) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,3,5,6,10,15,23,30,46,69,115,138,230,345,529,690}
  let T : Finset ℕ := {23,30,46,69,115,138,230,345,529,690,1058,1587,2645,3174,5290,7935,15870}
  have bound := paired_divisors (d := 15870) (q := q) (lo := 690) (hi := 23) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 36 with fixed divisor 19044. -/
def bases_36_19044 : List ℕ := [44463378960,11293682400,2334051720,21778356600,50182292160,19109530440,36456900480,38553835320,18537639120,7481073600,57998140200,57426248880,54757422720,43700857200,29975465520,32072400360,999638640,7290443160,20443943520,50944813920,39888248400,37219422240,4049725680,56663727120,13962508560]

theorem rejected_36_19044 (b : ℕ) (hb : b ∈ bases_36_19044) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 36 ≤ n ∧ (36+3)^6 ≤ 139^6*(n-36) ∧ 36+2 < σ 0 (n-36) := by
  have cert : ∀ x ∈ bases_36_19044, 19044*52491+36 ≤ x ∧ x % 19044 = 36 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 19044) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,3,4,6,9,12,18,23,36,46,69,92,138,207,276,414,529,828,1058}
  let T : Finset ℕ := {18,23,36,46,69,92,138,207,276,414,529,828,1058,1587,2116,3174,4761,6348,9522,19044}
  have bound := paired_divisors (d := 19044) (q := q) (lo := 1058) (hi := 18) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 15 with fixed divisor 7935. -/
def bases_15_7935 : List ℕ := [8264135880,36668071440,27708440760,3498374880,47152745640,13983049080,22370788440,43912028160,10742331600,19130070960,21227005800,58590572040,38574375840,58018680720,17986288320,55349854560,4260896640,54777963240,32664832200,1020179160,29424114720,20464484040,11504853360]

theorem rejected_15_7935 (b : ℕ) (hb : b ∈ bases_15_7935) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 15 ≤ n ∧ (15+3)^6 ≤ 139^6*(n-15) ∧ 15+2 < σ 0 (n-15) := by
  have cert : ∀ x ∈ bases_15_7935, 7935*128567+15 ≤ x ∧ x % 7935 = 15 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 7935) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,3,5,15,23,69,115,345,529}
  let T : Finset ℕ := {15,23,69,115,345,529,1587,2645,7935}
  have bound := paired_divisors (d := 7935) (q := q) (lo := 529) (hi := 15) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 17 with fixed divisor 170867. -/
def bases_17_170867 : List ℕ := [20816555760]

theorem rejected_17_170867 (b : ℕ) (hb : b ∈ bases_17_170867) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 17 ≤ n ∧ (17+3)^6 ≤ 139^6*(n-17) ∧ 17+2 < σ 0 (n-17) := by
  have cert : ∀ x ∈ bases_17_170867, 170867*121829+17 ≤ x ∧ x % 170867 = 17 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 170867) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,17,19,23,323,391,437,529,7429,8993}
  let T : Finset ℕ := {19,23,323,391,437,529,7429,8993,10051,170867}
  have bound := paired_divisors (d := 170867) (q := q) (lo := 8993) (hi := 19) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- Representatives newly removed at shift 34 with fixed divisor 341734. -/
def bases_34_341734 : List ℕ := [41633111520]

theorem rejected_34_341734 (b : ℕ) (hb : b ∈ bases_34_341734) (u : ℕ) :
    let n := 61573632120*u+b
    24 < n ∧ 34 ≤ n ∧ (34+3)^6 ≤ 139^6*(n-34) ∧ 34+2 < σ 0 (n-34) := by
  have cert : ∀ x ∈ bases_34_341734, 341734*121829+34 ≤ x ∧ x % 341734 = 34 := by decide +kernel
  obtain ⟨hl, hm⟩ := cert b hb
  apply exclude_factor (by decide : 0 < 341734) (by decide) (by decide) hl hm (by decide) (by decide) _ u
  intro q hq
  let S : Finset ℕ := {1,2,17,19,23,34,38,46,323,391,437,529,646,782,874,1058,7429,8993,10051}
  let T : Finset ℕ := {34,38,46,323,391,437,529,646,782,874,1058,7429,8993,10051,14858,17986,20102,170867,341734}
  have bound := paired_divisors (d := 341734) (q := q) (lo := 10051) (hi := 34) S T
    (by decide) (by omega) (by decide) (by decide) (by omega)
  exact lt_of_lt_of_le (by decide) bound

/-- A shared divisor between the unscaled and scaled lists would force q ∣ d. -/
theorem double_divisors_of_not_dvd {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hnot : ¬ q ∣ d) (S : Finset ℕ) (hs : ∀ x ∈ S, x ∣ d) :
    S.card + S.card ≤ σ 0 (d*q) := by
  let e : ℕ ↪ ℕ := ⟨fun x => x*q, fun _ _ h => Nat.eq_of_mul_eq_mul_right hq h⟩
  have hdis : Disjoint S (S.map e) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'
    exact hnot (dvd_trans (dvd_mul_left q y) (hs _ hx))
  have hu : S ∪ S.map e ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hd hq).ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact dvd_trans (hs _ h) (dvd_mul_right d q)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
      exact mul_dvd_mul (hs _ hy) (dvd_refl q)
  simpa only [Finset.card_union_of_disjoint hdis, Finset.card_map, sigma_zero_apply]
    using Finset.card_le_card hu

theorem strengthened_128648520 (u : ℕ) :
    let n := 61573632120*u+128648520
    24 < n ∧ 90 ≤ n ∧ (90+3)^6 ≤ 139^6*(n-90) ∧ 90+2 < σ 0 (n-90) := by
  let q := 1565564*u+3271
  have hq : 0 < q := by dsimp [q]; omega
  have hnot : ¬ q ∣ 39330 := by
    cases u with
    | zero => decide
    | succ u =>
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 39330) h
      dsimp [q] at this
      omega
  have he : 61573632120*u+128648520-90 = 39330*q := by dsimp [q]; omega
  let S : Finset ℕ := {1,2,3,5,6,9,10,15,18,19,23,30,38,45,46,57,69,90,95,114,115,138,171,190,207,230,285,342,345,414,437,570,690,855,874,1035,1311,1710,2070,2185,2622,3933,4370,6555,7866,13110,19665,39330}
  have bound := double_divisors_of_not_dvd (by decide : 0 < 39330) hq hnot S (by decide)
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact le_trans (by decide : (90+3 : ℕ)^6 ≤ 139^6*(128648520-90))
      (Nat.mul_le_mul_left _ (by omega))
  · rw [he]
    exact lt_of_lt_of_le (by decide) bound

theorem strengthened_13333320 (u : ℕ) :
    let n := 61573632120*u+13333320
    24 < n ∧ 13 ≤ n ∧ (13+3)^6 ≤ 139^6*(n-13) ∧ 13+2 < σ 0 (n-13) := by
  let q := 10838520*u+2347
  have hq : 0 < q := by dsimp [q]; omega
  have hnot : ¬ q ∣ 5681 := by
    cases u with
    | zero => decide
    | succ u =>
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 5681) h
      dsimp [q] at this
      omega
  have he : 61573632120*u+13333320-13 = 5681*q := by dsimp [q]; omega
  let S : Finset ℕ := {1,13,19,23,247,299,437,5681}
  have bound := double_divisors_of_not_dvd (by decide : 0 < 5681) hq hnot S (by decide)
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact le_trans (by decide : (13+3 : ℕ)^6 ≤ 139^6*(13333320-13))
      (Nat.mul_le_mul_left _ (by omega))
  · rw [he]
    exact lt_of_lt_of_le (by decide) bound

theorem strengthened_143062920 (u : ℕ) :
    let n := 61573632120*u+143062920
    24 < n ∧ 45 ≤ n ∧ (45+3)^6 ≤ 139^6*(n-45) ∧ 45+2 < σ 0 (n-45) := by
  let q := 3131128*u+7275
  have hq : 0 < q := by dsimp [q]; omega
  have hnot : ¬ q ∣ 19665 := by
    cases u with
    | zero => decide
    | succ u =>
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 19665) h
      dsimp [q] at this
      omega
  have he : 61573632120*u+143062920-45 = 19665*q := by dsimp [q]; omega
  let S : Finset ℕ := {1,3,5,9,15,19,23,45,57,69,95,115,171,207,285,345,437,855,1035,1311,2185,3933,6555,19665}
  have bound := double_divisors_of_not_dvd (by decide : 0 < 19665) hq hnot S (by decide)
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact le_trans (by decide : (45+3 : ℕ)^6 ≤ 139^6*(143062920-45))
      (Nat.mul_le_mul_left _ (by omega))
  · rw [he]
    exact lt_of_lt_of_le (by decide) bound

theorem strengthened_159639480 (u : ℕ) :
    let n := 61573632120*u+159639480
    24 < n ∧ 45 ≤ n ∧ (45+3)^6 ≤ 139^6*(n-45) ∧ 45+2 < σ 0 (n-45) := by
  let q := 3499496*u+9073
  have hq : 0 < q := by dsimp [q]; omega
  have hnot : ¬ q ∣ 17595 := by
    cases u with
    | zero => decide
    | succ u =>
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 17595) h
      dsimp [q] at this
      omega
  have he : 61573632120*u+159639480-45 = 17595*q := by dsimp [q]; omega
  let S : Finset ℕ := {1,3,5,9,15,17,23,45,51,69,85,115,153,207,255,345,391,765,1035,1173,1955,3519,5865,17595}
  have bound := double_divisors_of_not_dvd (by decide : 0 < 17595) hq hnot S (by decide)
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact le_trans (by decide : (45+3 : ℕ)^6 ≤ 139^6*(159639480-45))
      (Nat.mul_le_mul_left _ (by omega))
  · rw [he]
    exact lt_of_lt_of_le (by decide) bound

theorem strengthened_286125840 (u : ℕ) :
    let n := 61573632120*u+286125840
    24 < n ∧ 90 ≤ n ∧ (90+3)^6 ≤ 139^6*(n-90) ∧ 90+2 < σ 0 (n-90) := by
  let q := 1565564*u+7275
  have hq : 0 < q := by dsimp [q]; omega
  have hnot : ¬ q ∣ 39330 := by
    cases u with
    | zero => decide
    | succ u =>
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 39330) h
      dsimp [q] at this
      omega
  have he : 61573632120*u+286125840-90 = 39330*q := by dsimp [q]; omega
  let S : Finset ℕ := {1,2,3,5,6,9,10,15,18,19,23,30,38,45,46,57,69,90,95,114,115,138,171,190,207,230,285,342,345,414,437,570,690,855,874,1035,1311,1710,2070,2185,2622,3933,4370,6555,7866,13110,19665,39330}
  have bound := double_divisors_of_not_dvd (by decide : 0 < 39330) hq hnot S (by decide)
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact le_trans (by decide : (90+3 : ℕ)^6 ≤ 139^6*(286125840-90))
      (Nat.mul_le_mul_left _ (by omega))
  · rw [he]
    exact lt_of_lt_of_le (by decide) bound

#print axioms double_divisors_of_not_dvd
#print axioms strengthened_286125840
/-- A shift-one witness for the initial term, and a shift-68 witness for the tail. -/
theorem two_shift_21692590920 (u : ℕ) :
    let n := 61573632120*u+21692590920
    ∃ k ∈ ({1,68} : Finset ℕ), 24 < n ∧ 0 < k ∧ k ≤ n ∧
      (k+3)^6 ≤ 139^6*(n-k) ∧ k+2 < σ 0 (n-k) := by
  cases u with
  | zero =>
    refine ⟨1, by decide, by decide, by decide, by decide, by decide, ?_⟩
    change 3 < σ 0 (85597*253427)
    let S : Finset ℕ := {1,85597}
    have bound := double_divisors_of_not_dvd (by decide : 0 < 85597)
      (by decide : 0 < 253427) (by decide) S (by decide)
    exact lt_of_lt_of_le (by decide) bound
  | succ v =>
    refine ⟨68, by decide, ?_⟩
    let q := 90090*(v+1)+31739
    have hq : 0 < q := by dsimp [q]; omega
    have hnot : ¬ q ∣ 683468 := by
      intro h
      have hle := Nat.le_of_dvd (by decide : 0 < 683468) h
      dsimp [q] at hle
      have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide
    let S : Finset ℕ := {1,2,4,17,19,23,34,38,46,68,76,92,323,391,437,529,646,782,874,1058,1292,1564,1748,2116,7429,8993,10051,14858,17986,20102,29716,35972,40204,170867,341734,683468}
    have bound := double_divisors_of_not_dvd (by decide : 0 < 683468) hq hnot S (by decide)
    have hf : 61573632120*(v+1)+21692590920-68 = 683468*q := by dsimp [q]; omega
    refine ⟨by omega, by decide, by omega, ?_, ?_⟩
    · exact le_trans (by decide : (68+3 : ℕ)^6 ≤ 139^6*(21692590920-68))
        (Nat.mul_le_mul_left _ (by omega))
    · rw [hf]
      exact lt_of_lt_of_le (by decide) bound

#print axioms two_shift_21692590920
end ShortShiftBatch
end Coverage
end Erdos647Certificate
