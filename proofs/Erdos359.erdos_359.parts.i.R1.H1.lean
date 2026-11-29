import OMAReductions.R_Erdos359_erdos_359_parts_i_R1
import Mathlib

/-!
Proof of `Erdos359.erdos_359.parts.i.R1.H1`:
Uses strict monotonicity of `A` from `IsGoodFor A 1` to squeeze `A k / k ≥ A (2 ^ m) / (2 * 2 ^ m)`
for `m = Nat.log 2 k`, lifting dyadic lower bounds `M * 2 ^ m ≤ A (2 ^ m)` to `A k / k → ∞`.
-/

namespace OMA.P_Erdos359_erdos_359_parts_i_R1_H1

open Filter

theorem h1_proof : OMA.R_Erdos359_erdos_359_parts_i_R1.H1 := by
  intro hcore A hA
  have hmono : Monotone A := hA.2.1.monotone
  rw [tendsto_atTop_atTop]
  intro C
  let M : ℕ := 2 * (Nat.ceil (max C 0) + 1)
  have hMC : C ≤ (M : ℝ) / 2 := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have hM : (M : ℝ) = 2 * ((Nat.ceil (max C 0) : ℝ) + 1) := by
      push_cast [M]
      ring
    linarith
  obtain ⟨m0, hm0⟩ := hcore A hA M
  refine ⟨2 ^ m0, fun k hk => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos m0) hk
  set m := Nat.log 2 k
  have hm_ge : m0 ≤ m := Nat.le_log_of_pow_le (by decide) hk
  have hpow_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk_pos.ne'
  have hlt_pow : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℕ) := by exact_mod_cast Nat.two_pow_pos m
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hA_ge : M * 2 ^ m ≤ A k := (hm0 m hm_ge).trans (hmono hpow_le)
  have hA_geR : (M : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤ (A k : ℝ) := by exact_mod_cast hA_ge
  have hk_ltR : (k : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
    have : k ≤ 2 * 2 ^ m := by rw [pow_succ'] at hlt_pow; omega
    exact_mod_cast this
  have hdiv : (M : ℝ) / 2 ≤ (A k : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkR_pos]
    calc
      (M : ℝ) / 2 * (k : ℝ) ≤ (M : ℝ) / 2 * (2 * ((2 ^ m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hk_ltR (by positivity)
      _ = (M : ℝ) * ((2 ^ m : ℕ) : ℝ) := by ring
      _ ≤ (A k : ℝ) := hA_geR
  exact hMC.trans hdiv

end OMA.P_Erdos359_erdos_359_parts_i_R1_H1

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_i_R1.H1 :=
  OMA.P_Erdos359_erdos_359_parts_i_R1_H1.h1_proof
