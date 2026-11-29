import OMAReductions.R_Erdos377_erdos_377_R1
import Mathlib

/-!
Proof of `Erdos377.erdos_377.R1.H1`:
Simplifies `sumInvPrimesNotDvdCentralBinom n` to `∑ p ∈ S, (1 : ℝ) / p`, multiplies by
`P = ∏ p ∈ S, p > 0`, and divides `∑ p ∈ S, (P / p) ≤ K * P` by `P` to get `C = max K 1`.
-/

namespace OMA.P_Erdos377_erdos_377_R1_H1

theorem h1_proof : OMA.R_Erdos377_erdos_377_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨max (K : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
  set S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
  set P := ∏ p ∈ S, p
  have hS_pos : ∀ p ∈ S, 0 < p := fun p hp =>
    (Finset.mem_filter.mp hp).2.1.pos
  have hP_pos : 0 < P := Finset.prod_pos hS_pos
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hsum_eq : Erdos377.sumInvPrimesNotDvdCentralBinom n = ∑ p ∈ S, (1 : ℝ) / p := by
    unfold Erdos377.sumInvPrimesNotDvdCentralBinom
    rw [Finset.sum_filter, Finset.sum_filter]
    have h1 : ∑ p ∈ Finset.Icc 1 n, (if p.Prime then if p ∣ n.centralBinom then (0 : ℝ) else 1 / p else 0) =
        ∑ p ∈ Finset.Icc 2 n, (if p.Prime ∧ ¬ p ∣ n.centralBinom then (1 : ℝ) / p else 0) := by
      rcases n with _ | n
      · simp
      · have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Nat.not_prime_one, if_false, zero_add]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime <;> by_cases hd : p ∣ (n + 1).centralBinom <;> simp [hp, hd]
    exact h1
  rw [hsum_eq]
  have hmul : (P : ℝ) * ∑ p ∈ S, (1 : ℝ) / p = ∑ p ∈ S, ((P / p : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_dvd : p ∣ P := Finset.dvd_prod_of_mem _ hp
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_pos p hp).ne'
    rw [Nat.cast_div hp_dvd hpR]
    field_simp
  have hbound : ∑ p ∈ S, ((P / p : ℕ) : ℝ) ≤ (K : ℝ) * (P : ℝ) := by
    have hnat : (∑ p ∈ S, P / p : ℕ) ≤ K * P := hK n
    exact_mod_cast hnat
  have hdiv : (P : ℝ) * ∑ p ∈ S, (1 : ℝ) / p ≤ (K : ℝ) * (P : ℝ) := hmul ▸ hbound
  have hleK : ∑ p ∈ S, (1 : ℝ) / p ≤ (K : ℝ) := by
    nlinarith
  exact hleK.trans (le_max_left _ _)

end OMA.P_Erdos377_erdos_377_R1_H1

theorem OMA.solution : OMA.R_Erdos377_erdos_377_R1.H1 :=
  OMA.P_Erdos377_erdos_377_R1_H1.h1_proof
