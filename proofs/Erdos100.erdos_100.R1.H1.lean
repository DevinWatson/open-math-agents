import OMAReductions.R_Erdos100_erdos_100_R1
import Mathlib

/-!
Proof of `Erdos100.erdos_100.R1.H1`:
Lifts an explicit witness pair `p, q ∈ A` with `n < K * dist p q` to
`Metric.diam (A : Set ℝ²) > (1 / K) * n` using `Metric.dist_le_diam_of_mem`
and `Set.Finite.isBounded`.
-/

namespace OMA.P_Erdos100_erdos_100_R1_H1

open Set Metric Filter Real
open scoped EuclideanGeometry

theorem h1_proof : OMA.R_Erdos100_erdos_100_R1.H1 := by
  rintro ⟨K, N, hK1, hwit⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hKpos, ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun n hn A hcard hsep => ?_⟩
  obtain ⟨p, hp, q, hq, hlt⟩ := hwit n hn A hcard hsep
  have hdiam : dist p q ≤ Metric.diam (A : Set ℝ²) :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have hKdiam : (n : ℝ) < (K : ℝ) * Metric.diam (A : Set ℝ²) :=
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hdiam hKpos.le)
  calc
    (K : ℝ)⁻¹ * (n : ℝ) < (K : ℝ)⁻¹ * ((K : ℝ) * Metric.diam (A : Set ℝ²)) :=
      mul_lt_mul_of_pos_left hKdiam (inv_pos.mpr hKpos)
    _ = Metric.diam (A : Set ℝ²) := by field_simp

end OMA.P_Erdos100_erdos_100_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_R1.H1 :=
  OMA.P_Erdos100_erdos_100_R1_H1.h1_proof
