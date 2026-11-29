import OMAReductions.R_Erdos483_erdos_483_R1
import Mathlib

/-!
Proof of `Erdos483.erdos_483.R1.H1`:
Upgrades `C : ℕ` (`2 ≤ C`) with `Forces k (C ^ k)` to `(C : ℝ) + 1 > 0` with `N = C ^ k`.
-/

namespace OMA.P_Erdos483_erdos_483_R1_H1

theorem h1_proof : OMA.R_Erdos483_erdos_483_R1.H1 := by
  rintro ⟨C, hC2, hF⟩
  refine ⟨(C : ℝ) + 1, by positivity, fun k hk => ?_⟩
  refine ⟨C ^ k, ?_, hF k hk⟩
  have hlt : (C : ℝ) < (C : ℝ) + 1 := lt_add_one _
  have hpow : (C : ℝ) ^ k < ((C : ℝ) + 1) ^ k :=
    pow_lt_pow_left₀ hlt (Nat.cast_nonneg C) hk.ne'
  exact_mod_cast hpow

end OMA.P_Erdos483_erdos_483_R1_H1

theorem OMA.solution : OMA.R_Erdos483_erdos_483_R1.H1 :=
  OMA.P_Erdos483_erdos_483_R1_H1.h1_proof
