import OMAReductions.R_Erdos383_erdos_383_R1
import Mathlib

/-!
Proof of `Erdos383.erdos_383.R1.H1`:
Resolves `k = 0` via `Nat.le_maxPrimeFac` / `Nat.maxPrimeFac_dvd` on `p ^ 2`, and for `k ≥ 1`
uses `Prime.dvd_finsetProd_iff` to show every prime divisor of `∏ i ∈ Icc 0 k, (p ^ 2 + i)`
is at most `p`, lifting unbounded witnesses to `Set.Infinite`.
-/

namespace OMA.P_Erdos383_erdos_383_R1_H1

private lemma maxPrimeFac_eq_of_bounds {n p : ℕ} (hp : p.Prime) (hpdvd : p ∣ n)
    (hle : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) : Nat.maxPrimeFac n = p := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    obtain ⟨r, hr_gt, hr⟩ := Nat.exists_infinite_primes (p + 1)
    have := hle r hr (dvd_zero r)
    omega
  have h1lt : 1 < n := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hn_pos hpdvd)
  refine le_antisymm ?_ (Nat.le_maxPrimeFac hn_pos.ne' hp hpdvd)
  exact hle _ (Nat.prime_maxPrimeFac_of_one_lt n h1lt) Nat.maxPrimeFac_dvd

theorem h1_proof : OMA.R_Erdos383_erdos_383_R1.H1 := by
  intro hcore k
  rw [Set.infinite_iff_exists_gt]
  intro N
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (N + 1)
    refine ⟨p, ⟨hp, ?_⟩, by omega⟩
    have hprod : ∏ i ∈ Finset.Icc 0 0, (p ^ 2 + i) = p ^ 2 := by simp
    rw [hprod]
    refine maxPrimeFac_eq_of_bounds hp (dvd_pow_self p two_ne_zero) ?_
    intro q hq hqdvd
    exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd))
  · obtain ⟨p, hpN, hp, hsmooth⟩ := hcore k hk (N + 1)
    refine ⟨p, ⟨hp, ?_⟩, by omega⟩
    have hpdvd : p ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) := by
      have h0 := Finset.dvd_prod_of_mem (fun i => p ^ 2 + i) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩)
      rw [add_zero] at h0
      exact dvd_trans (dvd_pow_self p two_ne_zero) h0
    refine maxPrimeFac_eq_of_bounds hp hpdvd ?_
    intro q hq hqdvd
    obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqdvd
    rw [Finset.mem_Icc] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [add_zero] at hqi
      exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqi))
    · exact hsmooth i (Finset.mem_Icc.mpr ⟨hi_pos, hi.2⟩) q hq hqi

end OMA.P_Erdos383_erdos_383_R1_H1

theorem OMA.solution : OMA.R_Erdos383_erdos_383_R1.H1 :=
  OMA.P_Erdos383_erdos_383_R1_H1.h1_proof
