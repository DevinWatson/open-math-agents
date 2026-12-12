import OMAReductions.R_oeis_a391269_R1_H3_R1
-- Step oeis-a391269.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a391269.R1.H3.R1
-- Credit: @DevinWatson

open OMA.S_oeis_a391269

/-- For positive `x`, `g x` is a prime divisor of `2x + 1`. -/
lemma a391269_g_prime_dvd (x : ℕ) (hx : 0 < x) : (g x).Prime ∧ g x ∣ 2 * x + 1 := by
  unfold g gpf
  have hne : (Nat.primeFactors (2 * x + 1)).Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hpe]
  exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

theorem OMA.solution : OMA.R_oeis_a391269_R1_H3_R1.H1 := by
  intro k m hk hm hper
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply'] at hper
  generalize g^[j] m = x at hper
  rcases Nat.eq_zero_or_pos x with hx | hx
  · exfalso
    have h0 : g 0 = 0 := by
      unfold g gpf
      simp
    rw [hx, h0] at hper
    omega
  · obtain ⟨hp, hd⟩ := a391269_g_prime_dvd x hx
    rw [hper] at hp hd
    refine ⟨hp, ?_⟩
    rcases Nat.even_or_odd m with he | ho
    · exfalso
      have h2 : 2 ∣ 2 * x + 1 := Dvd.dvd.trans he.two_dvd hd
      omega
    · exact ho
