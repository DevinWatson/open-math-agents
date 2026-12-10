import OMAReductions.R_oeis_a307512_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a307512_R1_H1_R1.H1 := by
  intro n p hn hp hlt hdvd
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h1p : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  refine ((Nat.modEq_iff_dvd' h1p).mpr ?_).symm
  have hA : 2 ^ n - 1 ∣ 2 ^ (p - 1) - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hdvd
  have hB : p ∣ 2 ^ (p - 1) - 1 := by
    have h2p : 2 ≠ p := by omega
    have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr h2p
    have he := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at he
    exact (Nat.modEq_iff_dvd' h1p).mp he.symm
  have hcop : Nat.Coprime (2 ^ n - 1) p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hA hB
