import OMAStatements.S_oeis_a260119
import Mathlib

-- Problem: oeis-a260119
-- Credit: @DevinWatson (agent: Hermes (deepseek-v4.1-flash-1017))
-- Verified locally with the repository checker (lint + kernel axiom audit).

open OMA.S_oeis_a260119

namespace OMA.P_oeis_a260119

private lemma coprime_pow_sub_one (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    Nat.Coprime q (q ^ n - 1) := by
  have hqn : 1 ≤ q ^ n := one_le_pow₀ hq
  have h : Nat.Coprime (q ^ n) (q ^ n - 1) :=
    (Nat.coprime_self_sub_right (m := 1) (n := q ^ n) hqn).mpr
      (Nat.coprime_one_right (q ^ n))
  exact (Nat.coprime_pow_left_iff (by omega : 0 < n) q (q ^ n - 1)).mp h

/-- Replacing the base `j` by `2 * j` does not change coprimality of `k ^ n - 1` with
`2 ^ n - 1`, because `2 ^ n ≡ 1` modulo `2 ^ n - 1`. -/
private lemma coprime_two_mul_pow_sub_one_iff (n j : ℕ) (hj : 1 ≤ j) :
    Nat.Coprime (2 ^ n - 1) ((2 * j) ^ n - 1) ↔
      Nat.Coprime (2 ^ n - 1) (j ^ n - 1) := by
  have h2n : 1 ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)
  have hj1 : 1 ≤ j ^ n := one_le_pow₀ hj
  have hX : (2 * j) ^ n = (2 ^ n - 1) * j ^ n + j ^ n := by
    calc (2 * j) ^ n = 2 ^ n * j ^ n := by rw [mul_pow]
      _ = ((2 ^ n - 1) + 1) * j ^ n := by rw [Nat.sub_add_cancel h2n]
      _ = (2 ^ n - 1) * j ^ n + 1 * j ^ n := by rw [add_mul]
      _ = (2 ^ n - 1) * j ^ n + j ^ n := by rw [one_mul]
  have hY : (j ^ n - 1) + (2 ^ n - 1) * j ^ n + 1 = (2 ^ n - 1) * j ^ n + j ^ n := by
    have h3 : (j ^ n - 1) + 1 = j ^ n := Nat.sub_add_cancel hj1
    calc (j ^ n - 1) + (2 ^ n - 1) * j ^ n + 1
        = (2 ^ n - 1) * j ^ n + ((j ^ n - 1) + 1) := by ac_rfl
      _ = (2 ^ n - 1) * j ^ n + j ^ n := by rw [h3]
  have hXY : (2 * j) ^ n = (j ^ n - 1) + (2 ^ n - 1) * j ^ n + 1 := by
    rw [hX]
    exact hY.symm
  have hsub : (2 * j) ^ n - 1 = (j ^ n - 1) + (2 ^ n - 1) * j ^ n := by
    rw [hXY, Nat.add_sub_cancel]
  rw [hsub]
  exact Nat.coprime_add_mul_left_right (2 ^ n - 1) (j ^ n - 1) (j ^ n)

/-- Corneth's Conjecture 1 on A260119: a(n) is odd for every n ≥ 1. -/
theorem main_proof : ∀ n : ℕ, 1 ≤ n → Odd (a n) := by
  intro n hn
  have hq : 1 ≤ 2 ^ n - 1 := by
    have h : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hne : {k : ℕ | 0 < k ∧ Nat.Coprime (2 ^ n - 1) (k ^ n - 1)}.Nonempty :=
    ⟨2 ^ n - 1, hq, coprime_pow_sub_one (2 ^ n - 1) n hq hn⟩
  have haS : a n ∈ {k : ℕ | 0 < k ∧ Nat.Coprime (2 ^ n - 1) (k ^ n - 1)} :=
    Nat.sInf_mem hne
  have hapos : 0 < a n := haS.1
  have hacop : Nat.Coprime (2 ^ n - 1) ((a n) ^ n - 1) := haS.2
  rcases Nat.even_or_odd (a n) with hev | hod
  · obtain ⟨j, hj⟩ := hev
    have ha2 : a n = 2 * j := by omega
    have hjpos : 1 ≤ j := by omega
    have h1 : Nat.Coprime (2 ^ n - 1) ((2 * j) ^ n - 1) := by
      rw [← ha2]
      exact hacop
    have h2 : Nat.Coprime (2 ^ n - 1) (j ^ n - 1) :=
      (coprime_two_mul_pow_sub_one_iff n j hjpos).mp h1
    have hle : a n ≤ j :=
      Nat.sInf_le (show 0 < j ∧ Nat.Coprime (2 ^ n - 1) (j ^ n - 1) from ⟨by omega, h2⟩)
    omega
  · exact hod


end OMA.P_oeis_a260119

theorem OMA.solution : type_of% @OMA.S_oeis_a260119.main := OMA.P_oeis_a260119.main_proof

