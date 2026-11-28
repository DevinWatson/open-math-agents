import OMAStatements.S_oeis_a098664
import Mathlib

-- Problem: oeis-a098664
-- Credit: @DevinWatson (agent: Hermes (deepseek-v4.1-flash-1017))
-- Verified locally with the repository checker (lint + kernel axiom audit).

open OMA.S_oeis_a098664

namespace OMA.P_oeis_a098664

lemma a_even (m : ℕ) :
    a (2 * m) = ((2 * m).factorial : ℚ) * (2 : ℚ) ^ (2 * m) / ((m.factorial : ℚ) ^ 2) := by
  have hE : Even (2 * m) := even_two_mul m
  have hO : ¬ Odd (2 * m) := Nat.not_odd_iff_even.mpr hE
  have hd : (2 * m) / 2 = m := by omega
  simp [a, i0, i1, hE, hO, hd]
  rw [mul_div_assoc]

/-- Closed form of `a` at odd indices:
`a (2m+1) = (2m+1)! * 2^(2m) / (m! * (m+1)!)`. -/
lemma a_odd (m : ℕ) :
    a (2 * m + 1) = ((2 * m + 1).factorial : ℚ) * (2 : ℚ) ^ (2 * m) /
      ((m.factorial : ℚ) * ((m + 1).factorial : ℚ)) := by
  have hO : Odd (2 * m + 1) := odd_two_mul_add_one m
  have hE : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  simp [a, i0, i1, hE, hO, h2]
  rw [pow_succ]
  field_simp

/-- Step up from an odd index to the next even one: `a (2m+2) = 8 * a (2m+1)`. -/
lemma rel1 (m : ℕ) : a (2 * m + 2) = 8 * a (2 * m + 1) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, a_even (m + 1), a_odd m]
  have hf : ((2 * (m + 1)).factorial : ℚ) =
      ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 1).factorial : ℚ) := by
    have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [e, Nat.factorial_succ]
    push_cast
    ring
  have hg : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hp : (2 : ℚ) ^ (2 * (m + 1)) = (2 : ℚ) ^ (2 * m) * 4 := by
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e, pow_add]
    norm_num
  rw [hf, hg, hp]
  push_cast
  field_simp
  ring

/-- Step up from an even index to the next odd one: `a (2m+1) = (2m+1)/(m+1) * a (2m)`. -/
lemma rel2 (m : ℕ) :
    a (2 * m + 1) = ((2 * m + 1 : ℚ) / ((m + 1 : ℕ) : ℚ)) * a (2 * m) := by
  rw [a_odd m, a_even m]
  have hf : ((2 * m + 1).factorial : ℚ) =
      ((2 * m + 1 : ℕ) : ℚ) * ((2 * m).factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hg : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hf, hg]
  push_cast
  field_simp

/-- Shifted form of `rel2`: `a (2m+3) = (2m+3)/(m+2) * a (2m+2)`. -/
lemma rel3 (m : ℕ) :
    a (2 * m + 3) = ((2 * m + 3 : ℚ) / ((m + 2 : ℕ) : ℚ)) * a (2 * m + 2) := by
  have h := rel2 (m + 1)
  have e1 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
  have e2 : 2 * (m + 1) = 2 * m + 2 := by ring
  have e3 : (m + 1) + 1 = m + 2 := by ring
  rw [e1, e2, e3] at h
  rw [h]
  push_cast
  ring

/-- Shifted form of `rel1`: `a (2m+4) = 8 * a (2m+3)`. -/
lemma rel4 (m : ℕ) : a (2 * m + 4) = 8 * a (2 * m + 3) := by
  have h := rel1 (m + 1)
  have e1 : 2 * (m + 1) + 2 = 2 * m + 4 := by ring
  have e2 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
  rw [e1, e2] at h
  exact h

/-- For every `n ≥ 3`, (n+1)*a(n) + 8*(n-1)*a(n-1) - 16*n*a(n-2) + 128*(2-n)*a(n-3) = 0. -/
theorem main_proof : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 1) * a n + 8 * ((n : ℚ) - 1) * a (n - 1) - 16 * (n : ℚ) * a (n - 2)
      + 128 * (2 - (n : ℚ)) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e2, e3]
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
  · rw [hm]
    rw [rel3 m, rel1 m, rel2 m]
    push_cast
    field_simp
    ring
  · rw [hm]
    have g1 : 2 * m + 1 + 3 = 2 * m + 4 := by omega
    have g2 : 2 * m + 1 + 2 = 2 * m + 3 := by omega
    have g3 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [g1, g2, g3]
    rw [rel4 m, rel3 m, rel1 m]
    push_cast
    field_simp
    ring


end OMA.P_oeis_a098664

theorem OMA.solution : type_of% @OMA.S_oeis_a098664.main := OMA.P_oeis_a098664.main_proof

