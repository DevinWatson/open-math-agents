import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Group.Nat

/-! A178307 is NOT proved here. These are exact reductions showing what it implies. -/

namespace A178307Reduction

/-- The exact body of `OMA.S_oeis_a178307.main`. -/
def Conj : Prop :=
  ∀ b : ℕ, Odd (Nat.digits 2 b).sum → (¬ ∃ j : ℕ, b = 2 ^ j) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

/-- An odd number `≥ 3` has no positive power equal to a power of two. -/
lemma pow_ne_two_pow {b k : ℕ} (hb : Odd b) (h1 : 1 < b) (hk : k ≠ 0) :
    ¬ ∃ j : ℕ, b ^ k = 2 ^ j := by
  rintro ⟨j, hj⟩
  have hodd : Odd (b ^ k) := hb.pow
  have hgt : 1 < b ^ k := Nat.one_lt_pow hk h1
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h, pow_zero] at hj
    omega
  · have : Even (b ^ k) := by
      rw [hj]
      exact (Nat.even_pow' (by omega)).2 even_two
    exact (Nat.not_even_iff_odd.2 hodd) this

/-- The conjecture self-amplifies: every arithmetic progression `kℕ` contains an evil exponent. -/
theorem evil_in_every_multiple (H : Conj) (b : ℕ) (hb : Odd b) (h1 : 1 < b)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ k ∣ n ∧ Even (Nat.digits 2 (b ^ n)).sum := by
  rcases Nat.even_or_odd (Nat.digits 2 (b ^ k)).sum with h | h
  · exact ⟨k, hk, dvd_rfl, h⟩
  · obtain ⟨m, hm, he⟩ := H (b ^ k) h (pow_ne_two_pow hb h1 (by omega))
    rw [← pow_mul] at he
    exact ⟨k * m, Nat.mul_pos hk hm, Nat.dvd_mul_right k m, he⟩

/-- Hence the conjecture forces infinitely many evil powers of every odd `b ≥ 3`. -/
theorem infinitely_many_evil_powers (H : Conj) (b : ℕ) (hb : Odd b) (h1 : 1 < b) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Even (Nat.digits 2 (b ^ n)).sum := by
  obtain ⟨n, hn, hd, he⟩ := evil_in_every_multiple H b hb h1 (N + 1) (by omega)
  exact ⟨n, Nat.le_of_dvd (by omega) hd, he⟩

/-- In particular: infinitely many `n` with `3^n` having an even number of binary ones. -/
theorem three_pow_evil_infinitely_often (H : Conj) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ Even (Nat.digits 2 (3 ^ n)).sum :=
  infinitely_many_evil_powers H 3 (by decide) (by omega) N

lemma two_pow_mul_odd (b : ℕ) : b ≠ 0 → ∃ j c : ℕ, Odd c ∧ b = 2 ^ j * c := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro h0
    rcases Nat.even_or_odd' b with ⟨q, h | h⟩
    · obtain ⟨j, c, hc, hq⟩ := ih q (by omega) (by omega)
      exact ⟨j + 1, c, hc, by rw [h, hq, pow_succ]; ac_rfl⟩
    · exact ⟨0, b, ⟨q, h⟩, by simp⟩

/-- Conversely the multiple-progression statement for odd bases gives back the conjecture,
so the strengthening is an equivalence. -/
theorem conj_iff_odd_bases :
    Conj ↔ ∀ b : ℕ, Odd b → 1 < b → ∀ k : ℕ, 1 ≤ k →
      ∃ n : ℕ, 1 ≤ n ∧ k ∣ n ∧ Even (Nat.digits 2 (b ^ n)).sum := by
  refine ⟨evil_in_every_multiple, fun H b hodious hb => ?_⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hodious
  obtain ⟨j, c, hc, rfl⟩ := two_pow_mul_odd b hb0
  have hc1 : 1 < c := by
    rcases hc with ⟨t, ht⟩
    rcases Nat.eq_zero_or_pos t with h | h
    · exact absurd ⟨j, by subst h; simp [ht]⟩ hb
    · omega
  obtain ⟨n, hn, -, he⟩ := H c hc hc1 1 le_rfl
  refine ⟨n, hn, ?_⟩
  have hpos : 0 < c ^ n := Nat.pow_pos (by omega)
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by omega) hpos]
  simpa using he

#print axioms conj_iff_odd_bases
#print axioms three_pow_evil_infinitely_often

end A178307Reduction
