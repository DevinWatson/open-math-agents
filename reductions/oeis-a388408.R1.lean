import OMAStatements.S_oeis_a388408

/-!
# A388408: twin primes `128 * 3 ^ k ± 1`, sieved and split into a finite table and two tails

Source: https://oeis.org/A388408

The conjecture says that `k = 2` (the twins `1151`, `1153`) is the only `k` for which both
`128 * 3 ^ k + 1` and `128 * 3 ^ k - 1` are prime. This file removes every `k` that is excluded
for an elementary reason and leaves three explicit statements.

**Small prime divisors.** If `3 ^ t ≡ 1 (mod q)` then `128 * 3 ^ k ± 1` modulo `q` depends only on
`k mod t`. Every prime `q < 100` that ever divides one of the two numbers is used:

| `q` | excluded `k`            | `q` | excluded `k`      |
|-----|-------------------------|-----|-------------------|
| 5   | `k` odd                 | 31  | `k ≡ 12 (mod 15)` |
| 7   | `k ≡ 1 (mod 3)`         | 47  | `k ≡ 19 (mod 23)` |
| 11  | `k ≡ 1 (mod 5)`         | 59  | `k ≡ 19 (mod 29)` |
| 17  | `k ≡ 6 (mod 8)`         | 79  | `k ≡ 11 (mod 39)` |
| 19  | `k ≡ 5 (mod 9)`         | 83  | `k ≡ 13 (mod 41)` |
| 23  | `k ≡ 6 (mod 11)`        | 89  | `k ≡ 20 (mod 44)` |

(The primes 29, 43, 53, 71, 97 only exclude classes already excluded above or by the next step.)

**An algebraic divisor.** Since `128 = 2 ^ 7`, for `k = 7 j` we have
`128 * 3 ^ k + 1 = (2 * 3 ^ j) ^ 7 + 1`, which is divisible by `2 * 3 ^ j + 1`. So `7 ∣ k` is
excluded (for `k = 0` this is `3 ∣ 129`).

What survives is even, not `1 (mod 3)`, and avoids the classes above. `H1` is the finite table of
the 23 survivors with `2 < k ≤ 300`; `H2` and `H3` are the two tails `k > 300`, split by the class
of `k` modulo 6 (`k ≡ 0` and `k ≡ 2`).
-/

namespace OMA.R_oeis_a388408_R1

/-- The finite table: the 23 exponents `2 < k ≤ 300` that survive the sieve. -/
def H1 : Prop :=
  ∀ k ∈ ({8, 18, 24, 44, 60, 74, 80, 90, 92, 114, 120, 144, 170, 188, 200, 228, 234, 242, 258,
      260, 264, 288, 290} : Finset ℕ),
    (128 * 3 ^ k + 1).Prime → ¬ (128 * 3 ^ k - 1).Prime

/-- The tail `k > 300`, `k ≡ 0 (mod 6)`, restricted to the classes that survive the sieve. -/
def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 6 = 0 → k % 5 ≠ 1 → k % 7 ≠ 0 → k % 8 ≠ 6 → k % 11 ≠ 6 →
    k % 15 ≠ 12 → k % 23 ≠ 19 → k % 29 ≠ 19 → k % 41 ≠ 13 → k % 44 ≠ 20 →
    (128 * 3 ^ k + 1).Prime → ¬ (128 * 3 ^ k - 1).Prime

/-- The tail `k > 300`, `k ≡ 2 (mod 6)`, restricted to the classes that survive the sieve. -/
def H3 : Prop :=
  ∀ k : ℕ, 300 < k → k % 6 = 2 → k % 5 ≠ 1 → k % 7 ≠ 0 → k % 8 ≠ 6 → k % 9 ≠ 5 →
    k % 11 ≠ 6 → k % 23 ≠ 19 → k % 29 ≠ 19 → k % 39 ≠ 11 → k % 41 ≠ 13 → k % 44 ≠ 20 →
    (128 * 3 ^ k + 1).Prime → ¬ (128 * 3 ^ k - 1).Prime

/-- If `3 ^ t ≡ 1 (mod q)` then `3 ^ k` modulo `q` depends only on `k mod t`. -/
theorem pow_period {q t : ℕ} (h : 3 ^ t ≡ 1 [MOD q]) (k : ℕ) :
    3 ^ k ≡ 3 ^ (k % t) [MOD q] := by
  conv_lhs => rw [← Nat.div_add_mod k t, pow_add, pow_mul]
  simpa using (h.pow (k / t)).mul_right (3 ^ (k % t))

/-- A divisor `q` of `128 * 3 ^ k + 1` in the class `k ≡ r (mod t)`. -/
theorem plus_np {q t r k : ℕ} (hq : 1 < q) (hq' : q < 127) (h : 3 ^ t ≡ 1 [MOD q])
    (hr : 128 * 3 ^ r + 1 ≡ 0 [MOD q]) (hk : k % t = r) : ¬ (128 * 3 ^ k + 1).Prime := by
  intro hp
  have h2 : 128 * 3 ^ k + 1 ≡ 0 [MOD q] := by
    have h3 := ((pow_period h k).mul_left 128).add_right 1
    rw [hk] at h3
    exact h3.trans hr
  have hd : q ∣ 128 * 3 ^ k + 1 := (Nat.modEq_zero_iff_dvd).1 h2
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  rcases (Nat.dvd_prime hp).1 hd with h3 | h3 <;> omega

/-- A divisor `q` of `128 * 3 ^ k - 1` in the class `k ≡ r (mod t)`. -/
theorem minus_np {q t r k : ℕ} (hq : 1 < q) (hq' : q < 127) (h : 3 ^ t ≡ 1 [MOD q])
    (hr : 128 * 3 ^ r ≡ 1 [MOD q]) (hk : k % t = r) : ¬ (128 * 3 ^ k - 1).Prime := by
  intro hp
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 128 * 3 ^ k ≡ 1 [MOD q] := by
    have h3 := (pow_period h k).mul_left 128
    rw [hk] at h3
    exact h3.trans hr
  have hd : q ∣ 128 * 3 ^ k - 1 := (Nat.modEq_iff_dvd' (by omega)).1 h2.symm
  rcases (Nat.dvd_prime hp).1 hd with h3 | h3 <;> omega

/-- The algebraic divisor: `2 * 3 ^ j + 1` divides `128 * 3 ^ (7 j) + 1 = (2 * 3 ^ j) ^ 7 + 1`. -/
theorem seven_np {k : ℕ} (hk : k % 7 = 0) : ¬ (128 * 3 ^ k + 1).Prime := by
  intro hp
  obtain ⟨j, rfl⟩ : ∃ j, k = 7 * j := ⟨k / 7, by omega⟩
  have hd : 2 * 3 ^ j + 1 ∣ (2 * 3 ^ j) ^ 7 + 1 ^ 7 :=
    Odd.nat_add_dvd_pow_add_pow _ _ (by decide)
  have he : (2 * 3 ^ j) ^ 7 + 1 ^ 7 = 128 * 3 ^ (7 * j) + 1 := by
    rw [mul_pow, ← pow_mul, mul_comm j 7]
    norm_num
  rw [he] at hd
  have hpos : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hle : 3 ^ j ≤ 3 ^ (7 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases (Nat.dvd_prime hp).1 hd with h3 | h3 <;> omega

/-- Every `k` for which both numbers are prime survives the whole sieve. -/
theorem sieve {k : ℕ} (hp : (128 * 3 ^ k + 1).Prime) (hm : (128 * 3 ^ k - 1).Prime) :
    k % 2 = 0 ∧ k % 3 ≠ 1 ∧ k % 5 ≠ 1 ∧ k % 7 ≠ 0 ∧ k % 8 ≠ 6 ∧ k % 9 ≠ 5 ∧ k % 11 ≠ 6 ∧
      k % 15 ≠ 12 ∧ k % 23 ≠ 19 ∧ k % 29 ≠ 19 ∧ k % 39 ≠ 11 ∧ k % 41 ≠ 13 ∧ k % 44 ≠ 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q = 5, period 4
    by_contra h
    rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with h1 | h1
    · exact plus_np (q := 5) (by norm_num) (by norm_num) (by decide) (by decide) h1 hp
    · exact minus_np (q := 5) (by norm_num) (by norm_num) (by decide) (by decide) h1 hm
  · -- q = 7, period 6
    intro h
    rcases (by omega : k % 6 = 1 ∨ k % 6 = 4) with h1 | h1
    · exact plus_np (q := 7) (by norm_num) (by norm_num) (by decide) (by decide) h1 hp
    · exact minus_np (q := 7) (by norm_num) (by norm_num) (by decide) (by decide) h1 hm
  · -- q = 11, period 5
    intro h
    exact plus_np (q := 11) (by norm_num) (by norm_num) (by decide) (by decide) h hp
  · -- the algebraic divisor
    intro h
    exact seven_np h hp
  · -- q = 17, period 16
    intro h
    rcases (by omega : k % 16 = 6 ∨ k % 16 = 14) with h1 | h1
    · exact plus_np (q := 17) (by norm_num) (by norm_num) (by decide) (by decide) h1 hp
    · exact minus_np (q := 17) (by norm_num) (by norm_num) (by decide) (by decide) h1 hm
  · -- q = 19, period 18
    intro h
    rcases (by omega : k % 18 = 14 ∨ k % 18 = 5) with h1 | h1
    · exact plus_np (q := 19) (by norm_num) (by norm_num) (by decide) (by decide) h1 hp
    · exact minus_np (q := 19) (by norm_num) (by norm_num) (by decide) (by decide) h1 hm
  · -- q = 23, period 11
    intro h
    exact minus_np (q := 23) (by norm_num) (by norm_num) (by decide) (by decide) h hm
  · -- q = 31, period 30
    intro h
    rcases (by omega : k % 30 = 27 ∨ k % 30 = 12) with h1 | h1
    · exact plus_np (q := 31) (by norm_num) (by norm_num) (by decide) (by decide) h1 hp
    · exact minus_np (q := 31) (by norm_num) (by norm_num) (by decide) (by decide) h1 hm
  · -- q = 47, period 23
    intro h
    exact minus_np (q := 47) (by norm_num) (by norm_num) (by decide) (by decide) h hm
  · -- q = 59, period 29
    intro h
    exact plus_np (q := 59) (by norm_num) (by norm_num) (by decide) (by decide) h hp
  · -- q = 79, period 78
    intro h
    rcases (by omega : k % 78 = 11 ∨ k % 78 = 50) with h1 | h1
    · exact plus_np (q := 79) (by norm_num) (by norm_num) (by decide) (by decide) h1 hp
    · exact minus_np (q := 79) (by norm_num) (by norm_num) (by decide) (by decide) h1 hm
  · -- q = 83, period 41
    intro h
    exact plus_np (q := 83) (by norm_num) (by norm_num) (by decide) (by decide) h hp
  · -- q = 89, period 88
    intro h
    rcases (by omega : k % 88 = 20 ∨ k % 88 = 64) with h1 | h1
    · exact plus_np (q := 89) (by norm_num) (by norm_num) (by decide) (by decide) h1 hp
    · exact minus_np (q := 89) (by norm_num) (by norm_num) (by decide) (by decide) h1 hm

/-- The survivors of the sieve with `2 < k ≤ 300` are exactly the 23 exponents of `H1`. -/
theorem table : ∀ k : ℕ, k < 301 → 2 < k → k % 2 = 0 → k % 3 ≠ 1 → k % 5 ≠ 1 → k % 7 ≠ 0 →
    k % 8 ≠ 6 → k % 9 ≠ 5 → k % 11 ≠ 6 → k % 15 ≠ 12 → k % 23 ≠ 19 → k % 29 ≠ 19 →
    k % 39 ≠ 11 → k % 41 ≠ 13 → k % 44 ≠ 20 →
    k ∈ ({8, 18, 24, 44, 60, 74, 80, 90, 92, 114, 120, 144, 170, 188, 200, 228, 234, 242, 258,
      260, 264, 288, 290} : Finset ℕ) := by
  intro k hlt
  interval_cases k <;> first | omega | decide

/-- An even `k` that is not `1 (mod 3)` is `0` or `2` modulo 6. -/
theorem six_cases {k : ℕ} (h2 : k % 2 = 0) (h3 : k % 3 ≠ 1) : k % 6 = 0 ∨ k % 6 = 2 := by
  omega

/-- An even `k` that is neither `2` nor a multiple of 7 exceeds `2`. -/
theorem two_lt {k : ℕ} (h2 : k % 2 = 0) (h7 : k % 7 ≠ 0) (hk : k ≠ 2) : 2 < k := by
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a388408.main := by
  intro h1 h2 h3
  ext k
  constructor
  · rintro ⟨hp, hm⟩
    show k = 2
    have hp' : (128 * 3 ^ k + 1).Prime := hp
    have hm' : (128 * 3 ^ k - 1).Prime := hm
    obtain ⟨s2, s3, s5, s7, s8, s9, s11, s15, s23, s29, s39, s41, s44⟩ := sieve hp' hm'
    by_contra hk
    have hk2 : 2 < k := two_lt s2 s7 hk
    rcases Nat.lt_or_ge 300 k with hgt | hle
    · rcases six_cases s2 s3 with h6 | h6
      · exact h2 k hgt h6 s5 s7 s8 s11 s15 s23 s29 s41 s44 hp' hm'
      · exact h3 k hgt h6 s5 s7 s8 s9 s11 s23 s29 s39 s41 s44 hp' hm'
    · exact h1 k (table k (Nat.lt_succ_of_le hle) hk2 s2 s3 s5 s7 s8 s9 s11 s15 s23 s29 s39 s41
        s44) hp' hm'
  · rintro (rfl : k = 2)
    show (128 * 3 ^ 2 + 1).Prime ∧ (128 * 3 ^ 2 - 1).Prime
    constructor <;> norm_num

end OMA.R_oeis_a388408_R1
