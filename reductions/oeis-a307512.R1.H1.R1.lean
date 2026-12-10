import OMAReductions.R_oeis_a307512_R1

/-!
# Reduction oeis-a307512.R1.H1.R1 of step oeis-a307512.R1.H1

Write `M(n) = {k : 2^n < k ∧ 2^(k-1) ≡ 1 [MOD (2^n - 1) * k]}`.

* `H1` (structural): every prime `p > 2^n` with `n ∣ p - 1` lies in `M(n)`. Indeed
  `2^n - 1 ∣ 2^(p-1) - 1` because `n ∣ p - 1`, `p ∣ 2^(p-1) - 1` by Fermat (`p` is odd), and
  `p` is coprime to `2^n - 1` because `0 < 2^n - 1 < p`.
* `H2` (open core): for odd `n ≥ 3`, every composite member `k` of `M(n)` lies above some prime
  `p > 2^n` with `n ∣ p - 1`, i.e. no base-2 pseudoprime of this special kind comes before the
  first prime of the progression `1 mod n` beyond `2^n`.

Together: the least element of `M(n)` is at least `2^n + 1 ≥ 2`, and if it were composite the
prime given by `H2` would be a smaller element of `M(n)` by `H1`.
-/

namespace OMA.R_oeis_a307512_R1_H1_R1

/-- Every prime `p > 2^n` with `n ∣ p - 1` belongs to the set of A307512. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → 2 ^ n < p → n ∣ p - 1 →
    2 ^ (p - 1) ≡ 1 [MOD (2 ^ n - 1) * p]

/-- Open core: below every composite member there is a prime `p > 2^n` with `n ∣ p - 1`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → Odd n → 2 ^ n < k → ¬ k.Prime →
    2 ^ (k - 1) ≡ 1 [MOD (2 ^ n - 1) * k] →
    ∃ p : ℕ, p.Prime ∧ 2 ^ n < p ∧ p < k ∧ n ∣ p - 1

theorem main : H1 → H2 → OMA.R_oeis_a307512_R1.H1 := by
  intro h1 h2 n k hn ho hk
  have hk1 : 2 ^ n < k ∧ 2 ^ (k - 1) ≡ 1 [MOD (2 ^ n - 1) * k] := hk.1
  by_contra hnp
  obtain ⟨p, hp, hpn, hpk, hdvd⟩ := h2 n k hn ho hk1.1 hnp hk1.2
  have hmem : p ∈ {k : ℕ | 2 ^ n < k ∧ 2 ^ (k - 1) ≡ 1 [MOD (2 ^ n - 1) * k]} :=
    ⟨hpn, h1 n p (by omega) hp hpn hdvd⟩
  have hle : k ≤ p := hk.2 hmem
  omega

end OMA.R_oeis_a307512_R1_H1_R1
