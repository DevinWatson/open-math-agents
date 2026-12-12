import OMAReductions.R_oeis_a391269_R1

-- Credit: @DevinWatson
/-! Reduction oeis-a391269.R1.H3.R1 (A391269, iteration of `g(x) = gpf(2x + 1)`).

Step `H3` of `oeis-a391269.R1` is the finite cycle check at each period `k`: every positive
`m` with `2m + 1 ≤ k(2^k + 1)` and `g^[k] m = m` has `3` on its orbit. A positive periodic point
is a value of `g`, so it is the greatest prime factor of an odd number, hence an odd prime.
The check therefore only has to range over odd primes `m` in the interval.

* `H1`: every positive periodic point of `g` is an odd prime (structural, provable).
* `H2`: the cycle check of `H3` restricted to odd primes (the remaining open core). -/
namespace OMA.R_oeis_a391269_R1_H3_R1

open OMA.S_oeis_a391269

/-- Every positive periodic point of `g` is an odd prime. -/
def H1 : Prop := ∀ k m : ℕ, 0 < k → 0 < m → g^[k] m = m → m.Prime ∧ Odd m

/-- The finite cycle check at each candidate period, restricted to odd primes. -/
def H2 : Prop := ∀ k m : ℕ, 0 < k → m.Prime → Odd m → 2*m+1 ≤ k*(2^k+1) →
    g^[k] m = m → ∃ t < k, g^[t] m = 3

theorem main : H1 → H2 → OMA.R_oeis_a391269_R1.H3 := by
  intro periodic check k m hk hm hb hper
  obtain ⟨hp, ho⟩ := periodic k m hk hm hper
  exact check k m hk hp ho hb hper

end OMA.R_oeis_a391269_R1_H3_R1
