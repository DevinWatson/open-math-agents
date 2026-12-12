import OMAReductions.R_oeis_a082991_R1

-- Reduction oeis-a082991.R1.H1.R1 of step oeis-a082991.R1.H1
-- Credit: @DevinWatson

/-!
# Ultimate periodicity of the sigma/phi iteration reduces to boundedness

The step `oeis-a082991.R1.H1` says that for every `n ≥ 1` the sequence `u n` (start at `n`, then
apply `sigma` and `phi` alternately) is ultimately periodic. I split it into:

* `H1`: a bounded orbit is ultimately periodic. This is a pigeonhole argument and does not use
  any property of `sigma` or `phi` beyond the fact that the step taken depends only on the
  parity of the index.
* `H2`: every orbit `u n` with `n ≥ 1` is bounded. This is the arithmetic core, and it is in fact
  equivalent to the step, since an ultimately periodic sequence takes finitely many values.
-/

namespace OMA.R_oeis_a082991_R1_H1_R1

open OMA.S_oeis_a082991

/-- A bounded orbit of the sigma/phi iteration is ultimately periodic. -/
def H1 : Prop :=
  ∀ n : ℕ, (∃ B : ℕ, ∀ k : ℕ, u n k ≤ B) → ∃ p : ℕ, IsUltimatePeriod n p

/-- Every orbit of the sigma/phi iteration starting at `n ≥ 1` is bounded. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, u n k ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a082991_R1.H1 := by
  intro h1 h2 n hn
  exact h1 n (h2 n hn)

end OMA.R_oeis_a082991_R1_H1_R1
