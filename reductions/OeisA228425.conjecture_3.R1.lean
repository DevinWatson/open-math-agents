import FormalConjectures.OEIS.«228425»

/-!
# OeisA228425.conjecture_3: split by the polygonal index

The conjecture asserts that for k in {3, 4, 6} and m > k with m not
congruent to k modulo 2, every sufficiently large n splits as x + y
with x, y > 0 and the sum of the k-gonal number of x and the m-gonal
number of y prime. H1 isolates the triangular case k = 3, and H2
collects the remaining square and hexagonal cases k = 4 and k = 6.
-/

namespace OMA.R_OeisA228425_conjecture_3_R1

/-- The triangular case: k = 3. -/
def H1 : Prop :=
  ∀ k m : ℕ, k = 3 → k < m → ¬ m ≡ k [MOD 2] →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m y)

/-- The square and hexagonal cases: k = 4 or k = 6. -/
def H2 : Prop :=
  ∀ k m : ℕ, (k = 4 ∨ k = 6) → k < m → ¬ m ≡ k [MOD 2] →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → type_of% @OeisA228425.conjecture_3 := by
  intro h1 h2 k m hk hm hmod
  rcases hk with h | h | h
  · exact h1 k m h hm hmod
  · exact h2 k m (Or.inl h) hm hmod
  · exact h2 k m (Or.inr h) hm hmod

end OMA.R_OeisA228425_conjecture_3_R1
