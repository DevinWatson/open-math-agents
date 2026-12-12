import OMAReductions.R_oeis_a082991_R1_H1_R1

/-! Proof of `oeis-a082991.R1.H1.R1.H1`: a bounded orbit is ultimately periodic.

The even-indexed terms `u n (2 * k)` all lie in `{0, ..., B}`, so two of them coincide, say
`u n (2 * x) = u n (2 * y)` with `x < y`. The step from index `k` to `k + 1` depends only on the
parity of `k` and on `u n k`, and the shift `2 * (y - x)` is even, so by induction
`u n (k + 2 * (y - x)) = u n k` for every `k ≥ 2 * x`. -/

namespace OMA.A082991BoundedPeriodic

open OMA.S_oeis_a082991

theorem u_succ (n k : ℕ) :
    u n (k + 1) =
      if k % 2 = 0 then ArithmeticFunction.sigma 1 (u n k) else Nat.totient (u n k) := rfl

theorem shift (n x y : ℕ) (hxy : x < y) (h : u n (2 * x) = u n (2 * y)) :
    ∀ d : ℕ, u n (2 * x + d + 2 * (y - x)) = u n (2 * x + d) := by
  intro d
  induction d with
  | zero =>
    have e : 2 * x + 0 + 2 * (y - x) = 2 * y := by omega
    have e' : 2 * x + 0 = 2 * x := by omega
    calc u n (2 * x + 0 + 2 * (y - x)) = u n (2 * y) := congrArg (u n) e
      _ = u n (2 * x) := h.symm
      _ = u n (2 * x + 0) := congrArg (u n) e'.symm
  | succ d ih =>
    have e : 2 * x + (d + 1) + 2 * (y - x) = (2 * x + d + 2 * (y - x)) + 1 := by omega
    have e' : 2 * x + (d + 1) = (2 * x + d) + 1 := by omega
    have par : (2 * x + d + 2 * (y - x)) % 2 = (2 * x + d) % 2 := by omega
    calc u n (2 * x + (d + 1) + 2 * (y - x))
        = u n ((2 * x + d + 2 * (y - x)) + 1) := congrArg (u n) e
      _ = (if (2 * x + d + 2 * (y - x)) % 2 = 0
            then ArithmeticFunction.sigma 1 (u n (2 * x + d + 2 * (y - x)))
            else Nat.totient (u n (2 * x + d + 2 * (y - x)))) := u_succ n _
      _ = (if (2 * x + d) % 2 = 0
            then ArithmeticFunction.sigma 1 (u n (2 * x + d))
            else Nat.totient (u n (2 * x + d))) := by rw [par, ih]
      _ = u n ((2 * x + d) + 1) := (u_succ n _).symm
      _ = u n (2 * x + (d + 1)) := congrArg (u n) e'.symm

theorem periodic (n x y : ℕ) (hxy : x < y) (h : u n (2 * x) = u n (2 * y)) :
    IsUltimatePeriod n (2 * (y - x)) := by
  unfold IsUltimatePeriod
  refine ⟨by omega, 2 * x, ?_⟩
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact shift n x y hxy h d

theorem bounded_periodic (n : ℕ) (hbound : ∃ B : ℕ, ∀ k : ℕ, u n k ≤ B) :
    ∃ p : ℕ, IsUltimatePeriod n p := by
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨u n (2 * k), Nat.lt_succ_of_le (hB (2 * k))⟩ : Fin (B + 1)))
  have hval : u n (2 * x) = u n (2 * y) := congrArg Fin.val hxy
  rcases Nat.lt_trichotomy x y with hlt | heq | hgt
  · exact ⟨2 * (y - x), periodic n x y hlt hval⟩
  · exact absurd heq hne
  · exact ⟨2 * (x - y), periodic n y x hgt hval.symm⟩

end OMA.A082991BoundedPeriodic

theorem OMA.solution : OMA.R_oeis_a082991_R1_H1_R1.H1 :=
  OMA.A082991BoundedPeriodic.bounded_periodic
