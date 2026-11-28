import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic

/-!
A344146 PARTIAL RESULTS. Nothing here proves or refutes the conjecture.

* `expand_irreducible` : substitution lifting `f(X) ↦ f(X^t)` over GF(2).
* `penta_lift`         : it turns one pentanomial seed into infinitely many degrees.
* `degrees_four`, `degrees_five`, `degrees_seven` : three instances.
* `no_lift_to_prime_pow` : the lifting hypothesis can never produce a prime-power degree
  from a smaller seed.
-/

namespace PentaLift

open Polynomial

/-- One prime step of the lifting: the order of 2 modulo `e * q`. -/
theorem step {e d m q : ℕ} (hd : 0 < d) (hq : q.Prime) (hqe : q ∣ e)
    (hm : 2 ^ d = 1 + e * m) (hqm : ¬ q ∣ m) (hord : orderOf (2 : ZMod e) = d) :
    ∃ m' : ℕ, 2 ^ (d * q) = 1 + (e * q) * m' ∧
      (∀ r : ℕ, r.Prime → r ∣ e → ¬ r ∣ m → ¬ r ∣ m') ∧
      orderOf (2 : ZMod (e * q)) = d * q := by
  have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 hd.ne'
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · subst h
      have : 2 ∣ e * m := Dvd.dvd.mul_right hqe m
      omega
    · exact h
  have he0 : e ≠ 0 := by
    rintro rfl
    have := Nat.one_lt_two_pow hd.ne'
    omega
  set y := 2 ^ d with hy
  set S := ∑ i ∈ Finset.range q, y ^ i with hS
  -- `y = 1 + q * b`
  obtain ⟨c, hc⟩ := hqe
  have hyZ : (y : ℤ) = 1 + (q : ℤ) * ((c : ℤ) * m) := by
    rw [hm, hc]; push_cast; ring
  have hsq : (q : ℤ) ^ 2 ∣ (S : ℤ) - q := by
    have h := odd_sq_dvd_geom_sum₂_sub (R := ℤ) (p := q) 1 ((c : ℤ) * m) hqodd
    simp only [one_pow, mul_one] at h
    rw [← hyZ] at h
    simpa [hS] using h
  obtain ⟨w, hw⟩ := hsq
  set u : ℤ := 1 + q * w with hu
  have hSu : (S : ℤ) = q * u := by rw [hu]; linear_combination hw
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hu0 : 0 ≤ u := by
    have : (0 : ℤ) ≤ q * u := hSu ▸ Int.natCast_nonneg S
    exact nonneg_of_mul_nonneg_right this hq0
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hu0
  have hSv : S = q * v := by
    have : (S : ℤ) = ((q * v : ℕ) : ℤ) := by rw [hSu, hv]; push_cast; ring
    exact_mod_cast this
  have hqv : ¬ q ∣ v := by
    intro h
    have h1 : (q : ℤ) ∣ u := by rw [hv]; exact_mod_cast h
    have h2 : (q : ℤ) ∣ 1 := by
      have := dvd_sub h1 (dvd_mul_right (q : ℤ) w)
      simpa [hu] using this
    have h3 : q ∣ 1 := by exact_mod_cast h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
  have hpow : 2 ^ (d * q) = 1 + (e * q) * (m * v) := by
    have hg : ((y : ℤ) - 1) * (S : ℤ) = (y : ℤ) ^ q - 1 := by
      rw [hS]; push_cast; exact mul_geom_sum (y : ℤ) q
    have hy1 : (y : ℤ) - 1 = e * m := by rw [hm]; push_cast; ring
    have : ((2 ^ (d * q) : ℕ) : ℤ) = ((1 + (e * q) * (m * v) : ℕ) : ℤ) := by
      rw [pow_mul, ← hy]
      rw [hy1, hSv] at hg
      push_cast at hg ⊢
      linear_combination -hg
    exact_mod_cast this
  refine ⟨m * v, hpow, ?_, ?_⟩
  · intro r hr hre hrm hdv
    rcases hr.dvd_mul.mp hdv with h | h
    · exact hrm h
    by_cases hrq : r = q
    · exact hqv (hrq ▸ h)
    -- modulo `r`, `y = 1`, so the geometric sum is `q`
    have hy1 : (y : ZMod r) = 1 := by
      have : (e : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff e r).mpr hre
      rw [hm]; push_cast; rw [this]; ring
    have hSr : (S : ZMod r) = q := by
      rw [hS, Nat.cast_sum]
      simp [Nat.cast_pow, hy1]
    have h0 : (S : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff S r).mpr (hSv ▸ Dvd.dvd.mul_left h q)
    rw [h0] at hSr
    have : r ∣ q := (ZMod.natCast_eq_zero_iff q r).mp hSr.symm
    exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp this)
  · have h1 : (2 : ZMod (e * q)) ^ (d * q) = 1 := by
      have h := congrArg (Nat.cast : ℕ → ZMod (e * q)) hpow
      rw [Nat.cast_add, Nat.cast_mul (e * q), ZMod.natCast_self, zero_mul, add_zero] at h
      simpa using h
    have hdq : orderOf (2 : ZMod (e * q)) ∣ d * q := orderOf_dvd_of_pow_eq_one h1
    have hde : d ∣ orderOf (2 : ZMod (e * q)) := by
      have h := orderOf_map_dvd (ZMod.castHom (dvd_mul_right e q) (ZMod e)).toMonoidHom
        (2 : ZMod (e * q))
      have e2 : (ZMod.castHom (dvd_mul_right e q) (ZMod e)).toMonoidHom (2 : ZMod (e * q))
          = 2 := by
        show ZMod.castHom (dvd_mul_right e q) (ZMod e) 2 = 2
        exact map_ofNat _ 2
      rwa [e2, hord] at h
    obtain ⟨j, hj⟩ := hde
    rw [hj] at hdq ⊢
    have hjq : j ∣ q := (Nat.mul_dvd_mul_iff_left hd).mp hdq
    rcases hq.eq_one_or_self_of_dvd j hjq with h | h
    · exfalso
      rw [h, mul_one] at hj
      have h2 : (2 : ZMod (e * q)) ^ d = 1 := hj ▸ pow_orderOf_eq_one _
      have h3 : ((e * m : ℕ) : ZMod (e * q)) = 0 := by
        have h4 : ((y : ℕ) : ZMod (e * q)) = 1 := by rw [hy]; simpa using h2
        rw [hm, Nat.cast_add, Nat.cast_one] at h4
        exact add_eq_left.mp h4
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact hqm ((Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he0)).mp h3)
    · rw [h]

/-- Irreducibility of a factor of `Φ_e` whose degree is the order of 2 mod `e`. -/
theorem irreducible_of_cyc {e d : ℕ} {f : (ZMod 2)[X]} (hodd : ¬ 2 ∣ e)
    (hf : f ∣ cyclotomic e (ZMod 2)) (hdeg : f.natDegree = d)
    (hord : orderOf (2 : ZMod e) = d) : Irreducible f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nat.Coprime 2 e := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := e) hodd hf ?_
  rw [hdeg, ← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, hord]

/-- Lifting theorem: `f(X^t)` stays irreducible when every prime of `t` divides `e`
but not `(2^d - 1)/e = m`. -/
theorem expand_irreducible (t : ℕ) (ht : 0 < t) :
    ∀ (e d m : ℕ) (f : (ZMod 2)[X]), 0 < d → 2 ^ d = 1 + e * m →
      f ∣ cyclotomic e (ZMod 2) → f.natDegree = d → orderOf (2 : ZMod e) = d →
      (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m) →
      Irreducible (expand (ZMod 2) t f) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro e d m f hd hm hf hdeg hord hP
    have hodd : ¬ 2 ∣ e := by
      intro h
      have h1 : 2 ∣ e * m := h.mul_right m
      have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 hd.ne'
      omega
    by_cases h1 : t = 1
    · subst h1
      rw [expand_one]
      exact irreducible_of_cyc hodd hf hdeg hord
    obtain ⟨q, hq, t', rfl⟩ := Nat.exists_prime_and_dvd h1
    have ht' : 0 < t' := Nat.pos_of_mul_pos_left ht
    obtain ⟨hqe, hqm⟩ := hP q hq (dvd_mul_right _ _)
    obtain ⟨m', hm', hkeep, hord'⟩ := step hd hq hqe hm hqm hord
    have hlt : t' < q * t' := lt_mul_left ht' hq.one_lt
    rw [mul_comm q t', ← expand_expand]
    refine ih t' hlt ht' (e * q) (d * q) m' _ (Nat.mul_pos hd hq.pos) hm' ?_ ?_ hord' ?_
    · have := map_dvd (expand (ZMod 2) q) hf
      rwa [cyclotomic_expand_eq_cyclotomic hq hqe] at this
    · rw [natDegree_expand, hdeg]
    · intro r hr hrt
      obtain ⟨hre, hrm⟩ := hP r hr (Dvd.dvd.mul_left hrt q)
      exact ⟨hre.mul_right q, hkeep r hr hre hrm⟩

/-- A pentanomial seed gives a pentanomial in every degree `d * t` allowed by the lifting. -/
theorem penta_lift {e d m a b c t : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (had : a < d)
    (hm : 2 ^ d = 1 + e * m)
    (hf : (X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2))
    (hord : orderOf (2 : ZMod e) = d) (ht : 0 < t)
    (hP : ∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < d * t ∧
      Irreducible (X ^ (d * t) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine ⟨a * t, b * t, c * t, Nat.mul_pos hc ht, Nat.mul_lt_mul_of_pos_right hcb ht,
    Nat.mul_lt_mul_of_pos_right hba ht, Nat.mul_lt_mul_of_pos_right had ht, ?_⟩
  have hdeg : (X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree = d := by
    compute_degree!
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    all_goals omega
  have h := expand_irreducible t ht e d m _ (by omega) hm hf hdeg hord hP
  have e1 : expand (ZMod 2) t (X ^ d + X ^ a + X ^ b + X ^ c + 1)
      = X ^ (d * t) + X ^ (a * t) + X ^ (b * t) + X ^ (c * t) + 1 := by
    simp only [map_add, map_pow, map_one, expand_X, ← pow_mul, mul_comm t]
  rwa [e1] at h

section Seeds
variable {A : Type*} [CommRing A]

theorem seed5_pow (x : A) (htwo : (2 : A) = 0) (hx : x^5 + x^3 + x^2 + x^1 + 1 = 0) :
    x^(2^5) = x := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0] <;>
      linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1] <;>
      linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^3 + 1 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2] <;>
      linear_combination (x^3 + x^1 + 1) * hx + ((-1) * x^0 + (-1) * x^1 + (-1) * x^2 + (-2) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6) * htwo
  have h4 : x^(2^4) = x^4 + x^3 + x^2 + x^1 + 1 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3] <;>
      linear_combination (x^1) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^4) * htwo
  have h5 : x^(2^5) = x^1 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4] <;>
      linear_combination (x^3 + 1) * hx + ((1) * x^2 + (1) * x^3 + (2) * x^4 + (1) * x^5 + (1) * x^6 + (1) * x^7) * htwo
  simpa using h5

theorem seed7_pow (x : A) (htwo : (2 : A) = 0) (hx : x^7 + x^3 + x^2 + x^1 + 1 = 0) :
    x^(2^7) = x := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0] <;>
      linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1] <;>
      linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^4 + x^3 + x^2 + x^1 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2] <;>
      linear_combination (x^1) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4) * htwo
  have h4 : x^(2^4) = x^6 + x^3 + x^1 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3] <;>
      linear_combination (x^1) * hx + ((-1) * x^1 + (1) * x^4 + (2) * x^5 + (1) * x^6 + (1) * x^7) * htwo
  have h5 : x^(2^5) = x^5 + x^4 + x^2 + 1 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4] <;>
      linear_combination (x^5 + x^1 + 1) * hx + ((-1) * x^0 + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^8 + (1) * x^9) * htwo
  have h6 : x^(2^6) = x^6 + x^5 + x^4 + x^2 + x^1 + 1 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], h5] <;>
      linear_combination (x^3 + x^1) * hx + ((-1) * x^1 + (-1) * x^3 + (1) * x^7 + (1) * x^9) * htwo
  have h7 : x^(2^7) = x^1 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], h6] <;>
      linear_combination (x^5 + x^3 + 1) * hx + ((1) * x^2 + (1) * x^4 + (1) * x^5 + (2) * x^6 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^11) * htwo
  simpa using h7

end Seeds

/-- If `X^(2^d) = X` modulo `f`, `2^d - 1 = p` is prime and `f(1) = 1`, then `f ∣ Φ_p`. -/
theorem dvd_cyc_of {p d : ℕ} (hp : p.Prime) (hpd : 2 ^ d = p + 1) (f : (ZMod 2)[X])
    (h1 : f.eval 1 = 1)
    (hx : (AdjoinRoot.root f) ^ (2 ^ d) = AdjoinRoot.root f)
    (hunit : IsUnit (AdjoinRoot.root f)) : f ∣ cyclotomic p (ZMod 2) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hroot : (AdjoinRoot.root f) ^ p = 1 := by
    rw [hpd, pow_succ] at hx
    exact hunit.mul_right_cancel (by rw [hx, one_mul])
  have hdiv : f ∣ X ^ p - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, AdjoinRoot.mk_X, hroot, sub_self]
  have hcop : IsCoprime f (X - 1) := by
    have hrem := modByMonic_add_div f (X - C (1 : ZMod 2))
    rw [modByMonic_X_sub_C_eq_C_eval, h1, map_one] at hrem
    exact ⟨1, -(f /ₘ (X - 1)), by linear_combination -hrem⟩
  rw [← cyclotomic_prime_mul_X_sub_one] at hdiv
  exact hcop.dvd_of_dvd_mul_right hdiv

theorem two_eq_zero_adjoin (f : (ZMod 2)[X]) : (2 : AdjoinRoot f) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have := congrArg (AdjoinRoot.of f) h
  rwa [map_ofNat, map_zero] at this

theorem order_prime {p d : ℕ} (hd : d.Prime) (h : 2 ^ d = 1 + p * 1)
    (h2 : (2 : ZMod p) ≠ 1) : orderOf (2 : ZMod p) = d := by
  have : Fact d.Prime := ⟨hd⟩
  refine orderOf_eq_prime ?_ h2
  have := congrArg (Nat.cast : ℕ → ZMod p) h
  simpa using this

/-- Degrees `4 * 5^k` (seed `Φ_5`). -/
theorem degrees_four (k : ℕ) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 4 * 5 ^ k ∧
      Irreducible (X ^ (4 * 5 ^ k) + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) := by
  have h5 : Nat.Prime 5 := by norm_num
  refine penta_lift (e := 5) (m := 3) (a := 3) (b := 2) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (pow_pos (by norm_num) k) ?_
  · have : Fact (Nat.Prime 5) := ⟨h5⟩
    rw [cyclotomic_prime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    exact dvd_of_eq (by ring)
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun n hn h0 => ?_⟩
    interval_cases n <;> decide
  · intro q hq hqt
    have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq h5).mp (hq.dvd_of_dvd_pow hqt)
    subst this
    norm_num

/-- Degrees `5 * 31^k`. -/
theorem degrees_five (k : ℕ) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 5 * 31 ^ k ∧
      Irreducible (X ^ (5 * 31 ^ k) + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) := by
  have hp : Nat.Prime 31 := by norm_num
  refine penta_lift (e := 31) (m := 1) (a := 3) (b := 2) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (pow_pos (by norm_num) k) ?_
  · set f : (ZMod 2)[X] := X ^ 5 + X ^ 3 + X ^ 2 + X ^ 1 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 5 + (AdjoinRoot.root f) ^ 3 + (AdjoinRoot.root f) ^ 2
        + (AdjoinRoot.root f) ^ 1 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    refine dvd_cyc_of hp (d := 5) (by norm_num) f ?_ (seed5_pow _ h2 hr) ?_
    · rw [hf]; simp only [eval_add, eval_pow, eval_X, eval_one]; decide
    · refine IsUnit.of_mul_eq_one
        ((AdjoinRoot.root f) ^ 4 + (AdjoinRoot.root f) ^ 2 + (AdjoinRoot.root f) ^ 1 + 1) ?_
      linear_combination hr - h2
  · exact order_prime (by norm_num) (by norm_num) (by decide)
  · intro q hq hqt
    have : q = 31 := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqt)
    subst this
    norm_num

/-- Degrees `7 * 127^k`. -/
theorem degrees_seven (k : ℕ) :
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < 7 * 127 ^ k ∧
      Irreducible (X ^ (7 * 127 ^ k) + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) := by
  have hp : Nat.Prime 127 := by norm_num
  refine penta_lift (e := 127) (m := 1) (a := 3) (b := 2) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (pow_pos (by norm_num) k) ?_
  · set f : (ZMod 2)[X] := X ^ 7 + X ^ 3 + X ^ 2 + X ^ 1 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 7 + (AdjoinRoot.root f) ^ 3 + (AdjoinRoot.root f) ^ 2
        + (AdjoinRoot.root f) ^ 1 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    refine dvd_cyc_of hp (d := 7) (by norm_num) f ?_ (seed7_pow _ h2 hr) ?_
    · rw [hf]; simp only [eval_add, eval_pow, eval_X, eval_one]; decide
    · refine IsUnit.of_mul_eq_one
        ((AdjoinRoot.root f) ^ 6 + (AdjoinRoot.root f) ^ 2 + (AdjoinRoot.root f) ^ 1 + 1) ?_
      linear_combination hr - h2
  · exact order_prime (by norm_num) (by norm_num) (by decide)
  · intro q hq hqt
    have : q = 127 := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqt)
    subst this
    norm_num

/-- OBSTRUCTION. In a prime-power degree `p^k = d * t`, no prime `q` of `t` divides
`2^d - 1`; hence the lifting hypothesis (`q ∣ e ∣ 2^d - 1`) fails for every smaller seed. -/
theorem no_lift_to_prime_pow {p k d t q : ℕ} (hp : p.Prime) (hn : p ^ k = d * t)
    (hq : q.Prime) (hqt : q ∣ t) : ¬ q ∣ 2 ^ d - 1 := by
  intro h
  have hqn : q ∣ p ^ k := hn ▸ Dvd.dvd.mul_left hqt d
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqn)
  subst hqp
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp (hn ▸ dvd_mul_right d t)
  have h1 : (2 : ZMod q) ^ d = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr h
    rw [Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero] at h0
    simpa using h0
  have h2 : (2 : ZMod q) ^ d = 2 := by
    rw [hj]; exact ZMod.pow_card_pow 2
  have h3 : (1 : ZMod q) + 1 = 1 := by
    rw [one_add_one_eq_two, ← h2, h1]
  exact one_ne_zero (add_eq_left.mp h3)

end PentaLift

#print axioms PentaLift.expand_irreducible
#print axioms PentaLift.penta_lift
#print axioms PentaLift.degrees_four
#print axioms PentaLift.degrees_five
#print axioms PentaLift.degrees_seven
#print axioms PentaLift.no_lift_to_prime_pow
