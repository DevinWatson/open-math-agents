import OMAReductions.R_oeis_a087596_R1

/-!
Step oeis-a087596.R1.H1: for every `2 ≤ n ≤ 100` there is an `n`-digit prime `p` such that `dd p`
(the numeral formed by the absolute differences of successive decimal digits of `p`) is prime.

For `n ≥ 3` the witness is `p = U * 10 ^ k + 1` with `k ≥ (n + 1) / 2`. Its digits are those of `U`
followed by `0 … 0 1`, so `dd p = V * 10 ^ (k - 1) + 1` for some `V < 10 ^ (k - 1)`. Both numbers
are therefore of the form `N = M * 10 ^ j + 1` with `N < (10 ^ j + 1) ^ 2`, and both are certified
prime by Pocklington's criterion: a base `a` with `a ^ (N - 1) ≡ 1 (mod N)` and
`gcd (a ^ ((N - 1) / r) - 1, N) = 1` for `r = 2, 5` forces every prime factor of `N` to be
`≡ 1 (mod 10 ^ j)`, hence larger than `√N`. For `n = 2` the witness is `31`, with `dd 31 = 2`.
Each witness is given by its digit list and all arithmetic is evaluated by the kernel.
-/

namespace OMA.P_oeis_a087596_R1_H1

/-- Modular exponentiation by repeated squaring; the fuel bounds the bit length of the exponent. -/
def mpow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then mpow f (a * a % m) (e / 2) m
    else a * mpow f (a * a % m) (e / 2) m % m

theorem mpow_eq (f a e m : ℕ) : mpow f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    rw [mpow]
    split_ifs with h0 h2
    · subst h0; simp
    · obtain ⟨c, rfl⟩ : ∃ c, e = 2 * c := ⟨e / 2, by omega⟩
      have hc : 2 * c / 2 = c := by omega
      rw [ih, hc, ← Nat.pow_mod, pow_mul, sq]
    · obtain ⟨c, rfl⟩ : ∃ c, e = 2 * c + 1 := ⟨e / 2, by omega⟩
      have hc : (2 * c + 1) / 2 = c := by omega
      rw [ih, hc, ← Nat.pow_mod, Nat.mul_mod_mod, pow_succ, pow_mul, sq, mul_comm]

/-- Trial division, used only for a very small prime. -/
def smallPrime (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range q).all (fun d => decide (d < 2) || q % d != 0)

theorem smallPrime_sound {q : ℕ} (h : smallPrime q = true) : q.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hm hd => ?_⟩
  rcases hall m hm with h | h
  · have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hd
      omega
    omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h

/-- The computable part of a Pocklington certificate for `N`, with fully factored part `10 ^ j`
of `N - 1` and base `a`. -/
def pockChk (N a j : ℕ) : Bool :=
  decide (1 < N) && decide (0 < j) && ((N - 1) % 10 ^ j == 0) && decide (N < (10 ^ j + 1) ^ 2) &&
    (mpow 400 a (N - 1) N == 1) &&
    (Nat.gcd (mpow 400 a ((N - 1) / 2) N + (N - 1)) N == 1) &&
    (Nat.gcd (mpow 400 a ((N - 1) / 5) N + (N - 1)) N == 1)

/-- Reduction of a power modulo `N` to a prime factor `q` of `N`. -/
theorem cast_pow_mod {N q : ℕ} (hqN : q ∣ N) (a e : ℕ) :
    ((a ^ e % N : ℕ) : ZMod q) = (a : ZMod q) ^ e := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ N).of_dvd hqN

theorem pockChk_sound {N a j : ℕ} (h : pockChk N a j = true) : N.Prime := by
  simp only [pockChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, mpow_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hN, hj⟩, hdiv⟩, hlt⟩, hpow⟩, hg2⟩, hg5⟩ := h
  by_contra hnp
  have hq : (N.minFac).Prime := Nat.minFac_prime (by omega)
  have hqN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  generalize N.minFac = q at hq hqN hsq
  have : Fact q.Prime := ⟨hq⟩
  have hN0 : ((N : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqN
  -- the base has full order after `N - 1` steps
  have h1 : (a : ZMod q) ^ (N - 1) = 1 := by
    rw [← cast_pow_mod hqN, hpow, Nat.cast_one]
  -- and no smaller order along the primes 2 and 5
  have hne : ∀ r : ℕ, Nat.gcd (a ^ ((N - 1) / r) % N + (N - 1)) N = 1 →
      (a : ZMod q) ^ ((N - 1) / r) ≠ 1 := by
    intro r hg heq
    have hz : ((a ^ ((N - 1) / r) % N + (N - 1) : ℕ) : ZMod q) = 0 := by
      have hc : ((N - 1 : ℕ) : ZMod q) = -1 := by
        rw [Nat.cast_sub hN.le, hN0, Nat.cast_one, zero_sub]
      rw [Nat.cast_add, cast_pow_mod hqN, heq, hc, add_neg_cancel]
    have hd : q ∣ Nat.gcd (a ^ ((N - 1) / r) % N + (N - 1)) N :=
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ q).mp hz) hqN
    rw [hg] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp hd)
  obtain ⟨U, hU⟩ : 10 ^ j ∣ N - 1 := Nat.dvd_of_mod_eq_zero hdiv
  have hpos : 0 < 10 ^ j := by positivity
  have hord : orderOf ((a : ZMod q) ^ U) = 10 ^ j := by
    refine orderOf_eq_of_pow_and_pow_div_prime hpos ?_ ?_
    · rw [← pow_mul, mul_comm, ← hU, h1]
    · intro r hr hrd
      obtain ⟨t, ht⟩ := hrd
      have hr10 : r ∣ 2 * 5 := hr.dvd_of_dvd_pow (Dvd.intro t ht.symm)
      have hexp : U * (10 ^ j / r) = (N - 1) / r := by
        rw [hU, ht, Nat.mul_div_cancel_left _ hr.pos, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ hr.pos, Nat.mul_comm]
      rw [← pow_mul, hexp]
      rcases (Nat.Prime.dvd_mul hr).mp hr10 with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h]
        exact hne 2 hg2
      · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp h]
        exact hne 5 hg5
  have hb0 : (a : ZMod q) ^ U ≠ 0 := by
    intro h0
    have h2 : ((a : ZMod q) ^ U) ^ 10 ^ j = 1 := by
      rw [← pow_mul, mul_comm, ← hU, h1]
    rw [h0, zero_pow hpos.ne'] at h2
    exact zero_ne_one h2
  have hdvd : 10 ^ j ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0)
  have hle : 10 ^ j ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  have hq1 : 10 ^ j + 1 ≤ q := by have := hq.two_le; omega
  have : (10 ^ j + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq1 2
  omega

/-- The number with the given decimal digits, least significant first. -/
def ofDig : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofDig t

theorem ofDig_eq (D : List ℕ) : ofDig D = Nat.ofDigits 10 D := by
  induction D with
  | nil => rfl
  | cons h t ih => simp [ofDig, Nat.ofDigits_cons, ih]

/-- A valid digit list: digits below ten and no leading zero. -/
def digOK (D : List ℕ) : Bool :=
  D.all (fun d => decide (d < 10)) && (D.getLast? != some 0)

theorem digits_ofDig {D : List ℕ} (h : digOK D = true) : Nat.digits 10 (ofDig D) = D := by
  simp only [digOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rw [ofDig_eq]
  refine Nat.digits_ofDigits 10 (by norm_num) D h.1 (fun hne h0 => h.2 ?_)
  rw [List.getLast?_eq_some_getLast hne, h0]

/-- The value of `dd` on the number with digit list `D`. -/
def ddDig (D : List ℕ) : ℕ :=
  ofDig (List.zipWith (fun a b => if a ≤ b then b - a else a - b) D D.tail)

/-- The complete certificate for one digit count: digit list `D` of the prime `p`, Pocklington
data `(a, j)` for `p` and `(a', j')` for `dd p` (or trial division when `dd p` is tiny). -/
def cert (n : ℕ) (D : List ℕ) (a j a' j' : ℕ) : Bool :=
  digOK D && D.length == n && pockChk (ofDig D) a j &&
    (pockChk (ddDig D) a' j' || smallPrime (ddDig D))

theorem cert_sound {n : ℕ} {D : List ℕ} {a j a' j' : ℕ} (h : cert n D a j a' j' = true) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (OMA.S_oeis_a087596.dd p).Prime := by
  simp only [cert, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hd, hlen⟩, hp⟩, hq⟩ := h
  refine ⟨ofDig D, pockChk_sound hp, ?_, ?_⟩
  · rw [digits_ofDig hd]; exact hlen
  · have hdd : OMA.S_oeis_a087596.dd (ofDig D) = ddDig D := by
      rw [OMA.S_oeis_a087596.dd, digits_ofDig hd, ddDig, ofDig_eq]
    rw [hdd]
    rcases hq with hq | hq
    · exact pockChk_sound hq
    · exact smallPrime_sound hq


theorem w2 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 2 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 1) (a' := 0) (j' := 0)
    (D := [1, 3])
    (by decide +kernel)

theorem w3 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 3 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 2) (j := 2) (a' := 2) (j' := 1)
    (D := [1, 0, 1])
    (by decide +kernel)

theorem w4 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 4 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 3) (a' := 3) (j' := 2)
    (D := [1, 0, 0, 4])
    (by decide +kernel)

theorem w5 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 5 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 3) (a' := 2) (j' := 2)
    (D := [1, 0, 0, 1, 6])
    (by decide +kernel)

theorem w6 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 6 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 4) (a' := 19) (j' := 3)
    (D := [1, 0, 0, 0, 9, 3])
    (by decide +kernel)

theorem w7 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 7 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 4) (a' := 7) (j' := 3)
    (D := [1, 0, 0, 0, 8, 4, 1])
    (by decide +kernel)

theorem w8 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 8 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 5) (a' := 7) (j' := 4)
    (D := [1, 0, 0, 0, 0, 5, 1, 1])
    (by decide +kernel)

theorem w9 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 9 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 17) (j := 5) (a' := 3) (j' := 4)
    (D := [1, 0, 0, 0, 0, 9, 5, 0, 1])
    (by decide +kernel)

theorem w10 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 10 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 7) (a' := 6) (j' := 6)
    (D := [1, 0, 0, 0, 0, 0, 0, 3, 0, 1])
    (by decide +kernel)

theorem w11 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 11 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 6) (a' := 15) (j' := 5)
    (D := [1, 0, 0, 0, 0, 0, 2, 4, 0, 1, 8])
    (by decide +kernel)

theorem w12 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 12 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 19) (j := 7) (a' := 13) (j' := 6)
    (D := [1, 0, 0, 0, 0, 0, 0, 2, 8, 3, 0, 2])
    (by decide +kernel)

theorem w13 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 13 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 7) (a' := 3) (j' := 6)
    (D := [1, 0, 0, 0, 0, 0, 0, 6, 5, 3, 3, 2, 5])
    (by decide +kernel)

theorem w14 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 14 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 8) (a' := 3) (j' := 7)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 9, 8, 1, 2, 2, 6])
    (by decide +kernel)

theorem w15 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 15 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 8) (a' := 3) (j' := 7)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 8, 8, 6, 4, 6, 2, 9])
    (by decide +kernel)

theorem w16 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 16 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 17) (j := 9) (a' := 14) (j' := 8)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 7, 4, 3, 8, 5])
    (by decide +kernel)

theorem w17 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 17 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 9) (a' := 17) (j' := 8)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 6, 5, 3, 2, 6, 4])
    (by decide +kernel)

theorem w18 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 18 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 37) (j := 10) (a' := 29) (j' := 9)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 8, 8, 0, 4, 3, 7])
    (by decide +kernel)

theorem w19 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 19 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 10) (a' := 7) (j' := 9)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 9, 8, 3, 0, 5])
    (by decide +kernel)

theorem w20 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 20 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 17) (j := 11) (a' := 14) (j' := 10)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 2, 9, 5, 4, 3, 2, 5])
    (by decide +kernel)

theorem w21 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 21 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 11) (a' := 7) (j' := 10)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 4, 8, 9, 8, 3, 1, 9])
    (by decide +kernel)

theorem w22 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 22 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 12) (a' := 3) (j' := 11)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 9, 9, 2, 0, 8, 1, 4, 7, 8])
    (by decide +kernel)

theorem w23 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 23 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 12) (a' := 3) (j' := 11)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 2, 5, 5, 9, 3, 1, 3, 0, 7, 1])
    (by decide +kernel)

theorem w24 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 24 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 13) (a' := 19) (j' := 12)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 1, 6, 4, 0, 6, 3, 7, 5])
    (by decide +kernel)

theorem w25 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 25 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 13) (a' := 37) (j' := 12)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 4, 9, 6, 2, 4, 2, 0, 2, 0, 7])
    (by decide +kernel)

theorem w26 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 26 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 14) (a' := 3) (j' := 13)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 9, 7, 4, 1, 1, 3, 6, 3, 7, 1])
    (by decide +kernel)

theorem w27 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 27 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 6) (j := 14) (a' := 3) (j' := 13)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 8, 8, 6, 0, 0, 4, 1, 7, 1, 8])
    (by decide +kernel)

theorem w28 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 28 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 15) (a' := 22) (j' := 14)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 9, 4, 7, 7, 7, 4, 0, 5, 2, 0, 7, 3])
    (by decide +kernel)

theorem w29 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 29 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 16) (a' := 6) (j' := 15)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 9, 0, 9, 8, 9, 4, 2, 1, 8, 8, 9, 2])
    (by decide +kernel)

theorem w30 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 30 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 16) (a' := 11) (j' := 15)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 3, 8, 9, 6, 9, 6, 7, 4, 6, 5, 2,
      2])
    (by decide +kernel)

theorem w31 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 31 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 16) (a' := 7) (j' := 15)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 5, 7, 2, 6, 8, 4, 3, 0, 0, 3, 5, 6,
      7, 6])
    (by decide +kernel)

theorem w32 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 32 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 17) (a' := 6) (j' := 16)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 4, 3, 3, 1, 9, 5, 6, 6, 0, 8,
      1, 0, 2])
    (by decide +kernel)

theorem w33 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 33 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 17) (a' := 3) (j' := 16)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 1, 4, 9, 8, 3, 8, 7, 1, 7, 0,
      8, 5, 2, 4])
    (by decide +kernel)

theorem w34 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 34 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 18) (a' := 7) (j' := 17)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 1, 2, 1, 6, 5, 2, 4, 7,
      4, 4, 7, 7, 2])
    (by decide +kernel)

theorem w35 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 35 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 18) (a' := 7) (j' := 17)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 1, 9, 6, 6, 0, 2, 2, 7, 2, 7,
      3, 4, 2, 6, 5, 9])
    (by decide +kernel)

theorem w36 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 36 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 19) (a' := 13) (j' := 18)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 8, 4, 0, 7, 9, 5, 0, 8,
      6, 5, 6, 7, 1, 8, 9])
    (by decide +kernel)

theorem w37 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 37 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 19) (a' := 19) (j' := 18)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 6, 4, 5, 5, 7, 5, 1,
      9, 7, 9, 8, 5, 7, 0, 3])
    (by decide +kernel)

theorem w38 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 38 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 20) (a' := 14) (j' := 19)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 6, 4, 6, 2, 8, 8, 6,
      6, 1, 9, 4, 6, 2, 5, 8, 5])
    (by decide +kernel)

theorem w39 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 39 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 20) (a' := 6) (j' := 19)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 2, 6, 6, 6, 9, 1, 3,
      1, 7, 6, 8, 8, 6, 7, 2, 6, 4])
    (by decide +kernel)

theorem w40 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 40 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 21) (a' := 7) (j' := 20)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 7, 4, 2, 9, 9, 0,
      4, 6, 7, 8, 6, 3, 1, 6, 6, 7, 3])
    (by decide +kernel)

theorem w41 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 41 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 21) (a' := 7) (j' := 20)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 2, 9, 3, 1, 1, 5, 7,
      1, 0, 2, 6, 7, 1, 8, 7, 0, 2, 1, 7])
    (by decide +kernel)

theorem w42 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 42 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 22) (a' := 3) (j' := 21)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 4, 0, 8, 1, 7,
      4, 9, 4, 4, 7, 1, 9, 1, 4, 0, 3, 8, 3])
    (by decide +kernel)

theorem w43 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 43 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 23) (a' := 13) (j' := 22)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 6, 4, 3, 1, 5,
      3, 9, 1, 5, 0, 1, 8, 2, 6, 0, 4, 4, 7, 3])
    (by decide +kernel)

theorem w44 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 44 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 25) (a' := 11) (j' := 24)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 8, 3,
      9, 5, 9, 1, 1, 3, 8, 0, 8, 5, 5, 9, 6, 0, 1])
    (by decide +kernel)

theorem w45 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 45 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 23) (a' := 13) (j' := 22)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5, 3, 4, 3, 6,
      5, 5, 3, 7, 3, 0, 7, 5, 6, 2, 9, 1, 0, 1, 8, 9])
    (by decide +kernel)

theorem w46 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 46 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 31) (j := 24) (a' := 11) (j' := 23)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 6, 5, 3,
      5, 0, 9, 6, 6, 5, 8, 8, 7, 2, 1, 2, 3, 9, 3, 5, 8])
    (by decide +kernel)

theorem w47 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 47 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 24) (a' := 7) (j' := 23)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 2, 9, 4,
      4, 4, 4, 9, 4, 3, 2, 8, 9, 6, 6, 3, 5, 9, 0, 7, 3, 6])
    (by decide +kernel)

theorem w48 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 48 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 25) (a' := 3) (j' := 24)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 5, 0,
      1, 9, 8, 5, 1, 6, 3, 5, 9, 8, 8, 5, 7, 3, 1, 8, 2, 6, 4])
    (by decide +kernel)

theorem w49 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 49 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 25) (a' := 3) (j' := 24)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 7, 1, 2,
      9, 8, 8, 2, 2, 2, 2, 1, 7, 9, 6, 1, 5, 2, 9, 8, 2, 9, 1, 3])
    (by decide +kernel)

theorem w50 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 50 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 17) (j := 26) (a' := 13) (j' := 25)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 0,
      7, 9, 2, 0, 4, 7, 9, 0, 0, 6, 3, 3, 8, 7, 4, 7, 8, 0, 4, 8, 1])
    (by decide +kernel)

theorem w51 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 51 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 14) (j := 26) (a' := 14) (j' := 25)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 8,
      0, 1, 4, 3, 0, 1, 0, 6, 2, 0, 4, 0, 8, 2, 2, 2, 7, 0, 6, 1, 3, 8])
    (by decide +kernel)

theorem w52 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 52 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 27) (a' := 3) (j' := 26)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4,
      3, 6, 6, 2, 5, 9, 7, 3, 1, 6, 8, 7, 9, 8, 8, 9, 6, 0, 6, 1, 8, 7, 7])
    (by decide +kernel)

theorem w53 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 53 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 28) (a' := 11) (j' := 27)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9,
      1, 6, 3, 5, 1, 7, 3, 1, 4, 0, 7, 6, 8, 1, 3, 6, 4, 5, 2, 7, 1, 3, 6, 1])
    (by decide +kernel)

theorem w54 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 54 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 23) (j := 28) (a' := 6) (j' := 27)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4,
      4, 5, 5, 5, 0, 9, 5, 6, 2, 0, 7, 0, 1, 7, 6, 2, 6, 8, 0, 9, 4, 2, 1, 5, 8])
    (by decide +kernel)

theorem w55 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 55 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 6) (j := 28) (a' := 3) (j' := 27)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6,
      8, 3, 8, 9, 0, 2, 2, 9, 4, 4, 6, 8, 6, 7, 1, 7, 0, 6, 9, 8, 7, 4, 7, 8, 3, 3])
    (by decide +kernel)

theorem w56 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 56 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 29) (a' := 3) (j' := 28)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      7, 5, 0, 9, 7, 1, 0, 5, 1, 8, 7, 4, 5, 1, 2, 9, 6, 7, 1, 4, 0, 1, 7, 2, 5, 5, 8])
    (by decide +kernel)

theorem w57 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 57 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 26) (j := 29) (a' := 3) (j' := 28)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      7, 2, 9, 3, 4, 6, 1, 1, 8, 1, 1, 5, 9, 0, 9, 3, 5, 5, 1, 9, 3, 5, 3, 2, 8, 4, 3, 6])
    (by decide +kernel)

theorem w58 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 58 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 30) (a' := 14) (j' := 29)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 8, 9, 9, 9, 8, 5, 1, 9, 3, 6, 8, 2, 9, 0, 7, 5, 2, 5, 4, 5, 1, 5, 0, 8, 0, 7, 3, 1])
    (by decide +kernel)

theorem w59 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 59 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 30) (a' := 11) (j' := 29)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 1, 8, 2, 3, 6, 6, 1, 1, 0, 5, 5, 9, 6, 1, 0, 2, 7, 2, 9, 1, 5, 7, 0, 0, 7, 0, 7, 7, 9])
    (by decide +kernel)

theorem w60 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 60 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 31) (a' := 7) (j' := 30)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 7, 9, 0, 7, 8, 0, 1, 0, 0, 4, 8, 3, 2, 8, 5, 7, 0, 7, 1, 9, 8, 0, 5, 9, 6, 5, 6, 7,
      6])
    (by decide +kernel)

theorem w61 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 61 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 31) (a' := 3) (j' := 30)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 6, 5, 1, 3, 0, 4, 9, 2, 3, 5, 1, 5, 0, 0, 2, 1, 0, 3, 8, 8, 0, 1, 4, 0, 4, 6, 1, 4,
      8, 8])
    (by decide +kernel)

theorem w62 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 62 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 32) (a' := 6) (j' := 31)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 4, 7, 2, 3, 2, 7, 7, 4, 0, 4, 6, 2, 8, 0, 5, 1, 8, 5, 7, 9, 2, 9, 5, 3, 7, 9, 7,
      5, 6, 1])
    (by decide +kernel)

theorem w63 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 63 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 32) (a' := 6) (j' := 31)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 5, 5, 6, 0, 9, 8, 0, 2, 8, 1, 1, 9, 8, 1, 9, 8, 5, 8, 0, 2, 3, 2, 3, 6, 0, 6, 3,
      2, 2, 7, 9])
    (by decide +kernel)

theorem w64 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 64 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 33) (a' := 14) (j' := 32)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 4, 0, 7, 6, 0, 6, 6, 0, 9, 8, 7, 4, 3, 4, 1, 5, 9, 8, 5, 9, 9, 9, 0, 0, 0, 1,
      6, 7, 2, 0, 1])
    (by decide +kernel)

theorem w65 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 65 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 33) (a' := 7) (j' := 32)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 8, 5, 2, 5, 4, 9, 5, 2, 3, 5, 1, 6, 2, 7, 7, 1, 0, 4, 3, 6, 5, 1, 0, 9, 8,
      3, 4, 3, 0, 7, 1])
    (by decide +kernel)

theorem w66 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 66 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 34) (a' := 7) (j' := 33)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 7, 7, 1, 0, 5, 0, 3, 3, 0, 5, 9, 9, 9, 1, 0, 5, 2, 0, 6, 4, 1, 6, 0, 7, 0,
      7, 8, 1, 5, 9, 7, 6])
    (by decide +kernel)

theorem w67 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 67 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 6) (j := 34) (a' := 14) (j' := 33)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 3, 3, 1, 4, 9, 3, 7, 9, 0, 0, 6, 0, 4, 9, 0, 0, 5, 6, 5, 0, 5, 8, 6, 2, 0,
      2, 3, 3, 7, 3, 6, 1, 1])
    (by decide +kernel)

theorem w68 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 68 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 35) (a' := 3) (j' := 34)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 5, 8, 5, 7, 0, 5, 6, 3, 0, 3, 5, 5, 3, 3, 4, 0, 3, 9, 0, 6, 4, 4, 6, 9,
      9, 4, 0, 5, 5, 5, 8, 7, 8])
    (by decide +kernel)

theorem w69 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 69 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 35) (a' := 13) (j' := 34)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 2, 2, 4, 1, 7, 0, 0, 9, 8, 5, 1, 5, 0, 1, 8, 0, 1, 6, 4, 9, 9, 4, 0, 9,
      8, 6, 5, 7, 1, 0, 4, 8, 3, 2])
    (by decide +kernel)

theorem w70 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 70 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 37) (a' := 17) (j' := 36)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 4, 9, 6, 9, 7, 8, 3, 7, 9, 0, 2, 5, 1, 2, 3, 4, 9, 4, 3, 9,
      2, 8, 7, 0, 4, 6, 2, 6, 7, 2, 8])
    (by decide +kernel)

theorem w71 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 71 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 36) (a' := 11) (j' := 35)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 3, 3, 5, 3, 7, 9, 2, 8, 9, 2, 5, 9, 7, 7, 0, 6, 0, 7, 8, 3, 3, 9, 2,
      3, 4, 5, 7, 9, 6, 7, 1, 2, 1, 8, 2])
    (by decide +kernel)

theorem w72 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 72 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 37) (a' := 7) (j' := 36)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 3, 5, 3, 8, 7, 3, 3, 5, 7, 3, 8, 3, 2, 9, 8, 9, 3, 6, 6, 7,
      3, 1, 2, 1, 4, 6, 3, 4, 3, 2, 8, 6, 4])
    (by decide +kernel)

theorem w73 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 73 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 6) (j := 37) (a' := 3) (j' := 36)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 1, 7, 1, 5, 7, 7, 3, 8, 6, 7, 0, 3, 2, 9, 4, 9, 0, 7, 5, 4, 2, 9,
      5, 8, 8, 6, 1, 9, 1, 6, 1, 1, 7, 9, 0, 7])
    (by decide +kernel)

theorem w74 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 74 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 38) (a' := 7) (j' := 37)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 9, 5, 0, 8, 5, 0, 0, 5, 2, 6, 5, 8, 4, 8, 8, 0, 5, 8, 8, 1,
      4, 9, 5, 0, 2, 2, 2, 7, 8, 2, 0, 0, 0, 1, 9])
    (by decide +kernel)

theorem w75 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 75 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 38) (a' := 7) (j' := 37)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 8, 1, 3, 2, 6, 3, 6, 7, 6, 6, 2, 0, 7, 9, 8, 2, 3, 1, 1,
      5, 7, 6, 2, 1, 8, 9, 1, 3, 8, 1, 7, 1, 5, 9, 1])
    (by decide +kernel)

theorem w76 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 76 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 39) (a' := 3) (j' := 38)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 9, 4, 8, 5, 5, 9, 9, 0, 8, 0, 7, 0, 2, 7, 1, 9, 8, 5,
      9, 2, 4, 0, 6, 4, 4, 8, 3, 4, 6, 5, 4, 7, 9, 6, 3])
    (by decide +kernel)

theorem w77 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 77 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 39) (a' := 3) (j' := 38)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 4, 7, 6, 9, 0, 0, 7, 9, 8, 5, 7, 4, 1, 8, 8, 1, 1, 0, 3,
      5, 8, 8, 5, 6, 7, 1, 6, 9, 5, 5, 5, 4, 5, 1, 9, 0, 1])
    (by decide +kernel)

theorem w78 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 78 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 17) (j := 40) (a' := 3) (j' := 39)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 5, 5, 4, 1, 5, 3, 9, 4, 9, 8, 4, 0, 8, 7, 8, 9,
      9, 2, 6, 7, 0, 2, 3, 2, 7, 1, 2, 7, 4, 9, 1, 3, 0, 5, 5])
    (by decide +kernel)

theorem w79 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 79 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 6) (j := 40) (a' := 3) (j' := 39)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 2, 8, 8, 7, 5, 1, 8, 9, 2, 5, 5, 7, 4, 9, 9, 2, 2,
      5, 7, 9, 2, 8, 4, 6, 3, 8, 1, 4, 7, 5, 2, 3, 4, 4, 9, 4, 2])
    (by decide +kernel)

theorem w80 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 80 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 42) (a' := 7) (j' := 41)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 7, 3, 8, 0, 1, 9, 1, 8, 9, 8, 3, 8, 8, 9, 2,
      0, 3, 4, 0, 6, 4, 7, 6, 5, 9, 7, 6, 1, 8, 0, 3, 4, 1, 9, 2, 5])
    (by decide +kernel)

theorem w81 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 81 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 41) (a' := 3) (j' := 40)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 3, 0, 7, 7, 2, 9, 5, 0, 0, 9, 6, 0, 5, 0, 0, 1, 8,
      0, 1, 3, 7, 1, 8, 2, 8, 6, 4, 6, 3, 4, 7, 1, 5, 6, 9, 4, 1, 9, 6])
    (by decide +kernel)

theorem w82 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 82 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 42) (a' := 3) (j' := 41)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 4, 9, 3, 1, 7, 2, 9, 4, 5, 9, 7, 7, 8, 4, 8,
      0, 4, 8, 9, 1, 4, 8, 9, 6, 6, 8, 0, 4, 2, 6, 7, 5, 4, 9, 7, 9, 1, 9])
    (by decide +kernel)

theorem w83 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 83 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 42) (a' := 7) (j' := 41)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 4, 5, 8, 6, 1, 2, 3, 3, 6, 4, 8, 0, 2, 8, 1,
      1, 4, 8, 8, 6, 7, 5, 7, 6, 1, 1, 8, 1, 0, 8, 2, 1, 3, 5, 5, 3, 5, 7, 5])
    (by decide +kernel)

theorem w84 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 84 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 6) (j := 43) (a' := 3) (j' := 42)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 3, 0, 9, 5, 6, 9, 3, 3, 9, 1, 6, 6,
      7, 4, 1, 3, 2, 5, 4, 6, 2, 8, 2, 3, 1, 3, 5, 3, 8, 8, 6, 1, 2, 2, 8, 3, 4])
    (by decide +kernel)

theorem w85 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 85 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 43) (a' := 3) (j' := 42)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 9, 2, 9, 1, 6, 8, 3, 2, 5, 3, 9, 5, 2, 2, 5,
      1, 4, 2, 5, 9, 9, 4, 6, 5, 5, 6, 0, 5, 8, 1, 6, 5, 5, 9, 1, 5, 4, 4, 8, 6, 1])
    (by decide +kernel)

theorem w86 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 86 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 44) (a' := 3) (j' := 43)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 6, 2, 7, 3, 1, 5, 4, 4, 2, 6, 0, 7, 8, 6,
      1, 3, 3, 5, 7, 0, 6, 1, 9, 2, 1, 5, 8, 7, 2, 8, 4, 2, 7, 5, 9, 5, 8, 3, 1, 6, 8])
    (by decide +kernel)

theorem w87 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 87 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 44) (a' := 7) (j' := 43)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 7, 6, 2, 2, 5, 6, 6, 2, 9, 3, 2, 5, 3, 9,
      5, 3, 8, 1, 6, 9, 6, 2, 8, 8, 8, 2, 3, 7, 6, 9, 7, 4, 5, 8, 9, 3, 8, 0, 3, 8, 3, 4])
    (by decide +kernel)

theorem w88 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 88 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 45) (a' := 3) (j' := 44)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 8, 9, 4, 0, 0, 4, 3, 3, 6, 9, 6, 2,
      1, 1, 7, 0, 6, 6, 6, 1, 3, 3, 9, 2, 3, 8, 0, 2, 6, 8, 7, 3, 9, 8, 2, 9, 0, 9, 6, 7, 5])
    (by decide +kernel)

theorem w89 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 89 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 45) (a' := 7) (j' := 44)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 0, 4, 7, 8, 6, 9, 7, 2, 6, 3, 3, 6,
      9, 5, 1, 8, 4, 0, 5, 9, 8, 3, 5, 7, 0, 5, 5, 3, 0, 1, 5, 9, 0, 5, 1, 0, 8, 8, 9, 8, 1, 8])
    (by decide +kernel)

theorem w90 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 90 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 17) (j := 46) (a' := 3) (j' := 45)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 5, 4, 0, 7, 1, 3, 9, 0, 3, 6,
      5, 2, 3, 0, 7, 5, 6, 0, 0, 4, 7, 3, 6, 3, 4, 4, 5, 7, 1, 1, 0, 3, 3, 2, 4, 4, 9, 6, 8, 4,
      3])
    (by decide +kernel)

theorem w91 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 91 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 7) (j := 46) (a' := 3) (j' := 45)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 2, 2, 8, 8, 4, 2, 3, 0, 5, 5, 6,
      1, 2, 1, 7, 6, 5, 5, 7, 5, 3, 9, 9, 7, 9, 9, 8, 9, 9, 3, 2, 4, 1, 8, 9, 7, 4, 2, 0, 3, 8,
      3, 8])
    (by decide +kernel)

theorem w92 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 92 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 47) (a' := 15) (j' := 46)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 4, 2, 7, 0, 1, 1, 3, 1, 7, 5, 2,
      2, 1, 1, 6, 7, 7, 1, 1, 3, 0, 4, 4, 3, 5, 2, 6, 2, 6, 9, 7, 8, 6, 4, 5, 1, 5, 1, 1, 1, 8,
      0, 9, 4])
    (by decide +kernel)

theorem w93 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 93 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 47) (a' := 6) (j' := 46)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 7, 8, 6, 4, 9, 7, 8, 6, 2, 9,
      4, 6, 6, 6, 5, 3, 4, 4, 6, 6, 5, 7, 5, 0, 9, 4, 8, 3, 5, 9, 4, 2, 9, 0, 7, 3, 4, 1, 6, 9,
      5, 9, 0, 1])
    (by decide +kernel)

theorem w94 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 94 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 48) (a' := 3) (j' := 47)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8, 1, 0, 5, 3, 9, 7, 8, 6, 2,
      7, 7, 7, 7, 1, 6, 5, 1, 0, 9, 3, 6, 8, 9, 6, 3, 4, 5, 4, 2, 0, 8, 6, 5, 6, 3, 9, 5, 1, 5,
      5, 1, 3, 9, 3])
    (by decide +kernel)

theorem w95 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 95 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 13) (j := 48) (a' := 3) (j' := 47)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 5, 7, 0, 2, 0, 8, 4, 1, 2,
      9, 2, 0, 5, 6, 5, 9, 6, 8, 0, 5, 4, 9, 0, 3, 1, 0, 3, 1, 3, 4, 5, 0, 4, 7, 6, 7, 6, 1, 7,
      5, 2, 7, 6, 5, 6])
    (by decide +kernel)

theorem w96 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 96 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 23) (j := 49) (a' := 3) (j' := 48)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 6, 3, 4, 8, 3, 6, 6, 1,
      2, 0, 5, 9, 5, 7, 7, 5, 5, 4, 3, 1, 7, 2, 3, 0, 9, 2, 2, 2, 8, 7, 3, 4, 0, 8, 9, 7, 2, 9,
      4, 6, 9, 0, 8, 9, 3])
    (by decide +kernel)

theorem w97 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 97 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 49) (a' := 7) (j' := 48)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 6, 1, 8, 4, 4, 3, 3, 4,
      9, 6, 9, 7, 2, 7, 8, 7, 7, 8, 3, 8, 1, 8, 9, 6, 2, 6, 1, 2, 5, 0, 6, 9, 4, 1, 0, 7, 4, 1,
      7, 0, 8, 4, 4, 0, 1, 6])
    (by decide +kernel)

theorem w98 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 98 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 50) (a' := 11) (j' := 49)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 8, 3, 5, 8, 6, 5, 3, 5,
      8, 6, 8, 2, 1, 4, 4, 6, 8, 1, 0, 7, 5, 4, 7, 2, 4, 9, 1, 3, 8, 7, 7, 5, 0, 2, 4, 2, 4, 9,
      8, 9, 5, 1, 6, 5, 8, 3, 3])
    (by decide +kernel)

theorem w99 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 99 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 11) (j := 50) (a' := 19) (j' := 49)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 6, 6, 5, 1, 9, 9, 8,
      1, 4, 3, 3, 4, 8, 4, 3, 5, 5, 8, 9, 7, 5, 0, 9, 1, 7, 8, 8, 8, 3, 1, 9, 1, 7, 7, 5, 5, 3,
      5, 2, 7, 8, 2, 6, 9, 3, 9, 8])
    (by decide +kernel)

theorem w100 :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = 100 ∧ (OMA.S_oeis_a087596.dd p).Prime :=
  cert_sound (a := 3) (j := 51) (a' := 11) (j' := 50)
    (D := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 4, 2, 6, 0, 9, 5,
      5, 2, 9, 1, 4, 6, 5, 8, 7, 7, 4, 4, 5, 6, 5, 4, 9, 3, 5, 8, 3, 3, 1, 9, 6, 1, 4, 4, 1, 1,
      4, 7, 3, 7, 1, 7, 6, 0, 0, 4, 9])
    (by decide +kernel)

end OMA.P_oeis_a087596_R1_H1

theorem OMA.solution : OMA.R_oeis_a087596_R1.H1 := by
  intro n h2 h100
  interval_cases n
  · exact OMA.P_oeis_a087596_R1_H1.w2
  · exact OMA.P_oeis_a087596_R1_H1.w3
  · exact OMA.P_oeis_a087596_R1_H1.w4
  · exact OMA.P_oeis_a087596_R1_H1.w5
  · exact OMA.P_oeis_a087596_R1_H1.w6
  · exact OMA.P_oeis_a087596_R1_H1.w7
  · exact OMA.P_oeis_a087596_R1_H1.w8
  · exact OMA.P_oeis_a087596_R1_H1.w9
  · exact OMA.P_oeis_a087596_R1_H1.w10
  · exact OMA.P_oeis_a087596_R1_H1.w11
  · exact OMA.P_oeis_a087596_R1_H1.w12
  · exact OMA.P_oeis_a087596_R1_H1.w13
  · exact OMA.P_oeis_a087596_R1_H1.w14
  · exact OMA.P_oeis_a087596_R1_H1.w15
  · exact OMA.P_oeis_a087596_R1_H1.w16
  · exact OMA.P_oeis_a087596_R1_H1.w17
  · exact OMA.P_oeis_a087596_R1_H1.w18
  · exact OMA.P_oeis_a087596_R1_H1.w19
  · exact OMA.P_oeis_a087596_R1_H1.w20
  · exact OMA.P_oeis_a087596_R1_H1.w21
  · exact OMA.P_oeis_a087596_R1_H1.w22
  · exact OMA.P_oeis_a087596_R1_H1.w23
  · exact OMA.P_oeis_a087596_R1_H1.w24
  · exact OMA.P_oeis_a087596_R1_H1.w25
  · exact OMA.P_oeis_a087596_R1_H1.w26
  · exact OMA.P_oeis_a087596_R1_H1.w27
  · exact OMA.P_oeis_a087596_R1_H1.w28
  · exact OMA.P_oeis_a087596_R1_H1.w29
  · exact OMA.P_oeis_a087596_R1_H1.w30
  · exact OMA.P_oeis_a087596_R1_H1.w31
  · exact OMA.P_oeis_a087596_R1_H1.w32
  · exact OMA.P_oeis_a087596_R1_H1.w33
  · exact OMA.P_oeis_a087596_R1_H1.w34
  · exact OMA.P_oeis_a087596_R1_H1.w35
  · exact OMA.P_oeis_a087596_R1_H1.w36
  · exact OMA.P_oeis_a087596_R1_H1.w37
  · exact OMA.P_oeis_a087596_R1_H1.w38
  · exact OMA.P_oeis_a087596_R1_H1.w39
  · exact OMA.P_oeis_a087596_R1_H1.w40
  · exact OMA.P_oeis_a087596_R1_H1.w41
  · exact OMA.P_oeis_a087596_R1_H1.w42
  · exact OMA.P_oeis_a087596_R1_H1.w43
  · exact OMA.P_oeis_a087596_R1_H1.w44
  · exact OMA.P_oeis_a087596_R1_H1.w45
  · exact OMA.P_oeis_a087596_R1_H1.w46
  · exact OMA.P_oeis_a087596_R1_H1.w47
  · exact OMA.P_oeis_a087596_R1_H1.w48
  · exact OMA.P_oeis_a087596_R1_H1.w49
  · exact OMA.P_oeis_a087596_R1_H1.w50
  · exact OMA.P_oeis_a087596_R1_H1.w51
  · exact OMA.P_oeis_a087596_R1_H1.w52
  · exact OMA.P_oeis_a087596_R1_H1.w53
  · exact OMA.P_oeis_a087596_R1_H1.w54
  · exact OMA.P_oeis_a087596_R1_H1.w55
  · exact OMA.P_oeis_a087596_R1_H1.w56
  · exact OMA.P_oeis_a087596_R1_H1.w57
  · exact OMA.P_oeis_a087596_R1_H1.w58
  · exact OMA.P_oeis_a087596_R1_H1.w59
  · exact OMA.P_oeis_a087596_R1_H1.w60
  · exact OMA.P_oeis_a087596_R1_H1.w61
  · exact OMA.P_oeis_a087596_R1_H1.w62
  · exact OMA.P_oeis_a087596_R1_H1.w63
  · exact OMA.P_oeis_a087596_R1_H1.w64
  · exact OMA.P_oeis_a087596_R1_H1.w65
  · exact OMA.P_oeis_a087596_R1_H1.w66
  · exact OMA.P_oeis_a087596_R1_H1.w67
  · exact OMA.P_oeis_a087596_R1_H1.w68
  · exact OMA.P_oeis_a087596_R1_H1.w69
  · exact OMA.P_oeis_a087596_R1_H1.w70
  · exact OMA.P_oeis_a087596_R1_H1.w71
  · exact OMA.P_oeis_a087596_R1_H1.w72
  · exact OMA.P_oeis_a087596_R1_H1.w73
  · exact OMA.P_oeis_a087596_R1_H1.w74
  · exact OMA.P_oeis_a087596_R1_H1.w75
  · exact OMA.P_oeis_a087596_R1_H1.w76
  · exact OMA.P_oeis_a087596_R1_H1.w77
  · exact OMA.P_oeis_a087596_R1_H1.w78
  · exact OMA.P_oeis_a087596_R1_H1.w79
  · exact OMA.P_oeis_a087596_R1_H1.w80
  · exact OMA.P_oeis_a087596_R1_H1.w81
  · exact OMA.P_oeis_a087596_R1_H1.w82
  · exact OMA.P_oeis_a087596_R1_H1.w83
  · exact OMA.P_oeis_a087596_R1_H1.w84
  · exact OMA.P_oeis_a087596_R1_H1.w85
  · exact OMA.P_oeis_a087596_R1_H1.w86
  · exact OMA.P_oeis_a087596_R1_H1.w87
  · exact OMA.P_oeis_a087596_R1_H1.w88
  · exact OMA.P_oeis_a087596_R1_H1.w89
  · exact OMA.P_oeis_a087596_R1_H1.w90
  · exact OMA.P_oeis_a087596_R1_H1.w91
  · exact OMA.P_oeis_a087596_R1_H1.w92
  · exact OMA.P_oeis_a087596_R1_H1.w93
  · exact OMA.P_oeis_a087596_R1_H1.w94
  · exact OMA.P_oeis_a087596_R1_H1.w95
  · exact OMA.P_oeis_a087596_R1_H1.w96
  · exact OMA.P_oeis_a087596_R1_H1.w97
  · exact OMA.P_oeis_a087596_R1_H1.w98
  · exact OMA.P_oeis_a087596_R1_H1.w99
  · exact OMA.P_oeis_a087596_R1_H1.w100
