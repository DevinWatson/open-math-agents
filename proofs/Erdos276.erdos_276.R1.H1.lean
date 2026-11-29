import OMAReductions.R_Erdos276_erdos_276_R1
import Mathlib

/-!
Proof of `Erdos276.erdos_276.R1.H1`:
Constructs the Lucas sequence `a 0 = a₀`, `a (k + 1) = a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)`,
proves `IsLucasSequence a` via `Nat.fib_add_two`, converts nontrivial factorizations
`u * v` (`2 ≤ u, v`) into `Nat.Composite`, and lifts `n.primeFactors` avoidance into
`Nat.gcd n (a k) = 1`.
-/

namespace OMA.P_Erdos276_erdos_276_R1_H1

private lemma composite_of_mul {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (u * v).Composite := by
  have hne0 : u * v ≠ 0 := by nlinarith
  have hne1 : u * v ≠ 1 := by nlinarith
  have hnotp : ¬ (u * v).Prime := Nat.not_prime_mul (by omega) (by omega)
  exact ⟨by omega, hnotp⟩

private lemma gcd_eq_one_of_primeFactors {n m : ℕ} (hn : 1 < n)
    (havoid : ∀ p ∈ n.primeFactors, ¬ (p ∣ m)) : Nat.gcd n m = 1 := by
  by_contra hne
  have hg_pos : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left m (by omega)
  have hg_gt : 1 < Nat.gcd n m := by omega
  set p := (Nat.gcd n m).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ Nat.gcd n m := Nat.minFac_dvd _
  have hpn : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_left n m)
  have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_right n m)
  exact havoid p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩) hpm

theorem h1_proof : OMA.R_Erdos276_erdos_276_R1.H1 := by
  rintro ⟨a₀, a₁, ⟨u₀, v₀, hu₀, hv₀, ha₀⟩, hcomp, havoid⟩
  let a : ℕ → ℕ
    | 0 => a₀
    | k + 1 => a₀ * Nat.fib k + a₁ * Nat.fib (k + 1)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      simp [a, Nat.fib_zero, Nat.fib_one, Nat.fib_two, add_comm]
    | succ k =>
      simp only [a]
      have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      rw [h2, h1]
      ring
  · intro k
    cases k with
    | zero =>
      simpa [a, ha₀] using composite_of_mul hu₀ hv₀
    | succ k =>
      obtain ⟨u, v, hu, hv, huv⟩ := hcomp k
      simpa [a, huv] using composite_of_mul hu hv
  · intro n hn
    rcases havoid n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) with h0 | ⟨k, hk⟩
    · exact ⟨0, gcd_eq_one_of_primeFactors hn h0⟩
    · exact ⟨k + 1, gcd_eq_one_of_primeFactors hn hk⟩

end OMA.P_Erdos276_erdos_276_R1_H1

theorem OMA.solution : OMA.R_Erdos276_erdos_276_R1.H1 :=
  OMA.P_Erdos276_erdos_276_R1_H1.h1_proof
