import OMAReductions.R_Erdos463_erdos_463_R1
import Mathlib

/-!
Proof of `Erdos463.erdos_463.R1.H1`:
Synthesizes `f n = Nat.findGreatest (fun K => N K ≤ n) n`, proves `Tendsto f atTop atTop`,
and applies the uniform threshold `N (f n) ≤ n` for `n ≥ N 0`.
-/

namespace OMA.P_Erdos463_erdos_463_R1_H1

open Filter

private lemma findGreatest_prop {P : ℕ → Prop} [DecidablePred P] (h0 : P 0) (n : ℕ) :
    P (Nat.findGreatest P n) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Nat.findGreatest_succ]
    split_ifs with h
    · exact h
    · exact ih

theorem h1_proof : OMA.R_Erdos463_erdos_463_R1.H1 := by
  classical
  intro hcore
  let N : ℕ → ℕ := fun K => Classical.choose (hcore K)
  have hN : ∀ K n : ℕ, N K ≤ n → ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac :=
    fun K => Classical.choose_spec (hcore K)
  let f : ℕ → ℕ := fun n => Nat.findGreatest (fun K => N K ≤ n) n
  have hf_tend : Tendsto f atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨max K (N K), fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)
  refine ⟨f, hf_tend, ?_⟩
  rw [eventually_atTop]
  refine ⟨N 0, fun n hn => ?_⟩
  have hNf : N (f n) ≤ n := findGreatest_prop (P := fun K => N K ≤ n) hn n
  exact hN (f n) n hNf

end OMA.P_Erdos463_erdos_463_R1_H1

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R1.H1 :=
  OMA.P_Erdos463_erdos_463_R1_H1.h1_proof
