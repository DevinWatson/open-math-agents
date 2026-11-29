import OMAReductions.R_Erdos412_erdos_412_R1
import Mathlib

/-!
Proof of `Erdos412.erdos_412.R1.H1`:
Transitivity of iterated-orbit coalescence with anchor `2` via `f^[max j₁ j₂ - j₁]`.
-/

namespace OMA.P_Erdos412_erdos_412_R1_H1

open ArithmeticFunction.sigma

theorem h1_proof : OMA.R_Erdos412_erdos_412_R1.H1 := by
  intro h2 m hm n hn
  obtain ⟨i₁, j₁, h₁⟩ := h2 m hm
  obtain ⟨i₂, j₂, h₂⟩ := h2 n hn
  refine ⟨i₁ + (max j₁ j₂ - j₁), i₂ + (max j₁ j₂ - j₂), ?_⟩
  have a₁ : max j₁ j₂ - j₁ + j₁ = max j₁ j₂ := Nat.sub_add_cancel (le_max_left _ _)
  have a₂ : max j₁ j₂ - j₂ + j₂ = max j₁ j₂ := Nat.sub_add_cancel (le_max_right _ _)
  calc
    (σ 1)^[i₁ + (max j₁ j₂ - j₁)] m
        = (σ 1)^[max j₁ j₂ - j₁] ((σ 1)^[i₁] m) := by rw [add_comm, Function.iterate_add_apply]
    _ = (σ 1)^[max j₁ j₂ - j₁] ((σ 1)^[j₁] 2) := by rw [h₁]
    _ = (σ 1)^[max j₁ j₂] 2 := by rw [← Function.iterate_add_apply, a₁]
    _ = (σ 1)^[max j₁ j₂ - j₂] ((σ 1)^[j₂] 2) := by rw [← Function.iterate_add_apply, a₂]
    _ = (σ 1)^[max j₁ j₂ - j₂] ((σ 1)^[i₂] n) := by rw [← h₂]
    _ = (σ 1)^[i₂ + (max j₁ j₂ - j₂)] n := by rw [add_comm, Function.iterate_add_apply]

end OMA.P_Erdos412_erdos_412_R1_H1

theorem OMA.solution : OMA.R_Erdos412_erdos_412_R1.H1 :=
  OMA.P_Erdos412_erdos_412_R1_H1.h1_proof
