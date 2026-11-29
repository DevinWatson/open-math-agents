import OMAStatements.S_arxiv_2611_29726
import Mathlib

/-!
# Reduction of arxiv-2611.29726: edgeless & complete-graph cases and connectedness split

Proves Schrijver's upper-bound conjecture (`OMA.S_arxiv_2611_29726.main`) unconditionally
for all edgeless graphs (`∀ v, degree G v = 0`, including `n = 0, 1`) and all complete
graphs `G = ⊤` (exact equality via `((c : ℝ) ^ (1 / n)) ^ n = c`), and splits the
remaining graphs (`G ≠ ⊤ ∧ ∃ v, 0 < degree G v`) into `G.Connected` (`H1`) and
`¬ G.Connected` (`H2`).
-/

namespace OMA.R_arxiv_2611_29726_R1

open OMA.S_arxiv_2611_29726

private lemma orientationCount_bot {V : Type} [Finite V] (G : SimpleGraph V)
    (hbot : ∀ v w, ¬ G.Adj v w) : orientationCount G = 1 := by
  unfold orientationCount
  have huniq : Unique { D : V → V → Bool // IsEulerianOrientation G D } :=
    { default := ⟨fun _ _ => false,
        ⟨fun v w => ⟨by simp, fun ⟨hadj, _⟩ => absurd hadj (hbot v w)⟩, fun v => rfl⟩⟩
      uniq := fun ⟨D, hD⟩ => by
        apply Subtype.ext
        ext v w
        cases h : D v w
        · exact h
        · exact absurd ((hD.1 v w).mp h).1 (hbot v w) }
  exact Nat.card_unique

private lemma orientationCount_fin_one :
    orientationCount (⊤ : SimpleGraph (Fin 1)) = 1 :=
  orientationCount_bot _ (fun v w hadj => (SimpleGraph.top_adj v w).mp hadj (Subsingleton.elim v w))

private lemma edgeless_case (n : ℕ) (G : SimpleGraph (Fin n))
    (hzero : ∀ v, degree G v = 0) :
    (orientationCount G : ℝ) ≤
      ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
        (1 / ((degree G v : ℝ) + 1)) := by
  classical
  have hbot : ∀ v w : Fin n, ¬ G.Adj v w := by
    intro v w hadj
    have hpos : 0 < degree G v := by
      unfold degree
      exact Nat.card_pos_iff.mpr ⟨⟨w, hadj⟩, Finite.of_fintype _⟩
    have := hzero v
    omega
  rw [orientationCount_bot G hbot]
  have hrhs : ∀ v : Fin n,
      (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
        (1 / ((degree G v : ℝ) + 1)) = 1 := by
    intro v
    have hv := hzero v
    rw [hv]
    simp [orientationCount_fin_one]
  simp only [Nat.cast_one]
  rw [Finset.prod_congr rfl (fun v _ => hrhs v), Finset.prod_const_one]

private lemma degree_top {n : ℕ} (v : Fin n) : degree (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  unfold degree
  have heq : (⊤ : SimpleGraph (Fin n)).neighborSet v = (({v}ᶜ : Finset (Fin n)) : Set (Fin n)) := by
    ext w
    simp [ne_comm]
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton,
      Fintype.card_fin]

private lemma top_case (n : ℕ) (hn : 1 ≤ n) :
    (orientationCount (⊤ : SimpleGraph (Fin n)) : ℝ) ≤
      ∏ v : Fin n,
        (orientationCount (⊤ : SimpleGraph (Fin (degree (⊤ : SimpleGraph (Fin n)) v + 1))) : ℝ) ^
          (1 / ((degree (⊤ : SimpleGraph (Fin n)) v : ℝ) + 1)) := by
  have hdeg : ∀ v : Fin n, degree (⊤ : SimpleGraph (Fin n)) v + 1 = n := by
    intro v
    rw [degree_top v]
    omega
  have hterm : ∀ v : Fin n,
      (orientationCount (⊤ : SimpleGraph (Fin (degree (⊤ : SimpleGraph (Fin n)) v + 1))) : ℝ) ^
        (1 / ((degree (⊤ : SimpleGraph (Fin n)) v : ℝ) + 1)) =
      (orientationCount (⊤ : SimpleGraph (Fin n)) : ℝ) ^ (1 / (n : ℝ)) := by
    intro v
    rw [hdeg v]
    congr 2
    have hd : (degree (⊤ : SimpleGraph (Fin n)) v : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast hdeg v
    rw [hd]
  rw [Finset.prod_congr rfl (fun v _ => hterm v), Finset.prod_const, Finset.card_fin]
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne',
      Real.rpow_one]

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, Even (degree G v)) → G ≠ ⊤ → (∃ v, 0 < degree G v) → G.Connected →
      (orientationCount G : ℝ) ≤
        ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
          (1 / ((degree G v : ℝ) + 1))

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, Even (degree G v)) → G ≠ ⊤ → (∃ v, 0 < degree G v) → ¬ G.Connected →
      (orientationCount G : ℝ) ≤
        ∏ v, (orientationCount (⊤ : SimpleGraph (Fin (degree G v + 1))) : ℝ) ^
          (1 / ((degree G v : ℝ) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_29726.main := by
  intro h1 h2 n G heven
  by_cases hpos : ∃ v, 0 < degree G v
  · by_cases htop : G = ⊤
    · subst htop
      obtain ⟨v, _⟩ := hpos
      exact top_case n (Fin.pos v)
    · by_cases hconn : G.Connected
      · exact h1 n G heven htop hpos hconn
      · exact h2 n G heven htop hpos hconn
  · push Not at hpos
    exact edgeless_case n G (fun v => Nat.eq_zero_of_le_zero (hpos v))

end OMA.R_arxiv_2611_29726_R1
