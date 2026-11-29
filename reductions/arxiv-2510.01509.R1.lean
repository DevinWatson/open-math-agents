import OMAStatements.S_arxiv_2510_01509
import Mathlib

/-!
# Reduction of arxiv-2510.01509: complete k = 1 proof and upper/lower split for k ≥ 2

Proves the `k = 1` case of `OMA.S_arxiv_2510_01509.main` completely (showing every xor-clique
in `XorVertex n 1` has size at most `n` and constructing a clique of size `n` for `n ≥ 1`),
and reduces `k ≥ 2` to the asymptotic upper bound (`H1`) and lower bound (`H2`).
-/

namespace OMA.R_arxiv_2510_01509_R1

open OMA.S_arxiv_2510_01509

private lemma predicted_one (n : ℕ) : predictedCliqueNumber n 1 = n := by
  simp [predictedCliqueNumber]

private lemma card_one_eq_singleton {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 1) : ∃ a : α, s = {a} :=
  Finset.card_eq_one.mp hs

private lemma singleton_mem_powersetCard {n : ℕ} (a : Fin n) :
    ({a} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 1 := by
  simp

private lemma k1_upper (n : ℕ) (S : Finset (XorVertex n 1)) (hS : IsXorClique S) :
    S.card ≤ n := by
  by_cases hle1 : S.card ≤ 1
  · by_cases hn0 : n = 0
    · subst hn0
      have h0 : S = ∅ := by
        ext v
        have hv1 : v.1.1.card = 1 := (Finset.mem_powersetCard.mp v.1.2).2
        obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < v.1.1.card)
        exact Fin.elim0 a
      simp [h0]
    · omega
  · have hgt1 : 1 < S.card := Nat.lt_of_not_ge hle1
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hu1 : u.1.val.card = 1 := (Finset.mem_powersetCard.mp u.1.2).2
    have hu2 : u.2.val.card = 1 := (Finset.mem_powersetCard.mp u.2.2).2
    have hv1 : v.1.val.card = 1 := (Finset.mem_powersetCard.mp v.1.2).2
    have hv2 : v.2.val.card = 1 := (Finset.mem_powersetCard.mp v.2.2).2
    obtain ⟨u1, hu1_eq⟩ := card_one_eq_singleton hu1
    obtain ⟨u2, hu2_eq⟩ := card_one_eq_singleton hu2
    obtain ⟨v1, hv1_eq⟩ := card_one_eq_singleton hv1
    obtain ⟨v2, hv2_eq⟩ := card_one_eq_singleton hv2
    have hadj := hS u hu v hv huv
    rcases hadj with ⟨hd1, hnd2⟩ | ⟨hd2, hnd1⟩
    · have hu1v1 : u1 ≠ v1 := by
        intro h
        rw [hu1_eq, hv1_eq, h, Finset.disjoint_singleton] at hd1
        exact hd1 rfl
      have hu2v2 : u2 = v2 := by
        rw [hu2_eq, hv2_eq, Finset.disjoint_singleton] at hnd2
        push Not at hnd2
        exact hnd2
      have hconst : ∀ w ∈ S, w.2.val = {u2} := by
        intro w hw
        have hw2 : w.2.val.card = 1 := (Finset.mem_powersetCard.mp w.2.2).2
        obtain ⟨w2, hw2_eq⟩ := card_one_eq_singleton hw2
        rw [hw2_eq]
        by_contra hne
        have hwu : w ≠ u := by
          intro h; subst h; rw [hu2_eq] at hw2_eq
          exact hne hw2_eq.symm
        have hwv : w ≠ v := by
          intro h; subst h; rw [hv2_eq, ← hu2v2] at hw2_eq
          exact hne hw2_eq.symm
        have hw1 : w.1.val.card = 1 := (Finset.mem_powersetCard.mp w.1.2).2
        obtain ⟨w1, hw1_eq⟩ := card_one_eq_singleton hw1
        have hwu_adj := hS w hw u hu hwu
        have hwv_adj := hS w hw v hv hwv
        have hw2_ne : w2 ≠ u2 := fun h => hne (by rw [h])
        have hw2_ne' : w2 ≠ v2 := by rw [← hu2v2]; exact hw2_ne
        have hw1_eq_u1 : w1 = u1 := by
          rcases hwu_adj with ⟨_, hnd⟩ | ⟨_, hnd⟩
          · rw [hw2_eq, hu2_eq, Finset.disjoint_singleton] at hnd
            exact absurd hw2_ne hnd
          · rw [hw1_eq, hu1_eq, Finset.disjoint_singleton] at hnd
            push Not at hnd
            exact hnd
        have hw1_eq_v1 : w1 = v1 := by
          rcases hwv_adj with ⟨_, hnd⟩ | ⟨_, hnd⟩
          · rw [hw2_eq, hv2_eq, Finset.disjoint_singleton] at hnd
            exact absurd hw2_ne' hnd
          · rw [hw1_eq, hv1_eq, Finset.disjoint_singleton] at hnd
            push Not at hnd
            exact hnd
        exact hu1v1 (hw1_eq_u1.symm.trans hw1_eq_v1)
      have hinj : Set.InjOn (fun w : XorVertex n 1 => w.1.val) S := by
        intro a ha b hb hab
        apply Prod.ext
        · exact Subtype.ext hab
        · exact Subtype.ext ((hconst a ha).trans (hconst b hb).symm)
      have hsub : S.image (fun w : XorVertex n 1 => w.1.val) ⊆
          (Finset.univ : Finset (Fin n)).image (fun i : Fin n => ({i} : Finset (Fin n))) := by
        intro s hs
        rw [Finset.mem_image] at hs ⊢
        rcases hs with ⟨w, hw, rfl⟩
        have hw1 : w.1.val.card = 1 := (Finset.mem_powersetCard.mp w.1.2).2
        obtain ⟨w1, hw1_eq⟩ := card_one_eq_singleton hw1
        exact ⟨w1, Finset.mem_univ w1, hw1_eq.symm⟩
      calc S.card = (S.image (fun w : XorVertex n 1 => w.1.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin n)).image (fun i : Fin n => ({i} : Finset (Fin n)))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
    · have hu2v2 : u2 ≠ v2 := by
        intro h
        rw [hu2_eq, hv2_eq, h, Finset.disjoint_singleton] at hd2
        exact hd2 rfl
      have hu1v1 : u1 = v1 := by
        rw [hu1_eq, hv1_eq, Finset.disjoint_singleton] at hnd1
        push Not at hnd1
        exact hnd1
      have hconst : ∀ w ∈ S, w.1.val = {u1} := by
        intro w hw
        have hw1 : w.1.val.card = 1 := (Finset.mem_powersetCard.mp w.1.2).2
        obtain ⟨w1, hw1_eq⟩ := card_one_eq_singleton hw1
        rw [hw1_eq]
        by_contra hne
        have hwu : w ≠ u := by
          intro h; subst h; rw [hu1_eq] at hw1_eq
          exact hne hw1_eq.symm
        have hwv : w ≠ v := by
          intro h; subst h; rw [hv1_eq, ← hu1v1] at hw1_eq
          exact hne hw1_eq.symm
        have hw2 : w.2.val.card = 1 := (Finset.mem_powersetCard.mp w.2.2).2
        obtain ⟨w2, hw2_eq⟩ := card_one_eq_singleton hw2
        have hwu_adj := hS w hw u hu hwu
        have hwv_adj := hS w hw v hv hwv
        have hw1_ne : w1 ≠ u1 := fun h => hne (by rw [h])
        have hw1_ne' : w1 ≠ v1 := by rw [← hu1v1]; exact hw1_ne
        have hw2_eq_u2 : w2 = u2 := by
          rcases hwu_adj with ⟨_, hnd⟩ | ⟨_, hnd⟩
          · rw [hw2_eq, hu2_eq, Finset.disjoint_singleton] at hnd
            push Not at hnd
            exact hnd
          · rw [hw1_eq, hu1_eq, Finset.disjoint_singleton] at hnd
            exact absurd hw1_ne hnd
        have hw2_eq_v2 : w2 = v2 := by
          rcases hwv_adj with ⟨_, hnd⟩ | ⟨_, hnd⟩
          · rw [hw2_eq, hv2_eq, Finset.disjoint_singleton] at hnd
            push Not at hnd
            exact hnd
          · rw [hw1_eq, hv1_eq, Finset.disjoint_singleton] at hnd
            exact absurd hw1_ne' hnd
        exact hu2v2 (hw2_eq_u2.symm.trans hw2_eq_v2)
      have hinj : Set.InjOn (fun w : XorVertex n 1 => w.2.val) S := by
        intro a ha b hb hab
        apply Prod.ext
        · exact Subtype.ext ((hconst a ha).trans (hconst b hb).symm)
        · exact Subtype.ext hab
      have hsub : S.image (fun w : XorVertex n 1 => w.2.val) ⊆
          (Finset.univ : Finset (Fin n)).image (fun i : Fin n => ({i} : Finset (Fin n))) := by
        intro s hs
        rw [Finset.mem_image] at hs ⊢
        rcases hs with ⟨w, hw, rfl⟩
        have hw2 : w.2.val.card = 1 := (Finset.mem_powersetCard.mp w.2.2).2
        obtain ⟨w2, hw2_eq⟩ := card_one_eq_singleton hw2
        exact ⟨w2, Finset.mem_univ w2, hw2_eq.symm⟩
      calc S.card = (S.image (fun w : XorVertex n 1 => w.2.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin n)).image (fun i : Fin n => ({i} : Finset (Fin n)))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n

private lemma k1_lower (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (XorVertex n 1), IsXorClique S ∧ S.card = n := by
  let z : Fin n := ⟨0, by omega⟩
  let f : Fin n → XorVertex n 1 := fun i =>
    (⟨{i}, singleton_mem_powersetCard i⟩, ⟨{z}, singleton_mem_powersetCard z⟩)
  have hfinj : Function.Injective f := by
    intro i j hij
    have h1 : (f i).1.val = (f j).1.val := congrArg (fun x => x.1.val) hij
    exact Finset.singleton_injective h1
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_image] at ha hb
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hab (by rw [h])
    left
    refine ⟨?_, ?_⟩
    · simp [f, hij]
    · simp [f]
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n ≥ N,
    ∀ S : Finset (XorVertex n k), IsXorClique S → S.card ≤ predictedCliqueNumber n k

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n ≥ N,
    ∃ S : Finset (XorVertex n k), IsXorClique S ∧ S.card = predictedCliqueNumber n k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_01509.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    refine ⟨1, fun n hn => ?_⟩
    rw [predicted_one]
    exact ⟨k1_upper n, k1_lower n hn⟩
  · obtain ⟨N₁, hN₁⟩ := h1 k hk2
    obtain ⟨N₂, hN₂⟩ := h2 k hk2
    exact ⟨max N₁ N₂, fun n hn =>
      ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩⟩

end OMA.R_arxiv_2510_01509_R1
