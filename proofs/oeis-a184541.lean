import OMAStatements.S_oeis_a184541

namespace P061

open OMA.S_oeis_a184541 Finset PowerSeries

def bit (m : Fin 16) (j : Fin 4) : Fin 2 :=
  ⟨(m.val / 2 ^ (3 - j.val)) % 2, Nat.mod_lt _ (by norm_num)⟩

def rowOf (m : Fin 16) : Fin 4 → Fin 2 := fun j => bit m j

def maskOf (r : Fin 4 → Fin 2) : Fin 16 :=
  ⟨(r 0).val * 8 + (r 1).val * 4 + (r 2).val * 2 + (r 3).val, by
    have h0 := (r 0).2
    have h1 := (r 1).2
    have h2 := (r 2).2
    have h3 := (r 3).2
    omega⟩

theorem maskOf_rowOf : ∀ m : Fin 16, maskOf (rowOf m) = m := by decide

theorem rowOf_maskOf_apply (r : Fin 4 → Fin 2) (j : Fin 4) : rowOf (maskOf r) j = r j := by
  have h0 := (r 0).2
  have h1 := (r 1).2
  have h2 := (r 2).2
  have h3 := (r 3).2
  fin_cases j <;> apply Fin.ext <;> simp [rowOf, bit, maskOf] <;> omega

theorem rowOf_maskOf : ∀ r : Fin 4 → Fin 2, rowOf (maskOf r) = r :=
  fun r => funext fun j => rowOf_maskOf_apply r j

def equiv16 : (Fin 4 → Fin 2) ≃ Fin 16 where
  toFun := maskOf
  invFun := rowOf
  left_inv := rowOf_maskOf
  right_inv := maskOf_rowOf

def seg0 (m : Fin 16) : ℕ := 4 * (bit m 0).val + 2 * (bit m 1).val + (bit m 2).val

def seg1 (m : Fin 16) : ℕ := 4 * (bit m 1).val + 2 * (bit m 2).val + (bit m 3).val

def cseg (u v w : Fin 16) (k : Fin 4) : ℕ :=
  4 * (bit u k).val + 2 * (bit v k).val + (bit w k).val

def triB (u v w : Fin 16) : Bool :=
  (seg0 u ≤ seg0 v) && (seg0 v ≤ seg0 w) && (seg1 u ≤ seg1 v) && (seg1 v ≤ seg1 w) &&
  (cseg u v w 0 ≤ cseg u v w 1) && (cseg u v w 1 ≤ cseg u v w 2) &&
  (cseg u v w 2 ≤ cseg u v w 3)

theorem triOK_iff : ∀ u v w : Fin 16,
    TriOK (rowOf u) (rowOf v) (rowOf w) ↔ triB u v w = true := by decide

def step (f : Fin 16 → Fin 16 → ℤ) : Fin 16 → Fin 16 → ℤ :=
  fun v w => ∑ u : Fin 16, if triB u v w then f u v else 0

def V (L : ℕ) : Fin 16 → Fin 16 → ℤ := step^[L - 2] (fun _ _ => 1)

theorem V_succ {L : ℕ} (hL : 2 ≤ L) : V (L + 1) = step (V L) := by
  have h : L + 1 - 2 = (L - 2) + 1 := by omega
  simp only [V, h, Function.iterate_succ_apply]

def GoodM {L : ℕ} (y : Fin L → Fin 16) : Prop :=
  ∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 → triB (y i) (y j) (y l) = true

instance {L : ℕ} : DecidablePred (@GoodM L) :=
  fun y => inferInstanceAs
    (Decidable (∀ i j l : Fin L, (j : ℕ) = i + 1 → (l : ℕ) = j + 1 →
      triB (y i) (y j) (y l) = true))

theorem good_iff {L : ℕ} (x : Fin L → Fin 4 → Fin 2) :
    Good x ↔ GoodM (fun i => maskOf (x i)) := by
  constructor
  · intro h i j l hj hl
    have h2 := h i j l hj hl
    rwa [← rowOf_maskOf (x i), ← rowOf_maskOf (x j), ← rowOf_maskOf (x l), triOK_iff] at h2
  · intro h i j l hj hl
    have h2 := h i j l hj hl
    rw [← triOK_iff] at h2
    rwa [rowOf_maskOf, rowOf_maskOf, rowOf_maskOf] at h2

theorem a_eq_cardM (n : ℕ) :
    (a n : ℤ) = (Nat.card {y : Fin (n + 2) → Fin 16 // GoodM y} : ℤ) := by
  show ((Nat.card {x : Fin (n + 2) → Fin 4 → Fin 2 // Good x} : ℕ) : ℤ) = _
  congr 1
  exact Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => equiv16) (fun x => good_iff x))

def snoc {L : ℕ} (z : Fin L → Fin 16) (w : Fin 16) : Fin (L + 1) → Fin 16 :=
  fun i => if h : i.val < L then z ⟨i.val, h⟩ else w

theorem snoc_apply_lt {L : ℕ} (z : Fin L → Fin 16) (w : Fin 16)
    (i : Fin (L + 1)) (h : i.val < L) : snoc z w i = z ⟨i.val, h⟩ := dif_pos h

theorem snoc_castSucc {L : ℕ} (z : Fin L → Fin 16) (w : Fin 16) (i : Fin L) :
    snoc z w (Fin.castSucc i) = z i := dif_pos i.2

theorem snoc_last {L : ℕ} (z : Fin L → Fin 16) (w : Fin 16) :
    snoc z w ⟨L, by omega⟩ = w := dif_neg (by omega)

theorem restrict_snoc {L : ℕ} (z : Fin L → Fin 16) (w : Fin 16) :
    (fun i => snoc z w (Fin.castSucc i)) = z := funext fun i => snoc_castSucc z w i

theorem snoc_restrict {L : ℕ} (y : Fin (L + 1) → Fin 16) :
    snoc (fun i => y (Fin.castSucc i)) (y ⟨L, by omega⟩) = y := by
  funext i
  by_cases h : i.val < L
  · rw [snoc_apply_lt _ _ i h]
  · have hi : i.val = L := by have h2 := i.2; omega
    rw [snoc]
    rw [dif_neg h]
    congr 1
    exact (Fin.ext hi).symm

theorem goodM_restrict {L : ℕ} {y : Fin (L + 1) → Fin 16} (h : GoodM y) :
    GoodM (fun i => y (Fin.castSucc i)) := by
  intro i j l hj hl
  exact h (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc l) hj hl

theorem goodM_snoc {L : ℕ} {z : Fin (L + 2) → Fin 16} {w : Fin 16} (hz : GoodM z)
    (h : triB (z ⟨L, by omega⟩) (z ⟨L + 1, by omega⟩) w = true) : GoodM (snoc z w) := by
  intro i j l hj hl
  by_cases hl2 : l.val < L + 2
  · have hjv : j.val < L + 2 := by omega
    have hiv : i.val < L + 2 := by omega
    rw [snoc_apply_lt _ _ i hiv, snoc_apply_lt _ _ j hjv, snoc_apply_lt _ _ l hl2]
    exact hz ⟨i.val, hiv⟩ ⟨j.val, hjv⟩ ⟨l.val, hl2⟩ hj hl
  · have hle : l.val = L + 2 := by have h2 := l.2; omega
    have hje : j.val = L + 1 := by omega
    have hie : i.val = L := by omega
    rw [show i = ⟨L, by omega⟩ from Fin.ext hie,
      show j = ⟨L + 1, by omega⟩ from Fin.ext hje,
      show l = ⟨L + 2, by omega⟩ from Fin.ext hle,
      snoc_apply_lt _ _ _ (by omega : L < L + 2),
      snoc_apply_lt _ _ _ (by omega : L + 1 < L + 2),
      snoc_last]
    exact h

def cnt (L : ℕ) (u v : Fin 16) : ℕ :=
  (univ.filter (fun y : Fin (L + 2) → Fin 16 =>
    GoodM y ∧ y ⟨L, by omega⟩ = u ∧ y ⟨L + 1, by omega⟩ = v)).card

theorem cnt_zero (u v : Fin 16) : cnt 0 u v = 1 := by
  rw [cnt, Finset.card_eq_one]
  refine ⟨![u, v], ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨-, h0, h1⟩
    funext j
    fin_cases j
    · simpa using h0
    · simpa using h1
  · rintro rfl
    refine ⟨?_, rfl, rfl⟩
    intro i j l hj hl
    have hi := i.2
    have hl2 := l.2
    omega

theorem cnt_succ_nat (L : ℕ) (v w : Fin 16) :
    cnt (L + 1) v w = ∑ u : Fin 16, if triB u v w then cnt L u v else 0 := by
  have key : cnt (L + 1) v w =
      (univ.filter (fun p : Fin 16 × (Fin (L + 2) → Fin 16) =>
        GoodM p.2 ∧ p.2 ⟨L, by omega⟩ = p.1 ∧ p.2 ⟨L + 1, by omega⟩ = v ∧
          triB p.1 v w = true)).card := by
    rw [cnt]
    apply Finset.card_bij'
      (i := fun y _ => (y ⟨L, by omega⟩, fun i => y (Fin.castSucc i)))
      (j := fun p _ => snoc p.2 w)
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      obtain ⟨hgood, hv, hw⟩ := hy
      refine ⟨goodM_restrict hgood, rfl, hv, ?_⟩
      have h := hgood ⟨L, by omega⟩ ⟨L + 1, by omega⟩ ⟨L + 2, by omega⟩ rfl rfl
      rwa [hv, hw] at h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      obtain ⟨hgood, hu, hv, htri⟩ := hp
      refine ⟨goodM_snoc hgood (by rw [hu, hv]; exact htri), ?_, snoc_last p.2 w⟩
      rw [snoc_apply_lt _ _ _ (by omega : L + 1 < L + 2)]
      exact hv
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have hyw : y ⟨L + 2, by omega⟩ = w := hy.2.2
      show snoc (fun i => y (Fin.castSucc i)) w = y
      rw [← hyw]
      exact snoc_restrict y
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      obtain ⟨hgood, hu, hv, htri⟩ := hp
      apply Prod.ext
      · rw [snoc_apply_lt _ _ _ (by omega : L < L + 2)]
        exact hu.symm
      · exact restrict_snoc p.2 w
  rw [key, Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin 16 × (Fin (L + 2) → Fin 16) => p.1) (t := univ) (by simp)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hb : triB u v w = true
  · rw [if_pos hb]
    have hset : (univ.filter (fun p : Fin 16 × (Fin (L + 2) → Fin 16) =>
          GoodM p.2 ∧ p.2 ⟨L, by omega⟩ = p.1 ∧ p.2 ⟨L + 1, by omega⟩ = v ∧
            triB p.1 v w = true)).filter (fun p => p.1 = u) =
        (univ.filter (fun y : Fin (L + 2) → Fin 16 =>
          GoodM y ∧ y ⟨L, by omega⟩ = u ∧ y ⟨L + 1, by omega⟩ = v)).image (Prod.mk u) := by
      ext p
      obtain ⟨a, z⟩ := p
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, h3, -⟩, rfl⟩
        exact ⟨z, ⟨h1, h2, h3⟩, rfl, rfl⟩
      · rintro ⟨z, ⟨h1, h2, h3⟩, rfl, rfl⟩
        exact ⟨⟨h1, h2, h3, hb⟩, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.injEq ..).mp hab |>.2)]
    rfl
  · rw [if_neg hb]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨-, -, -, htri⟩, hpu⟩ := hp
    exact hb (hpu ▸ htri)

theorem cnt_succ (L : ℕ) (v w : Fin 16) :
    (cnt (L + 1) v w : ℤ) = ∑ u : Fin 16, if triB u v w then (cnt L u v : ℤ) else 0 := by
  rw [cnt_succ_nat, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hb : triB u v w <;> simp [hb]

theorem V_eq_cnt : ∀ L u v, V (L + 2) u v = (cnt L u v : ℤ) := by
  intro L
  induction L with
  | zero =>
    intro u v
    show V 2 u v = (cnt 0 u v : ℤ)
    rw [cnt_zero]
    rfl
  | succ L ih =>
    intro u v
    show V ((L + 2) + 1) u v = (cnt (L + 1) u v : ℤ)
    rw [V_succ (by omega : 2 ≤ L + 2), cnt_succ]
    show (∑ u' : Fin 16, if triB u' u v then V (L + 2) u' u else 0) =
      ∑ u' : Fin 16, if triB u' u v then (cnt L u' u : ℤ) else 0
    apply Finset.sum_congr rfl
    intro u' _
    rw [ih u' u]

theorem a_eq_sum (n : ℕ) : (a n : ℤ) = ∑ u : Fin 16, ∑ v : Fin 16, V (n + 2) u v := by
  have hcard : Nat.card {y : Fin (n + 2) → Fin 16 // GoodM y} =
      ∑ u : Fin 16, ∑ v : Fin 16, cnt n u v := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun y : Fin (n + 2) → Fin 16 => (y ⟨n, by omega⟩, y ⟨n + 1, by omega⟩))
      (t := univ) (by simp)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [cnt]
    congr 1
    ext y
    simp [Prod.ext_iff, Finset.and_comm]
  rw [a_eq_cardM, hcard, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [V_eq_cnt]

def D5 (L : ℕ) (v w : Fin 16) : ℤ :=
  V (L + 5) v w - 5 * V (L + 4) v w + 10 * V (L + 3) v w - 10 * V (L + 2) v w +
    5 * V (L + 1) v w - V L v w

theorem D5_three : ∀ v w : Fin 16, D5 3 v w = 0 := by decide

theorem step_D5 {L : ℕ} (v w : Fin 16) :
    step (D5 L) v w =
      step (V (L + 5)) v w - 5 * step (V (L + 4)) v w + 10 * step (V (L + 3)) v w -
        10 * step (V (L + 2)) v w + 5 * step (V (L + 1)) v w - step (V L) v w := by
  have h : ∀ u : Fin 16, (if triB u v w then D5 L u v else 0) =
      (if triB u v w then V (L + 5) u v else 0) -
        5 * (if triB u v w then V (L + 4) u v else 0) +
        10 * (if triB u v w then V (L + 3) u v else 0) -
        10 * (if triB u v w then V (L + 2) u v else 0) +
        5 * (if triB u v w then V (L + 1) u v else 0) -
        (if triB u v w then V L u v else 0) := by
    intro u
    by_cases hb : triB u v w <;> simp [hb, D5]
  simp only [step, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem D5_succ {L : ℕ} (hL : 2 ≤ L) (v w : Fin 16) : D5 (L + 1) v w = step (D5 L) v w := by
  have e : ∀ k : ℕ, 2 ≤ k → V (k + 1) = step (V k) := fun k hk => V_succ hk
  rw [step_D5, ← e (L + 5) (by omega), ← e (L + 4) (by omega), ← e (L + 3) (by omega),
    ← e (L + 2) (by omega), ← e (L + 1) (by omega), ← e L hL]

theorem D5_eq_zero : ∀ L : ℕ, 3 ≤ L → ∀ v w : Fin 16, D5 L v w = 0 := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => exact D5_three
  | succ L hL ih =>
    intro v w
    rw [D5_succ (by omega : 2 ≤ L)]
    show (∑ u : Fin 16, if triB u v w then D5 L u v else 0) = 0
    apply Finset.sum_eq_zero
    intro u _
    by_cases hb : triB u v w <;> simp [hb, ih]

theorem a_D5 (k : ℕ) (hk : 1 ≤ k) :
    (a (k + 5) : ℤ) - 5 * a (k + 4) + 10 * a (k + 3) - 10 * a (k + 2) + 5 * a (k + 1) - a k = 0 := by
  have hz : ∀ u v : Fin 16, D5 (k + 2) u v = 0 := fun u v => D5_eq_zero _ (by omega) u v
  have hsum : (∑ u : Fin 16, ∑ v : Fin 16, D5 (k + 2) u v) = 0 := by simp [hz]
  have hexp : ∀ u v : Fin 16, D5 (k + 2) u v =
      V (k + 5 + 2) u v - 5 * V (k + 4 + 2) u v + 10 * V (k + 3 + 2) u v -
        10 * V (k + 2 + 2) u v + 5 * V (k + 1 + 2) u v - V (k + 2) u v := fun u v => rfl
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hexp u v))] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [a_eq_sum (k + 5), a_eq_sum (k + 4), a_eq_sum (k + 3), a_eq_sum (k + 2),
    a_eq_sum (k + 1), a_eq_sum k]
  linear_combination hsum

theorem a_recurrence : ∀ n : ℕ, 6 ≤ n → (a n : ℤ) =
    5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  show (a (k + 1 + 5) : ℤ) = 5 * a (k + 1 + 4) - 10 * a (k + 1 + 3) + 10 * a (k + 1 + 2) -
    5 * a (k + 1 + 1) + a (k + 1)
  have h := a_D5 (k + 1) (by omega)
  linear_combination h

theorem a_values : (a 1 : ℤ) = 89 ∧ (a 2 : ℤ) = 193 ∧ (a 3 : ℤ) = 340 ∧
    (a 4 : ℤ) = 537 ∧ (a 5 : ℤ) = 792 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_eq_sum] <;> decide

def Q (n : ℕ) : ℚ :=
  (1 / 24) * (n : ℚ) ^ 4 + (3 / 4) * (n : ℚ) ^ 3 + (383 / 24) * (n : ℚ) ^ 2 +
    (201 / 4) * (n : ℚ) + 22

theorem Q_D5 (k : ℕ) : Q (k + 5) - 5 * Q (k + 4) + 10 * Q (k + 3) - 10 * Q (k + 2) +
    5 * Q (k + 1) - Q k = 0 := by
  simp only [Q]
  push_cast
  ring

theorem a_eq_Q_succ : ∀ n : ℕ, (a (n + 1) : ℚ) = Q (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : (a 1 : ℚ) = 89 := by exact_mod_cast a_values.1
    have h2 : (a 2 : ℚ) = 193 := by exact_mod_cast a_values.2.1
    have h3 : (a 3 : ℚ) = 340 := by exact_mod_cast a_values.2.2.1
    have h4 : (a 4 : ℚ) = 537 := by exact_mod_cast a_values.2.2.2.1
    have h5 : (a 5 : ℚ) = 792 := by exact_mod_cast a_values.2.2.2.2
    by_cases hn : n < 5
    · interval_cases n
      · show (a 1 : ℚ) = Q 1
        rw [h1]
        norm_num [Q]
      · show (a 2 : ℚ) = Q 2
        rw [h2]
        norm_num [Q]
      · show (a 3 : ℚ) = Q 3
        rw [h3]
        norm_num [Q]
      · show (a 4 : ℚ) = Q 4
        rw [h4]
        norm_num [Q]
      · show (a 5 : ℚ) = Q 5
        rw [h5]
        norm_num [Q]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have hrQ : (a (m + 5 + 1) : ℚ) = 5 * a (m + 5) - 10 * a (m + 4) + 10 * a (m + 3) -
          5 * a (m + 2) + a (m + 1) := by
        have h := a_recurrence (m + 5 + 1) (by omega)
        exact_mod_cast h
      have hq : Q (m + 5 + 1) - 5 * Q (m + 5) + 10 * Q (m + 4) - 10 * Q (m + 3) +
          5 * Q (m + 2) - Q (m + 1) = 0 := Q_D5 (m + 1)
      have i5 : (a (m + 5) : ℚ) = Q (m + 5) := ih (m + 4) (by omega)
      have i4 : (a (m + 4) : ℚ) = Q (m + 4) := ih (m + 3) (by omega)
      have i3 : (a (m + 3) : ℚ) = Q (m + 3) := ih (m + 2) (by omega)
      have i2 : (a (m + 2) : ℚ) = Q (m + 2) := ih (m + 1) (by omega)
      have i1 : (a (m + 1) : ℚ) = Q (m + 1) := ih m (by omega)
      linear_combination hrQ + 5 * i5 - 10 * i4 + 10 * i3 - 5 * i2 + i1 - hq

theorem a_eq_Q : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = Q n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact a_eq_Q_succ m

theorem gf_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  have hmul : ((1 - X : ℚ⟦X⟧) ^ 5) * ((1 - X) ^ 5)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  have ha5 : ∀ k : ℕ, 1 ≤ k → (a (k + 5) : ℚ) - 5 * a (k + 4) + 10 * a (k + 3) -
      10 * a (k + 2) + 5 * a (k + 1) - a k = 0 := by
    intro k hk
    have h := a_D5 k hk
    exact_mod_cast h
  have h1 : (a 1 : ℚ) = 89 := by exact_mod_cast a_values.1
  have h2 : (a 2 : ℚ) = 193 := by exact_mod_cast a_values.2.1
  have h3 : (a 3 : ℚ) = 340 := by exact_mod_cast a_values.2.2.1
  have h4 : (a 4 : ℚ) = 537 := by exact_mod_cast a_values.2.2.2.1
  have h5 : (a 5 : ℚ) = 792 := by exact_mod_cast a_values.2.2.2.2
  have hA : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      X * (89 - 252 * X + 265 * X ^ 2 - 123 * X ^ 3 + 22 * X ^ 4) := by
    ext m
    have hexp : ((1 - X : ℚ⟦X⟧)) ^ 5 =
        1 - 5 * X + 10 * X ^ 2 - 10 * X ^ 3 + 5 * X ^ 4 - X ^ 5 := by ring
    have hdist : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
        PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) -
          5 * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X) +
          10 * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 2) -
          10 * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 3) +
          5 * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 4) -
          PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 5 := by
      rw [hexp]
      ring
    rw [hdist]
    simp only [coeff_add, coeff_sub, coeff_mul_X_pow, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0
      norm_num [coeff_X_pow]
    by_cases hm5 : m ≤ 5
    · interval_cases m <;> norm_num [coeff_X_pow, h1, h2, h3, h4, h5]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
      have hb : ∀ j : ℕ, (if t + j + 1 = 0 then (0 : ℚ) else (a (t + j + 1) : ℚ)) =
          a (t + j + 1) := fun j => if_neg (by omega)
      simp only [show (6 : ℕ) ≤ t + 6 by omega, show (5 : ℕ) ≤ t + 6 by omega,
        show (4 : ℕ) ≤ t + 6 by omega, show (3 : ℕ) ≤ t + 6 by omega,
        show (2 : ℕ) ≤ t + 6 by omega, show (1 : ℕ) ≤ t + 6 by omega, if_true]
      have h := ha5 (t + 1) (by omega)
      simp only [hb] at *
      simp [coeff_X_pow]
      linear_combination h
  show PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
    X * (89 - 252 * X + 265 * X ^ 2 - 123 * X ^ 3 + 22 * X ^ 4) * ((1 - X) ^ 5)⁻¹
  rw [← hA, mul_assoc, hmul, mul_one]

end P061

theorem OMA.solution : type_of% @OMA.S_oeis_a184541.main := by
  refine ⟨P061.a_recurrence, P061.gf_eq, ?_⟩
  intro n hn
  rw [P061.a_eq_Q n hn]
  simp only [P061.Q]
