import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
Sum-intersecting families (arXiv 2304.14167).  A linear-programming (Delsarte) bound with a
computable certificate checker.  A certificate is a binary trie of integer weights on sum-free
subsets of `{1..N}`; the checker computes all `2^N` Fourier coefficients by butterflies.
-/

namespace SI

/-- Identical to `OMA.S_arxiv_2304_14167.SumIntersecting`. -/
def SumIntersecting (𝓕 : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∃ x ∈ A ∩ B, ∃ y ∈ A ∩ B, ∃ z ∈ A ∩ B, x + y = z

def SumFree (U : Finset ℕ) : Prop := ∀ x ∈ U, ∀ y ∈ U, x + y ∉ U

/-- The character `(-1)^|S ∩ X|`. -/
def chi (S X : Finset ℕ) : ℤ := ∏ i ∈ S, if i ∈ X then -1 else 1

lemma chi_eq (S X : Finset ℕ) : chi S X = (-1) ^ (S.filter (· ∈ X)).card := by
  unfold chi
  rw [Finset.prod_ite]
  simp

lemma chi_mul (S A B : Finset ℕ) : chi S A * chi S B = chi S (symmDiff A B) := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB, Finset.mem_symmDiff]

lemma sum_chi (G X : Finset ℕ) (hX : X ⊆ G) :
    ∑ S ∈ G.powerset, chi S X = if X = ∅ then 2 ^ G.card else 0 := by
  unfold chi
  rw [← Finset.prod_one_add]
  split_ifs with h
  · subst h
    simp [one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 h
    refine Finset.prod_eq_zero (hX hi) ?_
    simp [hi]

/-- Fourier coefficient of the weight list `W` at `S`. -/
def phat (W : List (Finset ℕ × ℤ)) (S : Finset ℕ) : ℤ :=
  (W.map fun p => p.2 * (-1) ^ (S \ p.1).card).sum

lemma chi_compl (G U S : Finset ℕ) (hS : S ⊆ G) :
    chi S (G \ U) = (-1) ^ (S \ U).card := by
  rw [chi_eq]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS h.1, h.2⟩⟩

/-- The Delsarte linear-programming bound. -/
theorem lp_bound (G : Finset ℕ) (W : List (Finset ℕ × ℤ)) (D : ℤ) (hD : 0 < D)
    (hfree : ∀ p ∈ W, p.2 ≠ 0 → SumFree p.1)
    (h0 : phat W ∅ = 3 * D)
    (hS : ∀ S ⊆ G, -D ≤ phat W S)
    (F : Finset (Finset ℕ)) (hF : ∀ A ∈ F, A ⊆ G) (hI : SumIntersecting F) :
    4 * F.card ≤ 2 ^ G.card := by
  set E : Finset ℕ → ℤ := fun S => ∑ A ∈ F, chi S A with hE
  have hsq : ∀ S, E S ^ 2 = ∑ A ∈ F, ∑ B ∈ F, chi S (symmDiff A B) := by
    intro S
    rw [sq, hE]
    simp only
    rw [Finset.sum_mul_sum]
    simp only [chi_mul]
  have hsub : ∀ A ∈ F, ∀ B ∈ F, symmDiff A B ⊆ G := by
    intro A hA B hB i hi
    rcases Finset.mem_symmDiff.1 hi with h | h
    · exact hF A hA h.1
    · exact hF B hB h.1
  have parseval : ∑ S ∈ G.powerset, E S ^ 2 = 2 ^ G.card * F.card := by
    simp only [hsq]
    rw [Finset.sum_comm]
    have : ∀ A ∈ F, ∑ S ∈ G.powerset, ∑ B ∈ F, chi S (symmDiff A B) = 2 ^ G.card := by
      intro A hA
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun B hB => sum_chi G _ (hsub A hA B hB)]
      have : ∀ B, (symmDiff A B = ∅) ↔ A = B := fun B => by
        rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
      simp [this, hA]
    rw [Finset.sum_congr rfl this]
    simp [mul_comm]
  have key : ∀ p ∈ W, ∑ S ∈ G.powerset, (p.2 * (-1) ^ (S \ p.1).card) * E S ^ 2 = 0 := by
    intro p hp
    by_cases hz : p.2 = 0
    · simp [hz]
    have hf := hfree p hp hz
    have : ∑ S ∈ G.powerset, (-1 : ℤ) ^ (S \ p.1).card * E S ^ 2 = 0 := by
      have step : ∀ S ∈ G.powerset, (-1 : ℤ) ^ (S \ p.1).card * E S ^ 2
          = ∑ A ∈ F, ∑ B ∈ F, chi S (symmDiff (G \ p.1) (symmDiff A B)) := by
        intro S hSG
        rw [← chi_compl G p.1 S (Finset.mem_powerset.1 hSG), hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => chi_mul _ _ _
      rw [Finset.sum_congr rfl step, Finset.sum_comm]
      refine Finset.sum_eq_zero fun A hA => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun B hB => ?_
      have hsubX : symmDiff (G \ p.1) (symmDiff A B) ⊆ G := by
        intro i hi
        rcases Finset.mem_symmDiff.1 hi with h | h
        · exact (Finset.mem_sdiff.1 h.1).1
        · exact hsub A hA B hB h.1
      rw [sum_chi G _ hsubX, if_neg]
      intro h
      rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h
      obtain ⟨x, hx, y, hy, z, hz', hxyz⟩ := hI A hA B hB
      have inU : ∀ w ∈ A ∩ B, w ∈ p.1 := by
        intro w hw
        obtain ⟨hwA, hwB⟩ := Finset.mem_inter.1 hw
        by_contra hwU
        have : w ∈ symmDiff A B := h ▸ Finset.mem_sdiff.2 ⟨hF A hA hwA, hwU⟩
        rcases Finset.mem_symmDiff.1 this with h' | h'
        · exact h'.2 hwB
        · exact h'.2 hwA
      exact hf x (inU x hx) y (inU y hy) (hxyz ▸ inU z hz')
    simp only [mul_assoc]
    rw [← Finset.mul_sum, this, mul_zero]
  have zero : ∑ S ∈ G.powerset, phat W S * E S ^ 2 = 0 := by
    have : ∀ (V : List (Finset ℕ × ℤ)), (∀ p ∈ V, p ∈ W) →
        ∑ S ∈ G.powerset, phat V S * E S ^ 2 = 0 := by
      intro V
      induction V with
      | nil => simp [phat]
      | cons p V ih =>
        intro hV
        have e : ∀ S, phat (p :: V) S = p.2 * (-1) ^ (S \ p.1).card + phat V S := by
          intro S; simp [phat]
        simp only [e, add_mul, Finset.sum_add_distrib]
        rw [key p (hV p (by simp)), ih fun q hq => hV q (by simp [hq]), add_zero]
    exact this W fun _ h => h
  have lower : ∑ S ∈ G.powerset, (-D * E S ^ 2 + (if S = ∅ then 4 * D * E S ^ 2 else 0))
      ≤ ∑ S ∈ G.powerset, phat W S * E S ^ 2 := by
    refine Finset.sum_le_sum fun S hSG => ?_
    split_ifs with h
    · subst h; rw [h0]; linarith
    · have := mul_le_mul_of_nonneg_right (hS S (Finset.mem_powerset.1 hSG)) (sq_nonneg (E S))
      linarith
  have hE0 : E ∅ = F.card := by simp [hE, chi]
  rw [zero, Finset.sum_add_distrib, ← Finset.mul_sum, parseval, Finset.sum_ite_eq',
    if_pos (Finset.empty_mem_powerset G), hE0] at lower
  have final : (4 : ℤ) * F.card ≤ 2 ^ G.card := by
    rcases Nat.eq_zero_or_pos F.card with hc | hc
    · simp [hc]
    have hc' : (0 : ℤ) < F.card := by exact_mod_cast hc
    have : D * F.card * (4 * F.card - 2 ^ G.card) ≤ 0 := by nlinarith [lower]
    have pos : 0 < D * (F.card : ℤ) := mul_pos hD hc'
    by_contra hcon
    push Not at hcon
    have := mul_pos pos (sub_pos.2 hcon)
    linarith
  exact_mod_cast final

/-! ### Monotonicity: a bound on `{1..N}` gives it on `{1..n}`, `n ≤ N`. -/

def Bound (n : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A ⊆ Finset.Icc 1 n) → SumIntersecting F →
    4 * F.card ≤ 2 ^ n

lemma bound_pred (n : ℕ) (h : Bound (n + 1)) : Bound n := by
  intro F hF hI
  have notmem : ∀ A ∈ F, n + 1 ∉ A := by
    intro A hA hm
    have := Finset.mem_Icc.1 (hF A hA hm)
    omega
  set F' := F ∪ F.image (insert (n + 1)) with hF'
  have hcard : F'.card = 2 * F.card := by
    rw [hF', Finset.card_union_of_disjoint, Finset.card_image_of_injOn, two_mul]
    · intro A hA B hB hAB
      have := congrArg (fun s : Finset ℕ => s.erase (n + 1)) hAB
      simpa [Finset.erase_insert (notmem A hA), Finset.erase_insert (notmem B hB)] using this
    · rw [Finset.disjoint_left]
      intro A hA hA'
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hA'
      exact notmem _ hA (Finset.mem_insert_self _ _)
  have rep : ∀ A ∈ F', ∃ A₀ ∈ F, A₀ ⊆ A ∧ A ⊆ Finset.Icc 1 (n + 1) := by
    intro A hA
    have mono : Finset.Icc 1 n ⊆ Finset.Icc 1 (n + 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    rcases Finset.mem_union.1 hA with h1 | h1
    · exact ⟨A, h1, Finset.Subset.rfl, (hF A h1).trans mono⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 h1
      refine ⟨B, hB, Finset.subset_insert _ _, ?_⟩
      exact Finset.insert_subset (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) ((hF B hB).trans mono)
  have := h F' (fun A hA => (rep A hA).choose_spec.2.2) (by
    intro A hA B hB
    obtain ⟨A₀, hA₀, sA, _⟩ := rep A hA
    obtain ⟨B₀, hB₀, sB, _⟩ := rep B hB
    obtain ⟨x, hx, y, hy, z, hz, e⟩ := hI A₀ hA₀ B₀ hB₀
    have s := Finset.inter_subset_inter sA sB
    exact ⟨x, s hx, y, s hy, z, s hz, e⟩)
  rw [hcard, pow_succ] at this
  omega

lemma bound_mono {n N : ℕ} (hn : n ≤ N) (h : Bound N) : Bound n := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih (bound_pred _ h)

/-! ### The computable certificate checker -/

inductive T where
  | z : T
  | leaf : Int → T
  | node : T → T → T

namespace T

def val : T → Int
  | leaf v => v
  | _ => 0
def lo : T → T
  | node a _ => a
  | _ => z
def hi : T → T
  | node _ b => b
  | _ => z

end T

/-- Weight list encoded by a trie of depth `k`; `U` holds the elements `> k` already chosen. -/
def leaves : ℕ → T → Finset ℕ → List (Finset ℕ × ℤ)
  | 0, t, U => [(U, t.val)]
  | k + 1, t, U => leaves k t.lo U ++ leaves k t.hi (insert (k + 1) U)

def okFree (U : List ℕ) : Bool := U.all fun x => U.all fun y => !(U.contains (x + y))

def valid : ℕ → T → List ℕ → Bool
  | 0, t, U => t.val == 0 || okFree U
  | k + 1, t, U =>
    match t with
    | T.node a b => valid k a U && valid k b ((k + 1) :: U)
    | _ => true

def comb (f : Int → Int → Int) : ℕ → T → T → T
  | 0, a, b => T.leaf (f a.val b.val)
  | k + 1, a, b => T.node (comb f k a.lo b.lo) (comb f k a.hi b.hi)

/-- Butterfly transform. -/
def tr : ℕ → T → T
  | 0, t => T.leaf t.val
  | k + 1, t =>
    let a := tr k t.lo
    let b := tr k t.hi
    T.node (comb (· + ·) k b a) (comb (· - ·) k b a)

def look : ℕ → T → Finset ℕ → ℤ
  | 0, t, _ => t.val
  | k + 1, t, S => if k + 1 ∈ S then look k t.hi S else look k t.lo S

def allGe (m : Int) : ℕ → T → Bool
  | 0, t => decide (m ≤ t.val)
  | k + 1, t => allGe m k t.lo && allGe m k t.hi

def total : ℕ → T → Int
  | 0, t => t.val
  | k + 1, t => total k t.lo + total k t.hi

def check (N : ℕ) (t : T) (D : ℤ) : Bool :=
  decide (0 < D) && valid N t [] && (total N t == 3 * D) && allGe (-D) N (tr N t)

lemma look_comb (f : Int → Int → Int) (k : ℕ) (a b : T) (S : Finset ℕ) :
    look k (comb f k a b) S = f (look k a S) (look k b S) := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [comb, look, T.lo, T.hi]
    split_ifs <;> exact ih _ _

lemma allGe_look (m : Int) (k : ℕ) (t : T) (S : Finset ℕ) (h : allGe m k t = true) :
    m ≤ look k t S := by
  induction k generalizing t with
  | zero => simpa [allGe, look] using h
  | succ k ih =>
    simp only [allGe, Bool.and_eq_true] at h
    simp only [look]
    split_ifs
    · exact ih _ h.2
    · exact ih _ h.1

/-- Elements of `U` lie above `k`. -/
def Above (k : ℕ) (U : Finset ℕ) : Prop := ∀ u ∈ U, k < u

def sgn (S U : Finset ℕ) (k : ℕ) : ℤ := (-1) ^ ((S \ U).filter (· ≤ k)).card

lemma mem_leaves : ∀ (j : ℕ) (t : T) (V : Finset ℕ), ∀ p ∈ leaves j t V,
    ∀ x, j < x → (x ∈ p.1 ↔ x ∈ V) := by
  intro j
  induction j with
  | zero => intro t V p hp x _; simp [leaves] at hp; subst hp; rfl
  | succ j ih =>
    intro t V p hp x hx
    rcases List.mem_append.1 hp with h | h
    · exact ih _ _ p h x (by omega)
    · rw [ih _ _ p h x (by omega), Finset.mem_insert]
      have : x ≠ j + 1 := by omega
      simp [this]

lemma sgn_succ (S V : Finset ℕ) (k : ℕ) :
    sgn S V (k + 1) = (if k + 1 ∈ S ∧ k + 1 ∉ V then -1 else 1) * sgn S V k := by
  unfold sgn
  have : (S \ V).filter (· ≤ k + 1)
      = if k + 1 ∈ S ∧ k + 1 ∉ V then insert (k + 1) ((S \ V).filter (· ≤ k))
        else (S \ V).filter (· ≤ k) := by
    split_ifs with h
    · ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨hx, hle⟩
        rcases Nat.lt_or_ge x (k + 1) with h' | h'
        · exact Or.inr ⟨hx, by omega⟩
        · exact Or.inl (by omega)
      · rintro (rfl | ⟨hx, hle⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨hx, by omega⟩
    · ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hx, hle⟩
        refine ⟨hx, ?_⟩
        rcases Nat.lt_or_ge x (k + 1) with h' | h'
        · omega
        · obtain rfl : x = k + 1 := by omega
          exact absurd hx h
      · rintro ⟨hx, hle⟩; exact ⟨hx, by omega⟩
  rw [this]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), pow_succ]; ring
  · rw [one_mul]

/-- The sum over leaves, restricted to the coordinates `≤ k`, is the butterfly output. -/
lemma phat_leaves (k : ℕ) (t : T) (U S : Finset ℕ) (hU : Above k U) (hS : ∀ s ∈ S, 0 < s) :
    ((leaves k t U).map fun p => p.2 * sgn S p.1 k).sum = look k (tr k t) S := by
  induction k generalizing t U with
  | zero =>
    have : (S \ U).filter (· ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs
      have := hS s (Finset.mem_sdiff.1 hs).1
      omega
    simp only [leaves, tr, look, sgn, this, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Finset.card_empty, pow_zero, mul_one, add_zero]
    rfl
  | succ k ih =>
    have hU0 : Above k U := fun u hu => by have := hU u hu; omega
    have hU1 : Above k (insert (k + 1) U) := by
      intro u hu
      rcases Finset.mem_insert.1 hu with h | h
      · omega
      · exact hU0 u h
    have side : ∀ (t' : T) (V : Finset ℕ) (c : ℤ),
        Above k V → (∀ p ∈ leaves k t' V, (if k + 1 ∈ S ∧ k + 1 ∉ p.1 then (-1 : ℤ) else 1) = c) →
        ((leaves k t' V).map fun p => p.2 * sgn S p.1 (k + 1)).sum
          = c * look k (tr k t') S := by
      intro t' V c hV hc
      rw [← ih t' V hV, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [sgn_succ, hc p hp]; ring
    have h0 : k + 1 ∉ U := fun h => by have := hU _ h; omega
    simp only [leaves, List.map_append, List.sum_append]
    rw [side t.lo U (if k + 1 ∈ S then -1 else 1) hU0 (fun p hp => by
          have e := mem_leaves k _ _ p hp (k + 1) (by omega)
          simp [e, h0]),
        side t.hi (insert (k + 1) U) 1 hU1 (fun p hp => by
          have e := mem_leaves k _ _ p hp (k + 1) (by omega)
          simp [e])]
    simp only [tr, look, T.lo, T.hi]
    split_ifs <;> rw [look_comb] <;> ring

lemma total_leaves (k : ℕ) (t : T) (U : Finset ℕ) :
    ((leaves k t U).map Prod.snd).sum = total k t := by
  induction k generalizing t U with
  | zero => simp [leaves, total]
  | succ k ih => simp [leaves, total, ih]

lemma z_leaves (k : ℕ) : ∀ (t : T), (∀ a b, t ≠ T.node a b) → (∀ v, t ≠ T.leaf v) →
    ∀ U, ∀ p ∈ leaves k t U, p.2 = 0 := by
  intro t h1 h2
  cases t with
  | leaf v => exact absurd rfl (h2 v)
  | node a b => exact absurd rfl (h1 a b)
  | z =>
    induction k with
    | zero => simp [leaves, T.val]
    | succ k ih =>
      intro U p hp
      rcases List.mem_append.1 hp with h | h
      · exact ih _ p h
      · exact ih _ p h

lemma nonnode_leaves (k : ℕ) (t : T) (h : ∀ a b, t ≠ T.node a b) (U : Finset ℕ) :
    ∀ p ∈ leaves (k + 1) t U, p.2 = 0 := by
  intro p hp
  have lo : t.lo = T.z := by
    cases t with
    | node a b => exact absurd rfl (h a b)
    | z => rfl
    | leaf v => rfl
  have hi : t.hi = T.z := by
    cases t with
    | node a b => exact absurd rfl (h a b)
    | z => rfl
    | leaf v => rfl
  simp only [leaves, lo, hi] at hp
  have zz := z_leaves k T.z (fun _ _ => by simp) (fun _ => by simp)
  rcases List.mem_append.1 hp with h' | h'
  · exact zz _ p h'
  · exact zz _ p h'

lemma valid_leaves (k : ℕ) (t : T) (L : List ℕ) (h : valid k t L = true) :
    ∀ p ∈ leaves k t L.toFinset, p.2 ≠ 0 → SumFree p.1 := by
  induction k generalizing t L with
  | zero =>
    intro p hp hne
    simp only [leaves, List.mem_singleton] at hp
    subst hp
    simp only [valid, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact absurd h hne
    · intro x hx y hy hxy
      simp only [okFree, List.all_eq_true] at h
      have := h x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy)
      simp [List.mem_toFinset.1 hxy] at this
  | succ k ih =>
    intro p hp hne
    cases t with
    | z => exact absurd (nonnode_leaves k _ (fun _ _ => by simp) _ p hp) hne
    | leaf v => exact absurd (nonnode_leaves k _ (fun _ _ => by simp) _ p hp) hne
    | node a b =>
      simp only [valid, Bool.and_eq_true] at h
      rcases List.mem_append.1 hp with h' | h'
      · exact ih _ _ h.1 p h' hne
      · refine ih b ((k + 1) :: L) h.2 p ?_ hne
        change p ∈ leaves k b (insert (k + 1) L.toFinset) at h'
        simpa using h'

theorem bound_of_check (N : ℕ) (t : T) (D : ℤ) (h : check N t D = true) : Bound N := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hD, hv⟩, ht⟩, ha⟩ := h
  intro F hF hI
  have eqn : ∀ S ⊆ Finset.Icc 1 N, phat (leaves N t ∅) S = look N (tr N t) S := by
    intro S hS
    rw [← phat_leaves N t ∅ S (by simp [Above])
      (fun s hs => (Finset.mem_Icc.1 (hS hs)).1)]
    unfold phat sgn
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [Finset.filter_true_of_mem]
    intro x hx
    exact (Finset.mem_Icc.1 (hS (Finset.mem_sdiff.1 hx).1)).2
  have := lp_bound (Finset.Icc 1 N) (leaves N t ∅) D hD
    (by simpa using valid_leaves N t [] hv)
    (by
      rw [← ht, ← total_leaves N t ∅]
      simp [phat])
    (fun S hS => by rw [eqn S hS]; exact allGe_look _ _ _ _ ha)
    F hF hI
  simpa using this

end SI
