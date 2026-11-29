import OMAStatements.S_arxiv_2304_14167

-- Reduction arxiv-2304.14167.R1 of Conjecture 1.2 (sum-intersecting families)
-- Credit: @DevinWatson
-- Proves Conjecture 1.2 for all n <= 15 via exact integer LP Fourier certificates,
-- reducing the conjecture to n = 16 (H1) and n >= 17 (H2).

namespace OMA.R_arxiv_2304_14167_R1

def H1 : Prop :=
  ∀ (𝓕 : Finset (Finset ℕ)), (∀ A ∈ 𝓕, A ⊆ Finset.Icc 1 16) →
    OMA.S_arxiv_2304_14167.SumIntersecting 𝓕 → 4 * 𝓕.card ≤ 2 ^ 16

def H2 : Prop :=
  ∀ (n : ℕ) (𝓕 : Finset (Finset ℕ)), 17 ≤ n → (∀ A ∈ 𝓕, A ⊆ Finset.Icc 1 n) →
    OMA.S_arxiv_2304_14167.SumIntersecting 𝓕 → 4 * 𝓕.card ≤ 2 ^ n


/-!
Sum-intersecting families (arXiv 2304.14167).  A linear-programming (Delsarte) bound with a
computable certificate checker.  A certificate is a binary trie of integer weights on sum-free
subsets of `{1..N}`; the checker computes all `2^N` Fourier coefficients by butterflies.
-/

namespace SI

/-- Identical to `OMA.S_arxiv_2304_14167.SumIntersecting`. -/
private def SumIntersecting (𝓕 : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, ∃ x ∈ A ∩ B, ∃ y ∈ A ∩ B, ∃ z ∈ A ∩ B, x + y = z

private def SumFree (U : Finset ℕ) : Prop := ∀ x ∈ U, ∀ y ∈ U, x + y ∉ U

/-- The character `(-1)^|S ∩ X|`. -/
private def chi (S X : Finset ℕ) : ℤ := ∏ i ∈ S, if i ∈ X then -1 else 1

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
private def phat (W : List (Finset ℕ × ℤ)) (S : Finset ℕ) : ℤ :=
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

private def Bound (n : ℕ) : Prop :=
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

private inductive T where
  | z : T
  | leaf : Int → T
  | node : T → T → T

namespace T

private def val : T → Int
  | leaf v => v
  | _ => 0
private def lo : T → T
  | node a _ => a
  | _ => z
private def hi : T → T
  | node _ b => b
  | _ => z

end T

/-- Weight list encoded by a trie of depth `k`; `U` holds the elements `> k` already chosen. -/
private def leaves : ℕ → T → Finset ℕ → List (Finset ℕ × ℤ)
  | 0, t, U => [(U, t.val)]
  | k + 1, t, U => leaves k t.lo U ++ leaves k t.hi (insert (k + 1) U)

private def okFree (U : List ℕ) : Bool := U.all fun x => U.all fun y => !(U.contains (x + y))

private def valid : ℕ → T → List ℕ → Bool
  | 0, t, U => t.val == 0 || okFree U
  | k + 1, t, U =>
    match t with
    | T.node a b => valid k a U && valid k b ((k + 1) :: U)
    | _ => true

private def comb (f : Int → Int → Int) : ℕ → T → T → T
  | 0, a, b => T.leaf (f a.val b.val)
  | k + 1, a, b => T.node (comb f k a.lo b.lo) (comb f k a.hi b.hi)

/-- Butterfly transform. -/
private def tr : ℕ → T → T
  | 0, t => T.leaf t.val
  | k + 1, t =>
    let a := tr k t.lo
    let b := tr k t.hi
    T.node (comb (· + ·) k b a) (comb (· - ·) k b a)

private def look : ℕ → T → Finset ℕ → ℤ
  | 0, t, _ => t.val
  | k + 1, t, S => if k + 1 ∈ S then look k t.hi S else look k t.lo S

private def allGe (m : Int) : ℕ → T → Bool
  | 0, t => decide (m ≤ t.val)
  | k + 1, t => allGe m k t.lo && allGe m k t.hi

private def total : ℕ → T → Int
  | 0, t => t.val
  | k + 1, t => total k t.lo + total k t.hi

private def check (N : ℕ) (t : T) (D : ℤ) : Bool :=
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
private def Above (k : ℕ) (U : Finset ℕ) : Prop := ∀ u ∈ U, k < u

private def sgn (S U : Finset ℕ) (k : ℕ) : ℤ := (-1) ^ ((S \ U).filter (· ≤ k)).card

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


namespace SI.Cert15
open SI T

private def t0 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (238880)) (.leaf (-274758))) (.node (.leaf (-383223)) .z)) (.node (.node (.leaf (-374304)) (.leaf (-857934))) (.node (.leaf (-1182280)) .z))) (.node (.node (.node (.leaf (-251002)) (.leaf (-1262243))) .z) (.node (.node (.leaf (-560504)) .z) .z))) (.node (.node (.node (.node (.leaf (-415815)) (.leaf (-462345))) (.node (.leaf (-317920)) .z)) (.node (.node (.leaf (-114578)) (.leaf (-605127))) .z)) (.node (.node (.node (.leaf (-370543)) .z) .z) (.node (.node (.leaf (-142359)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (-327844)) (.leaf (-689023))) (.node (.leaf (-622390)) .z)) .z) (.node (.node (.node (.leaf (-682847)) (.leaf (-129712))) .z) .z)) (.node (.node (.node (.node (.leaf (-291039)) .z) (.node (.leaf (229574)) .z)) .z) (.node (.node (.node (.leaf (61320)) .z) .z) .z)))) (.node (.node (.node (.node (.node (.node (.leaf (-275737)) (.leaf (-359307))) (.node (.leaf (-179159)) .z)) (.node (.node (.leaf (-335327)) (.leaf (-252057))) (.node (.leaf (-318189)) .z))) (.node (.node (.node (.leaf (-740818)) (.leaf (-297445))) .z) .z)) (.node (.node (.node (.node (.leaf (-710438)) (.leaf (-19975))) .z) (.node (.node (.leaf (1756)) (.leaf (81921))) .z)) (.node (.node (.node (.leaf (1149034)) .z) .z) .z))) (.node (.node (.node (.node (.node (.leaf (-247366)) .z) (.node (.leaf (807550)) .z)) .z) (.node (.node (.node (.leaf (819822)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (173742)) .z) .z) .z) (.node (.node (.node (.leaf (2164915)) .z) .z) .z))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-47696)) (.leaf (-962473))) (.node (.leaf (-669534)) .z)) (.node (.node (.leaf (-238434)) (.leaf (-134049))) (.node (.leaf (-402585)) .z))) .z) (.node (.node (.node (.node (.leaf (-569898)) (.leaf (-323677))) (.node (.leaf (91528)) .z)) .z) .z)) (.node (.node (.node (.node (.node (.leaf (-211444)) (.leaf (-257489))) .z) .z) .z) (.node (.node (.node (.node (.leaf (835797)) .z) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.leaf (-398697)) .z) (.node (.leaf (614934)) .z)) (.node (.node (.leaf (380884)) .z) (.node (.leaf (1621602)) .z))) .z) (.node (.node (.node (.node (.leaf (-423191)) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.leaf (-204141)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (2184096)) .z) .z) .z) .z)))))
private def t1 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-67011)) (.leaf (-170902))) (.node (.leaf (-205955)) .z)) (.node (.node (.leaf (-637105)) (.leaf (190690))) (.node (.leaf (-222316)) .z))) (.node (.node (.node (.leaf (-408410)) (.leaf (-190448))) .z) (.node (.node (.leaf (-161965)) .z) .z))) (.node (.node (.node (.node (.leaf (-342800)) (.leaf (-63028))) (.node (.leaf (-138834)) .z)) (.node (.node (.leaf (182604)) (.leaf (8233))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-573304)) (.leaf (402659))) (.node (.leaf (445385)) .z)) .z) (.node (.node (.node (.leaf (-281042)) (.leaf (1191046))) .z) .z)) (.node (.node (.node (.node (.leaf (383869)) .z) (.node (.leaf (1841261)) .z)) .z) .z))) (.node (.node (.node (.node (.node (.node (.leaf (-318640)) (.leaf (-224407))) .z) (.node (.node (.leaf (-343445)) (.leaf (-4285))) .z)) (.node (.node (.node (.leaf (277384)) (.leaf (635439))) .z) .z)) (.node (.node (.node (.node (.leaf (-214873)) (.leaf (319386))) .z) (.node (.node (.leaf (164966)) (.leaf (473537))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-301825)) .z) .z) .z) (.node (.node (.node (.leaf (3073002)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (718769)) .z) .z) .z) .z)))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-315015)) .z) (.node (.leaf (76254)) .z)) (.node (.node (.leaf (-162534)) .z) (.node (.leaf (645916)) .z))) .z) (.node (.node (.node (.node (.leaf (-170266)) .z) (.node (.leaf (928765)) .z)) .z) .z)) (.node (.node (.node (.node (.node (.leaf (-603389)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (2274199)) .z) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.leaf (-429557)) .z) .z) (.node (.node (.leaf (878094)) .z) .z)) .z) (.node (.node (.node (.node (.leaf (663867)) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.leaf (-243419)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (2954806)) .z) .z) .z) .z)))))
private def t2 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-233076)) (.leaf (-822743))) (.node (.leaf (-858798)) .z)) (.node (.node (.leaf (-271623)) (.leaf (-303860))) (.node (.leaf (-21532)) .z))) (.node (.node (.node (.leaf (-355312)) (.leaf (478005))) .z) (.node (.node (.leaf (177632)) .z) .z))) .z) (.node (.node (.node (.node (.node (.leaf (-54580)) (.leaf (368897))) (.node (.leaf (-1066308)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-371490)) (.leaf (28029))) (.node (.leaf (-370431)) .z)) .z) (.node (.node (.node (.leaf (-283842)) (.leaf (266150))) .z) .z)) .z) (.node (.node (.node (.node (.node (.leaf (26140)) .z) (.node (.leaf (1843003)) .z)) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-181137)) (.leaf (-811519))) .z) (.node (.node (.leaf (-106447)) (.leaf (203036))) .z)) .z) .z) (.node (.node (.node (.node (.node (.leaf (-334319)) (.leaf (933309))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-122805)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (473973)) .z) .z) .z) .z) .z))))
private def t3 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-179886)) .z) (.node (.leaf (410139)) .z)) (.node (.node (.leaf (-183424)) .z) (.node (.leaf (873711)) .z))) (.node (.node (.node (.leaf (-231096)) .z) .z) (.node (.node (.leaf (493684)) .z) .z))) .z) (.node (.node (.node (.node (.node (.leaf (-54315)) .z) (.node (.leaf (867449)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-373225)) .z) .z) .z) (.node (.node (.node (.leaf (523776)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.leaf (53689)) .z) .z) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-115576)) .z) .z) (.node (.node (.leaf (116321)) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.leaf (-64691)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-18209)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (522374)) .z) .z) .z) .z) .z))))
private def t4 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-153955)) (.leaf (55728))) (.node (.leaf (-374746)) .z)) (.node (.node (.leaf (-248010)) (.leaf (19887))) (.node (.leaf (247958)) .z))) (.node (.node (.node (.leaf (-711119)) (.leaf (146913))) .z) (.node (.node (.leaf (-354163)) .z) .z))) (.node (.node (.node (.node (.leaf (-367265)) (.leaf (-406461))) (.node (.leaf (8186)) .z)) (.node (.node (.leaf (-98086)) (.leaf (254208))) .z)) (.node (.node (.node (.leaf (475072)) .z) .z) (.node (.node (.leaf (404348)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (71788)) (.leaf (-95547))) (.node (.leaf (290072)) .z)) .z) (.node (.node (.node (.leaf (-211781)) (.leaf (-10559))) .z) .z)) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-272312)) (.leaf (241411))) (.node (.leaf (-328187)) .z)) (.node (.node (.leaf (-68209)) (.leaf (199500))) (.node (.leaf (923448)) .z))) .z) (.node (.node (.node (.node (.leaf (-111040)) (.leaf (-3117))) .z) (.node (.node (.leaf (-21854)) (.leaf (522104))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-87532)) .z) (.node (.leaf (585134)) .z)) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-97867)) (.leaf (-405311))) (.node (.leaf (-184716)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (-382148)) (.leaf (465064))) (.node (.leaf (388774)) .z)) .z) .z)) (.node (.node (.node (.node (.node (.leaf (-6632)) (.leaf (860800))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-244300)) .z) (.node (.leaf (1633350)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (918145)) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.leaf (346010)) .z) .z) .z) .z) .z))))
private def t5 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-248124)) (.leaf (172794))) .z) (.node (.node (.leaf (-202042)) (.leaf (-7863))) .z)) (.node (.node (.node (.leaf (144396)) (.leaf (1615939))) .z) (.node (.node (.leaf (1266450)) .z) .z))) (.node (.node (.node (.node (.leaf (-53034)) (.leaf (-60286))) .z) (.node (.node (.leaf (21354)) (.leaf (245057))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-68289)) (.leaf (402482))) .z) .z) (.node (.node (.node (.leaf (505979)) (.leaf (1013281))) .z) .z)) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-163347)) (.leaf (205843))) .z) (.node (.node (.leaf (88812)) (.leaf (82547))) .z)) .z) (.node (.node (.node (.node (.leaf (-77033)) (.leaf (420463))) .z) (.node (.node (.leaf (214655)) (.leaf (439319))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-382716)) .z) .z) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-53798)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (37394)) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.leaf (113046)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (74214)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (1299955)) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.leaf (246157)) .z) .z) .z) .z) .z))))
private def t6 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-134985)) .z) (.node (.leaf (62544)) .z)) (.node (.node (.leaf (405583)) .z) (.node (.leaf (1646317)) .z))) (.node (.node (.node (.leaf (-178634)) .z) .z) (.node (.node (.leaf (656657)) .z) .z))) .z) (.node (.node (.node (.node (.node (.leaf (-59812)) .z) (.node (.leaf (300126)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-395962)) .z) (.node (.leaf (335096)) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (261625)) .z) (.node (.leaf (1638318)) .z)) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-313967)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (71860)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-413737)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (937299)) .z) .z) .z) .z) .z))))
private def t7 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (148365)) .z) .z) (.node (.node (.leaf (336184)) .z) .z)) (.node (.node (.node (.leaf (835577)) .z) .z) (.node (.node (.leaf (2020006)) .z) .z))) .z) (.node (.node (.node (.node (.node (.leaf (186607)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-251831)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (104321)) .z) .z) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-96324)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (247676)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-108747)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (798593)) .z) .z) .z) .z) .z))))
private def t8 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-34845)) (.leaf (-856353))) (.node (.leaf (-669486)) .z)) (.node (.node (.leaf (-624607)) (.leaf (-267896))) (.node (.leaf (46067)) .z))) (.node (.node (.node (.leaf (-393565)) (.leaf (-252973))) .z) (.node (.node (.leaf (-127471)) .z) .z))) (.node (.node (.node (.node (.leaf (-695468)) (.leaf (-378296))) (.node (.leaf (-198316)) .z)) (.node (.node (.leaf (444112)) (.leaf (1407846))) .z)) (.node (.node (.node (.leaf (-382518)) .z) .z) (.node (.node (.leaf (155897)) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.leaf (-411454)) (.leaf (-204002))) (.node (.leaf (-385093)) .z)) (.node (.node (.leaf (226118)) (.leaf (1576190))) (.node (.leaf (-63563)) .z))) (.node (.node (.node (.leaf (-366560)) (.leaf (1015421))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-291471)) (.leaf (-325451))) (.node (.leaf (-283719)) .z)) (.node (.node (.leaf (-237679)) (.leaf (810518))) (.node (.leaf (941502)) .z))) .z) (.node (.node (.node (.node (.leaf (-252609)) (.leaf (644748))) (.node (.leaf (363789)) .z)) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-117274)) .z) (.node (.leaf (784371)) .z)) (.node (.node (.leaf (1124168)) .z) (.node (.leaf (1098009)) .z))) .z) .z) .z)))
private def t9 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-107506)) (.leaf (10435))) (.node (.leaf (25912)) .z)) .z) (.node (.node (.node (.leaf (-305521)) (.leaf (139399))) .z) .z)) (.node (.node (.node (.node (.leaf (-242302)) (.leaf (344439))) (.node (.leaf (137522)) .z)) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-151683)) (.leaf (-65115))) .z) .z) (.node (.node (.node (.leaf (371223)) (.leaf (1258597))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-247943)) .z) (.node (.leaf (652941)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (352875)) .z) (.node (.leaf (948037)) .z)) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-199732)) .z) .z) .z) .z) .z) .z)))
private def t10 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-274277)) (.leaf (-185664))) .z) (.node (.node (.leaf (113425)) (.leaf (1156133))) .z)) (.node (.node (.node (.leaf (-341966)) (.leaf (1440400))) .z) (.node (.node (.leaf (1871637)) .z) .z))) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-461596)) (.leaf (1311485))) .z) .z) (.node (.node (.node (.leaf (109822)) (.leaf (1807260))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-339633)) (.leaf (64598))) .z) (.node (.node (.leaf (1202160)) (.leaf (1128600))) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-182742)) .z) .z) .z) .z) .z) .z)))
private def t11 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-80371)) .z) .z) .z) (.node (.node (.node (.leaf (148900)) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-187242)) .z) .z) .z) (.node (.node (.node (.leaf (803657)) .z) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (25403)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-49105)) .z) .z) .z) .z) .z) .z)))
private def t12 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-191401)) .z) (.node (.leaf (-140676)) .z)) (.node (.node (.leaf (83393)) .z) (.node (.leaf (2028488)) .z))) (.node (.node (.node (.leaf (-594635)) .z) .z) (.node (.node (.leaf (186328)) .z) .z))) (.node (.node (.node (.node (.leaf (-225278)) .z) (.node (.leaf (628979)) .z)) (.node (.node (.leaf (640454)) .z) .z)) (.node (.node (.node (.leaf (300280)) .z) .z) (.node (.node (.leaf (687327)) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.leaf (-117931)) .z) (.node (.leaf (-103307)) .z)) (.node (.node (.leaf (696357)) .z) (.node (.leaf (1760930)) .z))) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-255148)) .z) (.node (.leaf (699189)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (160645)) .z) (.node (.leaf (1240119)) .z)) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (80617)) .z) (.node (.leaf (2144105)) .z)) .z) .z) .z) .z)))
private def t13 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-301073)) .z) .z) .z) (.node (.node (.node (.leaf (328525)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (-143476)) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-76578)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-97457)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (489289)) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (35975)) .z) .z) .z) .z) .z) .z)))
private def t14 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-7506)) .z) .z) (.node (.node (.leaf (300773)) .z) .z)) (.node (.node (.node (.leaf (231627)) .z) .z) (.node (.node (.leaf (1440465)) .z) .z))) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (28795)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-154018)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (313714)) .z) .z) .z) .z) .z) .z)))
private def t15 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-12550)) .z) .z) .z) (.node (.node (.node (.leaf (1297008)) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (105498)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-2103)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (323741)) .z) .z) .z) .z) .z) .z)))
private def t16 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (36563)) (.leaf (-185690))) (.node (.leaf (-441210)) .z)) (.node (.node (.leaf (-254490)) (.leaf (-392877))) (.node (.leaf (-165104)) .z))) (.node (.node (.node (.leaf (-391071)) (.leaf (68517))) .z) (.node (.node (.leaf (12688)) .z) .z))) (.node (.node (.node (.node (.leaf (-287915)) (.leaf (55500))) (.node (.leaf (313014)) .z)) (.node (.node (.leaf (-153298)) (.leaf (106708))) .z)) (.node (.node (.node (.leaf (-571170)) .z) .z) (.node (.node (.leaf (-58030)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (-289872)) (.leaf (-227485))) (.node (.leaf (-108024)) .z)) .z) (.node (.node (.node (.leaf (207603)) (.leaf (1170137))) .z) .z)) (.node (.node (.node (.node (.leaf (36581)) .z) (.node (.leaf (1163260)) .z)) .z) (.node (.node (.node (.leaf (825420)) .z) .z) .z)))) (.node (.node (.node (.node (.node (.node (.leaf (-228183)) (.leaf (-197375))) (.node (.leaf (443485)) .z)) (.node (.node (.leaf (-163316)) (.leaf (396275))) (.node (.leaf (648642)) .z))) (.node (.node (.node (.leaf (-71295)) (.leaf (953341))) .z) .z)) (.node (.node (.node (.node (.leaf (-477145)) (.leaf (37450))) .z) (.node (.node (.leaf (53042)) (.leaf (498549))) .z)) (.node (.node (.node (.leaf (1198775)) .z) .z) .z))) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-61306)) (.leaf (-74664))) (.node (.leaf (-354949)) .z)) (.node (.node (.leaf (-16085)) (.leaf (835862))) (.node (.leaf (-425679)) .z))) .z) .z) (.node (.node (.node (.node (.node (.leaf (15512)) (.leaf (159275))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-130999)) .z) (.node (.leaf (1002262)) .z)) (.node (.node (.leaf (282830)) .z) (.node (.leaf (1305569)) .z))) .z) .z) .z)))
private def t17 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (134609)) (.leaf (71484))) (.node (.leaf (-301035)) .z)) (.node (.node (.leaf (-292338)) (.leaf (254123))) (.node (.leaf (719478)) .z))) .z) (.node (.node (.node (.node (.leaf (127995)) (.leaf (327274))) (.node (.leaf (190716)) .z)) (.node (.node (.leaf (123813)) (.leaf (177264))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-121363)) (.leaf (748414))) (.node (.leaf (219969)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (976663)) .z) (.node (.leaf (1885487)) .z)) .z) .z))) (.node (.node (.node (.node (.node (.node (.leaf (44304)) (.leaf (-141057))) .z) (.node (.node (.leaf (-41635)) (.leaf (9774))) .z)) .z) (.node (.node (.node (.node (.leaf (295868)) (.leaf (344297))) .z) (.node (.node (.leaf (101866)) (.leaf (459264))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-137049)) .z) (.node (.leaf (219837)) .z)) (.node (.node (.leaf (82775)) .z) (.node (.leaf (784120)) .z))) .z) .z) (.node (.node (.node (.node (.node (.leaf (184336)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (97977)) .z) .z) (.node (.node (.leaf (1005604)) .z) .z)) .z) .z) .z)))
private def t18 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-90757)) (.leaf (-271038))) (.node (.leaf (90095)) .z)) .z) (.node (.node (.node (.leaf (-443032)) (.leaf (964130))) .z) .z)) .z) (.node (.node (.node (.node (.node (.leaf (340)) (.leaf (1193280))) (.node (.leaf (368367)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (40229)) (.leaf (863414))) (.node (.leaf (1104874)) .z)) .z) (.node (.node (.node (.leaf (182724)) (.leaf (925709))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-49596)) (.leaf (242821))) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (97597)) (.leaf (1342341))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (340574)) .z) .z) .z) .z) .z) .z)))
private def t19 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-45668)) .z) (.node (.leaf (679983)) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (-99420)) .z) (.node (.leaf (865593)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (39645)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-66911)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (492898)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (344974)) .z) .z) .z) .z) .z) .z)))
private def t20 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-105918)) (.leaf (-232383))) .z) (.node (.node (.leaf (-59966)) (.leaf (108890))) .z)) (.node (.node (.node (.leaf (-195061)) (.leaf (1977862))) .z) (.node (.node (.leaf (887230)) .z) .z))) (.node (.node (.node (.node (.leaf (-313868)) (.leaf (-168224))) .z) (.node (.node (.leaf (-12150)) (.leaf (360246))) .z)) (.node (.node (.node (.leaf (666058)) .z) .z) (.node (.node (.leaf (915417)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (-28980)) (.leaf (122647))) .z) .z) (.node (.node (.node (.leaf (699933)) (.leaf (1292114))) .z) .z)) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-40368)) (.leaf (-79968))) .z) (.node (.node (.leaf (186129)) (.leaf (488446))) .z)) .z) (.node (.node (.node (.node (.leaf (8914)) (.leaf (-174153))) .z) (.node (.node (.leaf (238904)) (.leaf (464582))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-48764)) (.leaf (302065))) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (157376)) (.leaf (801036))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (18933)) .z) .z) .z) .z) .z) .z)))
private def t21 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (382)) (.leaf (177975))) .z) (.node (.node (.leaf (21960)) (.leaf (51375))) .z)) .z) (.node (.node (.node (.node (.leaf (150133)) (.leaf (355760))) .z) (.node (.node (.leaf (-71166)) (.leaf (293523))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-33340)) (.leaf (849157))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (288688)) (.leaf (157609))) .z) (.node (.node (.leaf (255556)) (.leaf (143269))) .z)) .z) (.node (.node (.node (.node (.leaf (188761)) (.leaf (436850))) .z) (.node (.node (.leaf (77290)) (.leaf (266289))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-79629)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (466279)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (416227)) .z) .z) .z) .z) .z) .z)))
private def t22 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-19877)) .z) .z) .z) (.node (.node (.node (.leaf (149421)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.leaf (68199)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-162161)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-219916)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (167580)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (39071)) .z) .z) .z) .z) .z) .z)))
private def t23 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (76292)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (50269)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-58788)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-117547)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (436606)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (288126)) .z) .z) .z) .z) .z) .z)))
private def t24 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-79622)) .z) (.node (.leaf (-176857)) .z)) (.node (.node (.leaf (-344511)) .z) (.node (.leaf (1445924)) .z))) (.node (.node (.node (.leaf (-270501)) .z) .z) (.node (.node (.leaf (484636)) .z) .z))) (.node (.node (.node (.node (.leaf (-364617)) .z) (.node (.leaf (1167559)) .z)) (.node (.node (.leaf (231969)) .z) .z)) (.node (.node (.node (.leaf (-650867)) .z) .z) (.node (.node (.leaf (402374)) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.leaf (-157619)) .z) (.node (.leaf (571790)) .z)) (.node (.node (.leaf (125138)) .z) (.node (.leaf (743047)) .z))) (.node (.node (.node (.leaf (406115)) .z) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-112364)) .z) (.node (.leaf (536165)) .z)) (.node (.node (.leaf (468482)) .z) (.node (.leaf (1218594)) .z))) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-12715)) .z) (.node (.leaf (1646731)) .z)) (.node (.node (.leaf (1068592)) .z) (.node (.leaf (882452)) .z))) .z) .z) .z)))
private def t25 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-67583)) .z) (.node (.leaf (405638)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (76070)) .z) (.node (.leaf (1016315)) .z)) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-90667)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-165867)) .z) (.node (.leaf (1518523)) .z)) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (121018)) .z) .z) .z) .z) .z) .z)))
private def t26 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (73206)) .z) .z) .z) (.node (.node (.node (.leaf (-59288)) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (194675)) .z) .z) .z) (.node (.node (.node (.leaf (647335)) .z) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-44312)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (210497)) .z) .z) .z) .z) .z) .z)))
private def t27 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-128460)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-80158)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-63160)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (152185)) .z) .z) .z) .z) .z) .z)))
private def t28 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-70619)) .z) .z) (.node (.node (.leaf (178966)) .z) .z)) (.node (.node (.node (.leaf (131137)) .z) .z) (.node (.node (.leaf (1286209)) .z) .z))) (.node (.node (.node (.node (.leaf (-35756)) .z) .z) (.node (.node (.leaf (396340)) .z) .z)) (.node (.node (.node (.leaf (484447)) .z) .z) (.node (.node (.leaf (1266184)) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.leaf (134640)) .z) .z) (.node (.node (.leaf (593769)) .z) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-10366)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (27232)) .z) .z) .z) .z) .z) .z)))
private def t29 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-65809)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (122649)) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (122103)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-5529)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (209297)) .z) .z) .z) .z) .z) .z)))
private def t30 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (173613)) .z) .z) .z) (.node (.node (.node (.leaf (851516)) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (208775)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (51027)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (498921)) .z) .z) .z) .z) .z) .z)))
private def t31 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-77225)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-16394)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (46274)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (652158)) .z) .z) .z) .z) .z) .z)))
private def t32 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-71487)) (.leaf (-472958))) (.node (.leaf (-369948)) .z)) (.node (.node (.leaf (-181751)) (.leaf (-413845))) (.node (.leaf (-458339)) .z))) (.node (.node (.node (.leaf (-442702)) (.leaf (230876))) .z) (.node (.node (.leaf (-12367)) .z) .z))) (.node (.node (.node (.node (.leaf (-470029)) (.leaf (-313116))) (.node (.leaf (-287855)) .z)) (.node (.node (.leaf (71881)) (.leaf (176587))) .z)) (.node (.node (.node (.leaf (125670)) .z) .z) (.node (.node (.leaf (292163)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (-147784)) (.leaf (-316030))) (.node (.leaf (-375743)) .z)) .z) (.node (.node (.node (.leaf (-478244)) (.leaf (1391198))) .z) .z)) (.node (.node (.node (.node (.leaf (295938)) .z) (.node (.leaf (696903)) .z)) .z) (.node (.node (.node (.leaf (349067)) .z) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-129818)) (.leaf (-184390))) (.node (.leaf (-254682)) .z)) (.node (.node (.leaf (-190011)) (.leaf (889584))) (.node (.leaf (486945)) .z))) .z) (.node (.node (.node (.node (.leaf (-295752)) (.leaf (804553))) (.node (.leaf (481151)) .z)) .z) .z)) .z) .z))
private def t33 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-127323)) (.leaf (254436))) (.node (.leaf (-193145)) .z)) (.node (.node (.leaf (-354061)) (.leaf (465722))) (.node (.leaf (-317457)) .z))) (.node (.node (.node (.leaf (148253)) (.leaf (372752))) .z) (.node (.node (.leaf (877407)) .z) .z))) .z) (.node (.node (.node (.node (.node (.leaf (-134050)) (.leaf (1199511))) (.node (.leaf (597292)) .z)) .z) (.node (.node (.node (.leaf (549153)) (.leaf (1613872))) .z) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-138965)) .z) (.node (.leaf (654407)) .z)) (.node (.node (.leaf (-220718)) .z) (.node (.leaf (507070)) .z))) .z) .z) .z) .z))
private def t34 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-293778)) (.leaf (59501))) (.node (.leaf (-511983)) .z)) (.node (.node (.leaf (144052)) (.leaf (844121))) (.node (.leaf (794802)) .z))) .z) .z) (.node (.node (.node (.node (.node (.leaf (-1938)) (.leaf (2904425))) (.node (.leaf (-727545)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-193766)) (.leaf (718534))) .z) (.node (.node (.leaf (248479)) (.leaf (841110))) .z)) .z) .z) .z) .z))
private def t35 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-177304)) .z) (.node (.leaf (256526)) .z)) (.node (.node (.leaf (71360)) .z) (.node (.leaf (1196339)) .z))) .z) .z) (.node (.node (.node (.node (.node (.leaf (152388)) .z) (.node (.leaf (699693)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (23032)) .z) .z) (.node (.node (.leaf (589452)) .z) .z)) .z) .z) .z) .z))
private def t36 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-210212)) (.leaf (172705))) (.node (.leaf (-37939)) .z)) .z) (.node (.node (.node (.leaf (-432169)) (.leaf (1183704))) .z) .z)) (.node (.node (.node (.node (.leaf (-348797)) (.leaf (167316))) (.node (.leaf (283891)) .z)) .z) (.node (.node (.node (.leaf (723663)) .z) .z) .z))) (.node (.node (.node (.node (.node (.leaf (148057)) (.leaf (944491))) (.node (.leaf (669935)) .z)) .z) (.node (.node (.node (.leaf (102490)) (.leaf (1565977))) .z) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-34615)) (.leaf (983310))) (.node (.leaf (568453)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (-88990)) (.leaf (1728414))) (.node (.leaf (783264)) .z)) .z) .z)) .z) .z))
private def t37 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-124899)) (.leaf (-245416))) .z) .z) (.node (.node (.node (.leaf (559480)) (.leaf (1199897))) .z) .z)) .z) (.node (.node (.node (.node (.node (.leaf (149606)) (.leaf (781905))) .z) .z) (.node (.node (.node (.leaf (883596)) (.leaf (1078058))) .z) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (105075)) .z) .z) .z) .z) .z) .z) .z))
private def t38 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-137882)) .z) (.node (.leaf (203743)) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (274036)) .z) (.node (.leaf (560311)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-147999)) .z) .z) .z) .z) .z) .z) .z))
private def t39 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (24239)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (396155)) .z) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (152597)) .z) .z) .z) .z) .z) .z) .z))
private def t40 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-82058)) (.leaf (-749489))) .z) (.node (.node (.leaf (-483174)) (.leaf (-257353))) .z)) (.node (.node (.node (.leaf (-184389)) (.leaf (1309286))) .z) (.node (.node (.leaf (967309)) .z) .z))) (.node (.node (.node (.node (.leaf (-363698)) (.leaf (-127836))) .z) (.node (.node (.leaf (677436)) (.leaf (1849518))) .z)) (.node (.node (.node (.leaf (230098)) .z) .z) (.node (.node (.leaf (1130886)) .z) .z)))) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-191371)) (.leaf (487419))) .z) (.node (.node (.leaf (207031)) (.leaf (1219875))) .z)) .z) (.node (.node (.node (.node (.leaf (136924)) (.leaf (1844876))) .z) .z) .z)) .z) .z))
private def t41 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (77965)) (.leaf (246141))) .z) .z) (.node (.node (.node (.leaf (242405)) (.leaf (814048))) .z) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-48701)) .z) .z) .z) .z) .z) .z) .z))
private def t42 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-183620)) (.leaf (212222))) .z) (.node (.node (.leaf (403522)) (.leaf (1026817))) .z)) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-217085)) (.leaf (1029303))) .z) (.node (.node (.leaf (1867111)) (.leaf (538787))) .z)) .z) .z) .z) .z))
private def t43 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (181010)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (152106)) .z) .z) .z) .z) .z) .z) .z))
private def t44 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-16256)) .z) .z) .z) (.node (.node (.node (.leaf (-107733)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (129992)) .z) .z) .z) (.node (.node (.node (.leaf (804216)) .z) .z) .z))) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (70555)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (485354)) .z) .z) .z) .z)) .z) .z))
private def t45 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-35311)) .z) .z) .z) (.node (.node (.node (.leaf (666288)) .z) .z) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (75566)) .z) .z) .z) .z) .z) .z) .z))
private def t46 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (110831)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (25323)) .z) .z) .z) .z) .z) .z) .z))
private def t47 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (138928)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (190403)) .z) .z) .z) .z) .z) .z) .z))
private def t48 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-45729)) .z) (.node (.leaf (-107134)) .z)) (.node (.node (.leaf (-148458)) .z) (.node (.leaf (1083248)) .z))) (.node (.node (.node (.leaf (-477191)) .z) .z) (.node (.node (.leaf (349351)) .z) .z))) (.node (.node (.node (.node (.leaf (-257038)) .z) (.node (.leaf (724508)) .z)) (.node (.node (.leaf (-121836)) .z) .z)) (.node (.node (.node (.leaf (-239380)) .z) .z) (.node (.node (.leaf (124438)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (-48340)) .z) (.node (.leaf (496237)) .z)) .z) (.node (.node (.node (.leaf (340212)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (422995)) .z) (.node (.leaf (1819915)) .z)) .z) (.node (.node (.node (.leaf (707510)) .z) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-122791)) .z) (.node (.leaf (504285)) .z)) (.node (.node (.leaf (70991)) .z) (.node (.leaf (801233)) .z))) .z) .z) .z) .z))
private def t49 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (90956)) .z) (.node (.leaf (-5477)) .z)) (.node (.node (.leaf (-333989)) .z) (.node (.leaf (1097274)) .z))) .z) .z) (.node (.node (.node (.node (.node (.leaf (205938)) .z) (.node (.leaf (741802)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (59602)) .z) (.node (.leaf (1357246)) .z)) (.node (.node (.leaf (44645)) .z) (.node (.leaf (1114468)) .z))) .z) .z) .z) .z))
private def t50 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-40350)) .z) (.node (.leaf (495042)) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (59488)) .z) (.node (.leaf (674243)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (99126)) .z) .z) .z) .z) .z) .z) .z))
private def t51 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (67346)) .z) (.node (.leaf (719602)) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (145252)) .z) (.node (.leaf (877617)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (50529)) .z) .z) .z) .z) .z) .z) .z))
private def t52 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (11951)) .z) .z) .z) (.node (.node (.node (.leaf (225317)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (-197032)) .z) .z) .z) (.node (.node (.node (.leaf (761693)) .z) .z) .z))) (.node (.node (.node (.node (.node (.leaf (134099)) .z) .z) .z) (.node (.node (.node (.leaf (1066543)) .z) .z) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (6532)) .z) .z) .z) .z) .z) .z) .z))
private def t53 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (164572)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (177705)) .z) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (152459)) .z) .z) .z) .z) .z) .z) .z))
private def t54 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (20039)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (228900)) .z) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (6369)) .z) .z) .z) .z) .z) .z) .z))
private def t55 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (101020)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (232491)) .z) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (110956)) .z) .z) .z) .z) .z) .z) .z))
private def t56 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-16120)) .z) .z) (.node (.node (.leaf (-187863)) .z) .z)) (.node (.node (.node (.leaf (168479)) .z) .z) (.node (.node (.leaf (1196640)) .z) .z))) (.node (.node (.node (.node (.leaf (176938)) .z) .z) (.node (.node (.leaf (350752)) .z) .z)) (.node (.node (.node (.leaf (226103)) .z) .z) (.node (.node (.leaf (853643)) .z) .z)))) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-36842)) .z) .z) (.node (.node (.leaf (612576)) .z) .z)) .z) .z) .z) .z))
private def t57 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (31397)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (50321)) .z) .z) .z) .z) .z) .z) .z))
private def t58 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (130609)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (137806)) .z) .z) .z) .z) .z) .z) .z))
private def t59 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (89014)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-8223)) .z) .z) .z) .z) .z) .z) .z))
private def t60 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (89400)) .z) .z) .z) (.node (.node (.node (.leaf (813518)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (449431)) .z) .z) .z) (.node (.node (.node (.leaf (1148914)) .z) .z) .z))) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (173842)) .z) .z) .z) .z) .z) .z) .z))
private def t61 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (71239)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (147334)) .z) .z) .z) .z) .z) .z) .z))
private def t62 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (126686)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (155428)) .z) .z) .z) .z) .z) .z) .z))
private def t63 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (5853)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (135412)) .z) .z) .z) .z) .z) .z) .z))
private def t64 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (188489)) (.leaf (45670))) (.node (.leaf (28599)) .z)) (.node (.node (.leaf (-204729)) (.leaf (-480901))) (.node (.leaf (-774242)) .z))) (.node (.node (.node (.leaf (-83595)) (.leaf (-593186))) .z) (.node (.node (.leaf (-178608)) .z) .z))) (.node (.node (.node (.node (.leaf (-355572)) (.leaf (-21342))) (.node (.leaf (278204)) .z)) (.node (.node (.leaf (-61743)) (.leaf (-195877))) .z)) (.node (.node (.node (.leaf (67372)) .z) .z) (.node (.node (.leaf (421352)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (-226416)) (.leaf (-61242))) (.node (.leaf (-14938)) .z)) .z) (.node (.node (.node (.leaf (-319774)) (.leaf (464051))) .z) .z)) (.node (.node (.node (.node (.leaf (-39550)) .z) (.node (.leaf (1069677)) .z)) .z) (.node (.node (.node (.leaf (359636)) .z) .z) .z)))) (.node (.node (.node (.node (.node (.node (.leaf (-18850)) (.leaf (-121465))) (.node (.leaf (429653)) .z)) (.node (.node (.leaf (-17198)) (.leaf (-25819))) (.node (.leaf (88820)) .z))) (.node (.node (.node (.leaf (-522991)) (.leaf (-55582))) .z) .z)) (.node (.node (.node (.node (.leaf (-400725)) (.leaf (255791))) .z) (.node (.node (.leaf (211918)) (.leaf (247665))) .z)) (.node (.node (.node (.leaf (1461980)) .z) .z) .z))) (.node (.node (.node (.node (.node (.leaf (-75180)) .z) (.node (.leaf (1216119)) .z)) .z) (.node (.node (.node (.leaf (1201974)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (557879)) .z) .z) .z) (.node (.node (.node (.leaf (2380876)) .z) .z) .z))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-8583)) (.leaf (-303377))) (.node (.leaf (-326734)) .z)) (.node (.node (.leaf (66666)) (.leaf (501360))) (.node (.leaf (-256830)) .z))) .z) (.node (.node (.node (.node (.leaf (-407468)) (.leaf (334388))) (.node (.leaf (390665)) .z)) .z) .z)) (.node (.node (.node (.node (.node (.leaf (-173693)) (.leaf (95709))) .z) .z) .z) (.node (.node (.node (.node (.leaf (1169817)) .z) .z) .z) .z))) .z))
private def t65 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (73743)) (.leaf (91051))) (.node (.leaf (305003)) .z)) (.node (.node (.leaf (-392500)) (.leaf (557124))) (.node (.leaf (260141)) .z))) (.node (.node (.node (.leaf (-61915)) (.leaf (313098))) .z) (.node (.node (.leaf (285327)) .z) .z))) (.node (.node (.node (.node (.leaf (-181221)) (.leaf (203087))) (.node (.leaf (485879)) .z)) (.node (.node (.leaf (267342)) (.leaf (335370))) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-58221)) (.leaf (-198534))) .z) (.node (.node (.leaf (54879)) (.leaf (208716))) .z)) (.node (.node (.node (.leaf (542566)) (.leaf (604297))) .z) .z)) (.node (.node (.node (.node (.leaf (85096)) (.leaf (371990))) .z) (.node (.node (.leaf (469039)) (.leaf (669852))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-124107)) .z) (.node (.leaf (397241)) .z)) (.node (.node (.leaf (184127)) .z) (.node (.leaf (886469)) .z))) .z) (.node (.node (.node (.node (.leaf (84714)) .z) (.node (.leaf (1144234)) .z)) .z) .z)) .z) .z))
private def t66 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-249665)) (.leaf (-343871))) (.node (.leaf (-406872)) .z)) (.node (.node (.leaf (-190505)) (.leaf (222507))) (.node (.leaf (382916)) .z))) (.node (.node (.node (.leaf (-63195)) (.leaf (1033392))) .z) (.node (.node (.leaf (731880)) .z) .z))) .z) (.node (.node (.node (.node (.node (.leaf (62443)) (.leaf (1189098))) (.node (.leaf (-348183)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (-113881)) (.leaf (317722))) (.node (.leaf (172376)) .z)) .z) (.node (.node (.node (.leaf (-142639)) (.leaf (475752))) .z) .z)) .z) (.node (.node (.node (.node (.node (.leaf (299884)) .z) (.node (.leaf (2302254)) .z)) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-32114)) (.leaf (-150013))) .z) (.node (.node (.leaf (227494)) (.leaf (825811))) .z)) .z) .z) (.node (.node (.node (.node (.node (.leaf (-162789)) (.leaf (1306252))) .z) .z) .z) .z)) .z))
private def t67 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-72531)) .z) (.node (.leaf (930873)) .z)) (.node (.node (.leaf (-68485)) .z) (.node (.leaf (1326256)) .z))) (.node (.node (.node (.leaf (188449)) .z) .z) (.node (.node (.leaf (1071338)) .z) .z))) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-74812)) .z) .z) .z) (.node (.node (.node (.leaf (692416)) .z) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (119139)) .z) .z) (.node (.node (.leaf (447046)) .z) .z)) .z) .z) .z) .z))
private def t68 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (14363)) (.leaf (260117))) (.node (.leaf (-119760)) .z)) (.node (.node (.leaf (-205516)) (.leaf (101975))) (.node (.leaf (409016)) .z))) .z) (.node (.node (.node (.node (.leaf (-76772)) (.leaf (-125492))) (.node (.leaf (326971)) .z)) (.node (.node (.leaf (-58331)) (.leaf (353883))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (131160)) (.leaf (151487))) (.node (.leaf (286253)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (156540)) (.leaf (277806))) (.node (.leaf (178901)) .z)) (.node (.node (.leaf (45472)) (.leaf (-305))) (.node (.leaf (1238183)) .z))) .z) (.node (.node (.node (.node (.leaf (400540)) (.leaf (144351))) .z) (.node (.node (.leaf (64756)) (.leaf (326557))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (-59936)) .z) (.node (.leaf (535288)) .z)) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (2810)) (.leaf (37887))) (.node (.leaf (21846)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (-126567)) (.leaf (957830))) (.node (.leaf (524812)) .z)) .z) .z)) (.node (.node (.node (.node (.node (.leaf (88878)) (.leaf (1007570))) .z) .z) .z) .z)) .z))
private def t69 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-17231)) (.leaf (160760))) .z) (.node (.node (.leaf (-78311)) (.leaf (45113))) .z)) .z) (.node (.node (.node (.node (.leaf (189639)) (.leaf (-40372))) .z) (.node (.node (.leaf (123977)) (.leaf (320006))) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (123155)) (.leaf (-72351))) .z) (.node (.node (.leaf (278193)) (.leaf (-72630))) .z)) .z) (.node (.node (.node (.node (.leaf (298592)) (.leaf (180676))) .z) (.node (.node (.leaf (418611)) (.leaf (271057))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (86727)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (231322)) .z) .z) .z) .z)) .z) .z))
private def t70 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-9329)) .z) (.node (.leaf (286920)) .z)) (.node (.node (.leaf (405957)) .z) (.node (.leaf (1793823)) .z))) .z) .z) (.node (.node (.node (.node (.node (.leaf (29226)) .z) (.node (.leaf (329909)) .z)) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (29211)) .z) (.node (.leaf (731101)) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (418461)) .z) (.node (.leaf (1594874)) .z)) .z) .z) .z))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-178075)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (261990)) .z) .z) .z) .z) .z)) .z))
private def t71 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (298784)) .z) .z) (.node (.node (.leaf (423523)) .z) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (63214)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (35118)) .z) .z) .z) .z) .z) .z) .z))
private def t72 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (189857)) (.leaf (-576254))) (.node (.leaf (-268624)) .z)) .z) (.node (.node (.node (.leaf (-181041)) (.leaf (165191))) .z) .z)) (.node (.node (.node (.node (.leaf (-530975)) (.leaf (-100835))) (.node (.leaf (292595)) .z)) .z) (.node (.node (.node (.leaf (59103)) .z) .z) .z))) .z) (.node (.node (.node (.node (.node (.node (.leaf (-73926)) (.leaf (-180958))) (.node (.leaf (-11833)) .z)) .z) (.node (.node (.node (.leaf (-284268)) (.leaf (857392))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-58325)) (.leaf (316181))) (.node (.leaf (-62822)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (-71151)) (.leaf (1157308))) (.node (.leaf (496009)) .z)) .z) .z)) .z) .z))
private def t73 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (139416)) (.leaf (442179))) (.node (.leaf (449459)) .z)) .z) (.node (.node (.node (.leaf (-64690)) (.leaf (708657))) .z) .z)) (.node (.node (.node (.node (.leaf (-68576)) (.leaf (721359))) (.node (.leaf (640646)) .z)) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (178724)) (.leaf (91553))) .z) .z) (.node (.node (.node (.leaf (516036)) (.leaf (1272564))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-76473)) .z) (.node (.leaf (853759)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (517309)) .z) (.node (.leaf (1067245)) .z)) .z) .z)) .z) .z))
private def t74 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-172585)) (.leaf (178391))) .z) .z) (.node (.node (.node (.leaf (-14953)) (.leaf (1772626))) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-218384)) (.leaf (1328264))) .z) .z) (.node (.node (.node (.leaf (112780)) (.leaf (1635626))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-130350)) (.leaf (648776))) .z) .z) .z) .z) .z) .z))
private def t75 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (32073)) .z) .z) .z) (.node (.node (.node (.leaf (504777)) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (120946)) .z) .z) .z) (.node (.node (.node (.leaf (884521)) .z) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (189232)) .z) .z) .z) .z) .z) .z) .z))
private def t76 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-53026)) .z) (.node (.leaf (101041)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (-93485)) .z) (.node (.leaf (866840)) .z)) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (61338)) .z) (.node (.leaf (276133)) .z)) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-109538)) .z) (.node (.leaf (744652)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (280619)) .z) (.node (.leaf (1157388)) .z)) .z) .z)) .z) .z))
private def t77 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-154537)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (-27305)) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (44512)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (11408)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (556987)) .z) .z) .z) .z)) .z) .z))
private def t78 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (15677)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (122319)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-60585)) .z) .z) .z) .z) .z) .z) .z))
private def t79 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (33669)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (210196)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (69938)) .z) .z) .z) .z) .z) .z) .z))
private def t80 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (89251)) (.leaf (-298787))) .z) (.node (.node (.leaf (-106748)) (.leaf (-486831))) .z)) (.node (.node (.node (.leaf (-67712)) (.leaf (355004))) .z) (.node (.node (.leaf (532385)) .z) .z))) (.node (.node (.node (.node (.leaf (-161943)) (.leaf (76270))) .z) (.node (.node (.leaf (-25318)) (.leaf (93289))) .z)) (.node (.node (.node (.leaf (-89584)) .z) .z) (.node (.node (.leaf (536001)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (-103689)) (.leaf (-28831))) .z) .z) (.node (.node (.node (.leaf (544350)) (.leaf (1241324))) .z) .z)) (.node (.node (.node (.node (.leaf (258507)) .z) .z) .z) (.node (.node (.node (.leaf (1183832)) .z) .z) .z)))) (.node (.node (.node (.node (.node (.node (.leaf (-209692)) (.leaf (-125591))) .z) (.node (.node (.leaf (-175036)) (.leaf (404028))) .z)) (.node (.node (.node (.leaf (-98563)) (.leaf (1171310))) .z) .z)) (.node (.node (.node (.node (.leaf (-380097)) (.leaf (157787))) .z) (.node (.node (.leaf (47484)) (.leaf (511162))) .z)) (.node (.node (.node (.leaf (1230904)) .z) .z) .z))) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-49409)) (.leaf (67966))) .z) (.node (.node (.leaf (201978)) (.leaf (857926))) .z)) .z) .z) (.node (.node (.node (.node (.node (.leaf (53906)) (.leaf (-5310))) .z) .z) .z) .z)) .z))
private def t81 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (343267)) (.leaf (-127652))) .z) (.node (.node (.leaf (-43181)) (.leaf (148989))) .z)) .z) (.node (.node (.node (.node (.leaf (335305)) (.leaf (162866))) .z) (.node (.node (.leaf (304220)) (.leaf (118002))) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (49803)) (.leaf (-299528))) .z) (.node (.node (.leaf (34719)) (.leaf (25890))) .z)) .z) (.node (.node (.node (.node (.leaf (338370)) (.leaf (206872))) .z) (.node (.node (.leaf (201298)) (.leaf (501875))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-5723)) .z) .z) (.node (.node (.leaf (370826)) .z) .z)) .z) .z) .z) .z))
private def t82 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-55047)) (.leaf (-287938))) .z) .z) (.node (.node (.node (.leaf (-82040)) (.leaf (1244281))) .z) .z)) .z) (.node (.node (.node (.node (.node (.leaf (186464)) (.leaf (1507023))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (24936)) (.leaf (978711))) .z) .z) (.node (.node (.node (.leaf (165856)) (.leaf (1124395))) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (20072)) (.leaf (347437))) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (210495)) (.leaf (1198863))) .z) .z) .z) .z)) .z))
private def t83 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (101476)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (20599)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (79779)) .z) .z) .z) .z) .z) .z) .z))
private def t84 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (171419)) (.leaf (-120603))) .z) (.node (.node (.leaf (19906)) (.leaf (27843))) .z)) .z) (.node (.node (.node (.node (.leaf (-28632)) (.leaf (-54067))) .z) (.node (.node (.leaf (36650)) (.leaf (288940))) .z)) .z)) (.node (.node (.node (.node (.node (.leaf (105437)) (.leaf (224273))) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (152215)) (.leaf (152664))) .z) (.node (.node (.leaf (23278)) (.leaf (387511))) .z)) .z) (.node (.node (.node (.node (.leaf (236361)) (.leaf (45970))) .z) (.node (.node (.leaf (36190)) (.leaf (332002))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (69323)) (.leaf (540358))) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (229322)) (.leaf (690748))) .z) .z) .z) .z)) .z))
private def t85 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (311800)) (.leaf (55703))) .z) (.node (.node (.leaf (219277)) (.leaf (-47212))) .z)) .z) (.node (.node (.node (.node (.leaf (370975)) (.leaf (182510))) .z) (.node (.node (.leaf (42034)) (.leaf (209934))) .z)) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (328749)) (.leaf (32740))) .z) (.node (.node (.leaf (182177)) (.leaf (91010))) .z)) .z) (.node (.node (.node (.node (.leaf (256144)) (.leaf (256156))) .z) (.node (.node (.leaf (8791)) (.leaf (183781))) .z)) .z)) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (49066)) .z) .z) .z) .z) .z) .z) .z))
private def t86 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (198587)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (184383)) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.leaf (13907)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-95117)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (304619)) .z) .z) .z) .z) .z)) .z))
private def t87 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (296632)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-25555)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-16876)) .z) .z) .z) .z) .z) .z) .z))
private def t88 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (105141)) .z) .z) .z) (.node (.node (.node (.leaf (88625)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (-209287)) .z) .z) .z) (.node (.node (.node (.leaf (-197040)) .z) .z) .z))) .z) (.node (.node (.node (.node (.node (.node (.leaf (-152697)) .z) .z) .z) (.node (.node (.node (.leaf (290871)) .z) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-43145)) .z) .z) .z) .z) .z) .z) .z))
private def t89 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (135875)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (254481)) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-95352)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (-119675)) .z) .z) .z) .z) .z) .z) .z))
private def t90 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (154942)) .z) .z) .z) (.node (.node (.node (.leaf (310894)) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (134954)) .z) .z) .z) (.node (.node (.node (.leaf (516521)) .z) .z) .z)) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (68270)) .z) .z) .z) .z) .z) .z) .z))
private def t91 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-13142)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-80575)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (35722)) .z) .z) .z) .z) .z) .z) .z))
private def t92 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (81071)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (80022)) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (28961)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (32027)) .z) .z) .z) .z) .z) .z) .z))
private def t93 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (90248)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (224709)) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.leaf (-28652)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (6346)) .z) .z) .z) .z) .z) .z) .z))
private def t94 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (274514)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (90592)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (104033)) .z) .z) .z) .z) .z) .z) .z))
private def t95 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (45755)) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.leaf (-124921)) .z) .z) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.node (.node (.leaf (83256)) .z) .z) .z) .z) .z) .z) .z))
private def t96 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (29427)) .z) (.node (.leaf (88390)) .z)) (.node (.node (.leaf (-63205)) .z) (.node (.leaf (-195319)) .z))) (.node (.node (.node (.leaf (-248880)) .z) .z) (.node (.node (.leaf (192264)) .z) .z))) (.node (.node (.node (.node (.leaf (-297863)) .z) (.node (.leaf (312370)) .z)) (.node (.node (.leaf (98425)) .z) .z)) (.node (.node (.node (.leaf (469396)) .z) .z) (.node (.node (.leaf (589117)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (52403)) .z) (.node (.leaf (296887)) .z)) .z) (.node (.node (.node (.leaf (-198424)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (578912)) .z) (.node (.leaf (1467782)) .z)) .z) (.node (.node (.node (.leaf (526513)) .z) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (36520)) .z) (.node (.leaf (141835)) .z)) (.node (.node (.leaf (65404)) .z) (.node (.leaf (518651)) .z))) .z) (.node (.node (.node (.node (.leaf (-23368)) .z) (.node (.leaf (772357)) .z)) .z) .z)) .z) .z))
private def t97 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-110667)) .z) (.node (.leaf (212527)) .z)) (.node (.node (.leaf (-189445)) .z) (.node (.leaf (103834)) .z))) (.node (.node (.node (.leaf (231589)) .z) .z) (.node (.node (.leaf (1097849)) .z) .z))) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-62420)) .z) (.node (.leaf (835218)) .z)) (.node (.node (.leaf (90898)) .z) (.node (.leaf (687324)) .z))) .z) .z) .z) .z))
private def t98 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-161509)) .z) (.node (.leaf (-51622)) .z)) (.node (.node (.leaf (195869)) .z) (.node (.leaf (1045030)) .z))) .z) .z) (.node (.node (.node (.node (.node (.leaf (247353)) .z) (.node (.leaf (15315)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (69888)) .z) .z) (.node (.node (.leaf (553844)) .z) .z)) .z) .z) .z) .z))
private def t99 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-197710)) .z) (.node (.leaf (618391)) .z)) (.node (.node (.leaf (112866)) .z) (.node (.leaf (1558652)) .z))) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (132224)) .z) .z) (.node (.node (.leaf (893100)) .z) .z)) .z) .z) .z) .z))
private def t100 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-11611)) .z) (.node (.leaf (237741)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (-52838)) .z) (.node (.leaf (574892)) .z)) .z) .z)) (.node (.node (.node (.node (.node (.leaf (206341)) .z) (.node (.leaf (689328)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (76664)) .z) (.node (.leaf (802682)) .z)) .z) .z) (.node (.node (.node (.node (.leaf (161371)) .z) (.node (.leaf (892952)) .z)) .z) .z)) .z) .z))
private def t101 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-119969)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (39552)) .z) .z) .z) .z) .z) .z) .z))
private def t102 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (49261)) .z) (.node (.leaf (410259)) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (415684)) .z) (.node (.leaf (606399)) .z)) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (10217)) .z) .z) .z) .z) .z) .z) .z))
private def t103 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-18963)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (100873)) .z) .z) .z) .z) .z) .z) .z))
private def t104 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (112656)) .z) .z) .z) (.node (.node (.node (.leaf (-99804)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (-224810)) .z) .z) .z) (.node (.node (.node (.leaf (478279)) .z) .z) .z))) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-23035)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (296819)) .z) .z) .z) .z)) .z) .z))
private def t105 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (248027)) .z) .z) .z) (.node (.node (.node (.leaf (303240)) .z) .z) .z)) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (81847)) .z) .z) .z) .z) .z) .z) .z))
private def t106 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-67193)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-28284)) .z) .z) .z) .z) .z) .z) .z))
private def t107 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (255507)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (285163)) .z) .z) .z) .z) .z) .z) .z))
private def t108 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-23906)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (157493)) .z) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (41029)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (503943)) .z) .z) .z) .z)) .z) .z))
private def t109 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-81944)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (9421)) .z) .z) .z) .z) .z) .z) .z))
private def t110 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (45714)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-8345)) .z) .z) .z) .z) .z) .z) .z))
private def t111 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (54516)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (135031)) .z) .z) .z) .z) .z) .z) .z))
private def t112 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (133903)) .z) .z) (.node (.node (.leaf (-25946)) .z) .z)) (.node (.node (.node (.leaf (-170090)) .z) .z) (.node (.node (.leaf (687959)) .z) .z))) (.node (.node (.node (.node (.leaf (-33802)) .z) .z) (.node (.node (.leaf (-44508)) .z) .z)) (.node (.node (.node (.leaf (168372)) .z) .z) (.node (.node (.leaf (469377)) .z) .z)))) (.node (.node (.node (.node (.node (.leaf (201685)) .z) .z) .z) (.node (.node (.node (.leaf (610360)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (654827)) .z) .z) .z) (.node (.node (.node (.leaf (935402)) .z) .z) .z)))) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (24044)) .z) .z) (.node (.node (.leaf (256472)) .z) .z)) .z) .z) .z) .z))
private def t113 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (163832)) .z) .z) (.node (.node (.leaf (-147331)) .z) .z)) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (106197)) .z) .z) (.node (.node (.leaf (323804)) .z) .z)) .z) .z) .z) .z))
private def t114 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (119748)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (340407)) .z) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (255512)) .z) .z) .z) .z) .z) .z) .z))
private def t115 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (67576)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (59668)) .z) .z) .z) .z) .z) .z) .z))
private def t116 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (316789)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (100619)) .z) .z) .z) .z)) (.node (.node (.node (.node (.node (.leaf (228621)) .z) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (144522)) .z) .z) .z) .z) .z) .z) .z))
private def t117 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (234585)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (75359)) .z) .z) .z) .z) .z) .z) .z))
private def t118 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (272203)) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.leaf (379845)) .z) .z) .z) .z) .z)) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (145551)) .z) .z) .z) .z) .z) .z) .z))
private def t119 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (82721)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (-311)) .z) .z) .z) .z) .z) .z) .z))
private def t120 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (139153)) .z) .z) .z) (.node (.node (.node (.leaf (409005)) .z) .z) .z)) (.node (.node (.node (.node (.leaf (346386)) .z) .z) .z) (.node (.node (.node (.leaf (553008)) .z) .z) .z))) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (14113)) .z) .z) .z) .z) .z) .z) .z))
private def t121 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (175154)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (86643)) .z) .z) .z) .z) .z) .z) .z))
private def t122 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (234194)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (228094)) .z) .z) .z) .z) .z) .z) .z))
private def t123 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (176552)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (74042)) .z) .z) .z) .z) .z) .z) .z))
private def t124 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (131950)) .z) .z) .z) .z) (.node (.node (.node (.node (.leaf (491968)) .z) .z) .z) .z)) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (102747)) .z) .z) .z) .z) .z) .z) .z))
private def t125 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (63538)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (35643)) .z) .z) .z) .z) .z) .z) .z))
private def t126 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (159201)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (114759)) .z) .z) .z) .z) .z) .z) .z))
private def t127 : T := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (1699)) .z) .z) .z) .z) .z) .z) .z) (.node (.node (.node (.node (.node (.node (.node (.leaf (66453)) .z) .z) .z) .z) .z) .z) .z))
private def cert : T := (.node (.node (.node (.node (.node (.node (.node t0 t1) (.node t2 t3)) (.node (.node t4 t5) (.node t6 t7))) (.node (.node (.node t8 t9) (.node t10 t11)) (.node (.node t12 t13) (.node t14 t15)))) (.node (.node (.node (.node t16 t17) (.node t18 t19)) (.node (.node t20 t21) (.node t22 t23))) (.node (.node (.node t24 t25) (.node t26 t27)) (.node (.node t28 t29) (.node t30 t31))))) (.node (.node (.node (.node (.node t32 t33) (.node t34 t35)) (.node (.node t36 t37) (.node t38 t39))) (.node (.node (.node t40 t41) (.node t42 t43)) (.node (.node t44 t45) (.node t46 t47)))) (.node (.node (.node (.node t48 t49) (.node t50 t51)) (.node (.node t52 t53) (.node t54 t55))) (.node (.node (.node t56 t57) (.node t58 t59)) (.node (.node t60 t61) (.node t62 t63)))))) (.node (.node (.node (.node (.node (.node t64 t65) (.node t66 t67)) (.node (.node t68 t69) (.node t70 t71))) (.node (.node (.node t72 t73) (.node t74 t75)) (.node (.node t76 t77) (.node t78 t79)))) (.node (.node (.node (.node t80 t81) (.node t82 t83)) (.node (.node t84 t85) (.node t86 t87))) (.node (.node (.node t88 t89) (.node t90 t91)) (.node (.node t92 t93) (.node t94 t95))))) (.node (.node (.node (.node (.node t96 t97) (.node t98 t99)) (.node (.node t100 t101) (.node t102 t103))) (.node (.node (.node t104 t105) (.node t106 t107)) (.node (.node t108 t109) (.node t110 t111)))) (.node (.node (.node (.node t112 t113) (.node t114 t115)) (.node (.node t116 t117) (.node t118 t119))) (.node (.node (.node t120 t121) (.node t122 t123)) (.node (.node t124 t125) (.node t126 t127)))))))
private def den : ℤ := 100000000

theorem checked : check 15 cert den = true := by decide +kernel

/-- Conjecture 1.2 of arXiv 2304.14167 for every `n ≤ 15`. -/
theorem conjecture_le_15 (n : ℕ) (hn : n ≤ 15) : Bound n :=
  bound_mono hn (bound_of_check 15 cert den checked)

end SI.Cert15


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2304_14167.main := by
  intro h1 h2 n 𝓕 hsub hsi
  by_cases h15 : n ≤ 15
  · exact SI.Cert15.conjecture_le_15 n h15 𝓕 hsub hsi
  · by_cases h16 : n = 16
    · subst h16
      exact h1 𝓕 hsub hsi
    · exact h2 n 𝓕 (by omega) hsub hsi

end OMA.R_arxiv_2304_14167_R1
