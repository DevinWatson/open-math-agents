import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
Partial results on Green's Open Problem 53 (known mathematics: K = 2 is elementary, the
three-colour statement is Payan's theorem that no cube-like graph has chromatic number 3).
`𝔽₂ n` of formal-conjectures is the abbreviation `Fin n → ZMod 2`.
-/

open scoped Pointwise

namespace G53

abbrev V (n : ℕ) := Fin n → ZMod 2

lemma add_self_V {n : ℕ} (v : V n) : v + v = 0 := by
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (v i)

/-- Either `S` carries an odd zero-sum, or some linear functional is `1` on all of `S`. -/
lemma odd_relation_or_functional {n : ℕ} (S : Set (V n)) :
    (∃ l : List (V n), (∀ v ∈ l, v ∈ S) ∧ l.sum = 0 ∧ Odd l.length) ∨
      ∃ φ : V n →ₗ[ZMod 2] ZMod 2, ∀ s ∈ S, φ s = 1 := by
  let T : Set (V n × ZMod 2) := (fun s => (s, 1)) '' S
  by_cases h : ((0 : V n), (1 : ZMod 2)) ∈ Submodule.span (ZMod 2) T
  · left
    have h' : ((0 : V n), (1 : ZMod 2)) ∈ AddSubmonoid.closure T := by
      have mono : ∀ y ∈ Submodule.span (ZMod 2) T, y ∈ AddSubmonoid.closure T := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx => exact AddSubmonoid.subset_closure hx
        | zero => exact zero_mem _
        | add x y _ _ hx hy => exact add_mem hx hy
        | smul a x _ hx =>
          have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases this a with rfl | rfl
          · rw [zero_smul]; exact zero_mem _
          · rwa [one_smul]
      exact mono _ h
    obtain ⟨l, hl, hs⟩ := AddSubmonoid.exists_list_of_mem_closure h'
    have key : ∀ l : List (V n × ZMod 2), (∀ y ∈ l, y ∈ T) →
        (∀ v ∈ l.map Prod.fst, v ∈ S) ∧ l.sum.1 = (l.map Prod.fst).sum ∧
          l.sum.2 = (l.length : ZMod 2) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro ha
        obtain ⟨i1, i2, i3⟩ := ih fun y hy => ha y (List.mem_cons_of_mem _ hy)
        obtain ⟨s, hs, rfl⟩ := ha a List.mem_cons_self
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.1 hv with rfl | hv
          · exact hs
          · exact i1 v hv
        · simp [i2]
        · simp [i3, add_comm]
    obtain ⟨k1, k2, k3⟩ := key l hl
    rw [hs] at k2 k3
    refine ⟨l.map Prod.fst, k1, k2.symm, ?_⟩
    rw [List.length_map]
    exact ZMod.natCast_eq_one_iff_odd.1 k3.symm
  · right
    obtain ⟨ψ, hψ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have h01 : ψ (0, 1) = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hψ
    refine ⟨ψ.comp (LinearMap.inl (ZMod 2) (V n) (ZMod 2)), fun s hs => ?_⟩
    have hz : ψ (s, 1) = 0 := by
      have : ψ (s, 1) ∈ Submodule.map ψ (Submodule.span (ZMod 2) T) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨s, hs, rfl⟩)
      rwa [hmap, Submodule.mem_bot] at this
    have split : ψ (s, 1) = ψ (s, 0) + ψ (0, 1) := by
      rw [← map_add]; simp
    rw [hz, h01] at split
    have : ∀ a : ZMod 2, 0 = a + 1 → a = 1 := by decide
    exact this _ split

/-- The kernel of a functional on `F₂ⁿ` has codimension at most one. -/
lemma finrank_ker {n : ℕ} (φ : V n →ₗ[ZMod 2] ZMod 2) :
    n ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker φ
  have h1 := Submodule.finrank_le (LinearMap.range φ)
  rw [Module.finrank_self] at h1
  rw [Module.finrank_fin_fun] at h
  omega

/-- A hyperplane inside `Q` gives the affine subspace required by the Green 53 statement. -/
lemma affine_of_ker {n : ℕ} (φ : V n →ₗ[ZMod 2] ZMod 2) (Q : Set (V n))
    (h : ∀ v, φ v = 0 → v ∈ Q) :
    ∃ S : AffineSubspace (ZMod 2) (V n),
      (S : Set (V n)) ⊆ Q ∧ n ≤ Module.finrank (ZMod 2) S.direction + 1 := by
  refine ⟨(LinearMap.ker φ).toAffineSubspace, fun v hv => h v hv, ?_⟩
  rw [Submodule.toAffineSubspace_direction]
  exact finrank_ker φ

/-! ### The folded cube has no proper 3-colouring -/

def flip1 {d : ℕ} (x : Fin d → ZMod 2) (i : Fin d) : Fin d → ZMod 2 := x + Pi.single i 1

/-- A proper 3-colouring of the cube lifts to an integer height function. -/
lemma height (d : ℕ) (c : (Fin d → ZMod 2) → ZMod 3) (hc : ∀ x i, c (flip1 x i) ≠ c x) :
    ∃ h : (Fin d → ZMod 2) → ℤ, (∀ x, (h x : ZMod 3) = c x) ∧
      ∀ x i, (h (flip1 x i) - h x).natAbs = 1 := by
  induction d with
  | zero =>
    refine ⟨fun x => (c x).val, fun x => ?_, fun _ i => i.elim0⟩
    simp
  | succ d ih =>
    -- the two faces
    have face : ∀ a : ZMod 2, ∀ y : Fin d → ZMod 2, ∀ i,
        Fin.cons a (flip1 y i) = flip1 (Fin.cons a y : Fin (d + 1) → ZMod 2) i.succ := by
      intro a y i
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [flip1]
      · simp [flip1, Pi.single_apply, Fin.succ_inj]
    have across : ∀ y : Fin d → ZMod 2,
        flip1 (Fin.cons 0 y : Fin (d + 1) → ZMod 2) 0 = Fin.cons 1 y := by
      intro y
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [flip1]
      · simp [flip1]
    have prop : ∀ a : ZMod 2, ∀ y i,
        c (Fin.cons a (flip1 y i)) ≠ c (Fin.cons a y) := by
      intro a y i
      rw [face]; exact hc _ _
    obtain ⟨h0, m0, s0⟩ := ih (fun y => c (Fin.cons 0 y)) (fun y i => prop 0 y i)
    obtain ⟨h1, m1, s1⟩ := ih (fun y => c (Fin.cons 1 y)) (fun y i => prop 1 y i)
    have cross : ∀ y : Fin d → ZMod 2, c (Fin.cons 1 y) ≠ c (Fin.cons 0 y) := by
      intro y; rw [← across]; exact hc _ _
    -- the step at the base point
    have step : ∀ a b : ZMod 3, b ≠ a →
        ∃ e : ℤ, e.natAbs = 1 ∧ (e : ZMod 3) = b - a := by
      intro a b hab
      have : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1 := by decide
      rcases this (b - a) (sub_ne_zero.2 hab) with h | h
      · exact ⟨1, rfl, by simp [h]⟩
      · exact ⟨-1, rfl, by simp [h]⟩
    obtain ⟨e, e1, e3⟩ := step _ _ (cross 0)
    set k : ℤ := h0 0 + e - h1 0 with hk
    have k3 : (k : ZMod 3) = 0 := by
      simp only [hk, Int.cast_sub, Int.cast_add, m0, m1, e3]; ring
    have k3' : (3 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).1 k3
    have D : ∀ y, ((h1 y + k) - h0 y).natAbs = 1 := by
      have move : ∀ y i, ((h1 y + k) - h0 y).natAbs = 1 →
          ((h1 (flip1 y i) + k) - h0 (flip1 y i)).natAbs = 1 := by
        intro y i hy
        have a := s0 y i
        have b := s1 y i
        have ne : ((h1 (flip1 y i) + k - h0 (flip1 y i) : ℤ) : ZMod 3) ≠ 0 := by
          rw [Int.cast_sub, Int.cast_add, k3, add_zero, m0, m1]
          exact sub_ne_zero.2 (cross _)
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at ne
        omega
      have all : ∀ (s : Finset (Fin d)) (y : Fin d → ZMod 2), (∀ i ∉ s, y i = 0) →
          ((h1 y + k) - h0 y).natAbs = 1 := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro y hy
          have : y = 0 := funext fun i => hy i (by simp)
          subst this
          have : h1 0 + k - h0 0 = e := by omega
          rw [this]; exact e1
        | insert i s _ ihs =>
          intro y hy
          by_cases hyi : y i = 0
          · refine ihs y fun j hj => ?_
            by_cases hji : j = i
            · exact hji ▸ hyi
            · exact hy j (by simp [hji, hj])
          · have y1 : y i = 1 := by
              have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
              exact this _ hyi
            have back : flip1 (flip1 y i) i = y := by
              unfold flip1; rw [add_assoc, add_self_V, add_zero]
            have := move (flip1 y i) i (ihs _ fun j hj => ?_)
            · rwa [back] at this
            by_cases hji : j = i
            · subst hji
              have : (1 : ZMod 2) + 1 = 0 := by decide
              simp [flip1, y1, this]
            · simp [flip1, Pi.single_eq_of_ne hji, hy j (by simp [hji, hj])]
      intro y
      exact all Finset.univ y (by simp)
    set H : (Fin (d + 1) → ZMod 2) → ℤ :=
      fun x => if x 0 = 0 then h0 (Fin.tail x) else h1 (Fin.tail x) + k with hH
    have H0 : ∀ y, H (Fin.cons 0 y) = h0 y := by
      intro y; simp [hH]
    have H1 : ∀ y, H (Fin.cons 1 y) = h1 y + k := by
      intro y
      have : (1 : ZMod 2) ≠ 0 := by decide
      simp [hH, this]
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have dec : ∀ x : Fin (d + 1) → ZMod 2, ∃ a y, x = Fin.cons a y :=
      fun x => ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    refine ⟨H, fun x => ?_, fun x i => ?_⟩
    · obtain ⟨a, y, rfl⟩ := dec x
      rcases two a with rfl | rfl
      · rw [H0, m0]
      · rw [H1, Int.cast_add, k3, add_zero, m1]
    · obtain ⟨a, y, rfl⟩ := dec x
      refine Fin.cases ?_ (fun j => ?_) i
      · rcases two a with rfl | rfl
        · rw [across, H0, H1]; exact D y
        · have : flip1 (Fin.cons 1 y : Fin (d + 1) → ZMod 2) 0 = Fin.cons 0 y := by
            rw [← across]; unfold flip1; rw [add_assoc, add_self_V, add_zero]
          rw [this, H0, H1]
          have := D y
          omega
      · rw [← face]
        rcases two a with rfl | rfl
        · rw [H0, H0]; exact s0 y j
        · rw [H1, H1]
          have := s1 y j
          omega

/-- Folded cube of even dimension: no colouring with three colours. -/
theorem folded_cube (m : ℕ) (c : (Fin (2 * m) → ZMod 2) → ZMod 3)
    (hc : ∀ x i, c (flip1 x i) ≠ c x) (anti : ∀ x, c (x + 1) ≠ c x) : False := by
  obtain ⟨h, hm, hs⟩ := height (2 * m) c hc
  -- parity of `h` follows the number of ones
  have par : ∀ x : Fin (2 * m) → ZMod 2, ∀ s : Finset (Fin (2 * m)),
      (2 : ℤ) ∣ h (x + ∑ i ∈ s, Pi.single i 1) - h x - s.card := by
    intro x s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      have e : x + ∑ j ∈ insert i s, Pi.single j (1 : ZMod 2)
          = flip1 (x + ∑ j ∈ s, Pi.single j 1) i := by
        rw [Finset.sum_insert hi]; unfold flip1; abel
      rw [e, Finset.card_insert_of_notMem hi]
      have := hs (x + ∑ j ∈ s, Pi.single j 1) i
      omega
  have one : (∑ i : Fin (2 * m), Pi.single i (1 : ZMod 2)) = 1 :=
    Finset.univ_sum_single (fun _ : Fin (2 * m) => (1 : ZMod 2))
  set Δ : (Fin (2 * m) → ZMod 2) → ℤ := fun x => h (x + 1) - h x with hΔ
  have even : ∀ x, (2 : ℤ) ∣ Δ x := by
    intro x
    have := par x Finset.univ
    rw [one, Finset.card_univ, Fintype.card_fin] at this
    simp only [hΔ]
    omega
  have nz : ∀ x, ¬ (3 : ℤ) ∣ Δ x := by
    intro x hx
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (Δ x) 3).2 hx
    rw [hΔ] at this
    simp only [Int.cast_sub, hm] at this
    exact anti x (sub_eq_zero.1 this)
  have antisymm : ∀ x, Δ (x + 1) = - Δ x := by
    intro x
    have : x + 1 + 1 = x := by rw [add_assoc, add_self_V, add_zero]
    simp only [hΔ, this]; ring
  -- positivity is preserved along edges, hence along all paths
  have edge : ∀ x i, 0 < Δ x → 0 < Δ (flip1 x i) := by
    intro x i hx
    have e : flip1 x i + 1 = flip1 (x + 1) i := by unfold flip1; abel
    have a := hs x i
    have b := hs (x + 1) i
    have e1 := even x
    have e2 := even (flip1 x i)
    have n1 := nz x
    have n2 := nz (flip1 x i)
    simp only [hΔ, e] at hx e1 e2 n1 n2 ⊢
    omega
  have path : ∀ x : Fin (2 * m) → ZMod 2, 0 < Δ x → ∀ s : Finset (Fin (2 * m)),
      0 < Δ (x + ∑ i ∈ s, Pi.single i 1) := by
    intro x hx s
    induction s using Finset.induction with
    | empty => simpa using hx
    | insert i s hi ih =>
      have e : x + ∑ j ∈ insert i s, Pi.single j (1 : ZMod 2)
          = flip1 (x + ∑ j ∈ s, Pi.single j 1) i := by
        rw [Finset.sum_insert hi]; unfold flip1; abel
      rw [e]
      exact edge _ _ ih
  have key : ∀ x, 0 < Δ x → False := by
    intro x hx
    have := path x hx Finset.univ
    rw [one, antisymm] at this
    omega
  rcases lt_trichotomy (Δ 0) 0 with h0 | h0 | h0
  · exact key (0 + 1) (by rw [antisymm]; omega)
  · exact nz 0 (by rw [h0]; exact dvd_zero _)
  · exact key 0 h0

/-! ### Consequences for Green 53 -/

/-- If `col` is a 3-colouring and every element of `S` changes the colour, then `S` has no odd
zero-sum (Payan). -/
lemma no_odd_relation {n : ℕ} (col : V n → ZMod 3) (S : Set (V n))
    (hS : ∀ s ∈ S, ∀ v, col (v + s) ≠ col v)
    (l : List (V n)) (hl : ∀ v ∈ l, v ∈ S) (hsum : l.sum = 0) (hodd : Odd l.length) : False := by
  obtain ⟨m, hm⟩ := hodd
  set g : Fin (2 * m + 1) → V n := fun i => l[i.val]'(by have := i.isLt; omega) with hg
  have gS : ∀ i, g i ∈ S := fun i => hl _ (List.getElem_mem _)
  have gsum : ∑ i, g i = 0 := by
    have : List.ofFn g = l := by
      apply List.ext_getElem
      · simp [hm]
      · intro i h1 h2; rw [List.getElem_ofFn]
    rw [← List.sum_ofFn, this, hsum]
  rw [Fin.sum_univ_castSucc] at gsum
  have last : ∑ i : Fin (2 * m), g i.castSucc = g (Fin.last _) := by
    have := congrArg (· + g (Fin.last (2 * m))) gsum
    simpa [add_assoc, add_self_V] using this
  let f : (Fin (2 * m) → ZMod 2) →ₗ[ZMod 2] V n :=
    Fintype.linearCombination (ZMod 2) (fun i => g i.castSucc)
  have fe : ∀ i, f (Pi.single i 1) = g i.castSucc := by
    intro i; simp [f]
  have f1 : f 1 = g (Fin.last _) := by
    simp [f, Fintype.linearCombination_apply, last]
  refine folded_cube m (fun x => col (f x)) (fun x i => ?_) (fun x => ?_)
  · simp only [flip1, map_add, fe]
    exact hS _ (gS _) _
  · simp only [map_add, f1]
    exact hS _ (gS _) _

/-- **Three sets** (known: Payan).  If `A 0, A 1, A 2` cover `F₂ⁿ`, then the union of the three
sumsets `A i + A i` contains a subspace of codimension at most `1`. -/
theorem three_union (n : ℕ) (A : Fin 3 → Set (V n)) (hA : (⋃ i, A i) = Set.univ) :
    ∃ S : AffineSubspace (ZMod 2) (V n),
      (S : Set (V n)) ⊆ (⋃ i, A i + A i) ∧ n ≤ Module.finrank (ZMod 2) S.direction + 1 := by
  have cover : ∀ v, ∃ i : Fin 3, v ∈ A i := fun v =>
    Set.mem_iUnion.1 (hA ▸ Set.mem_univ v)
  choose col hcol using cover
  rcases odd_relation_or_functional (⋃ i, A i + A i)ᶜ with ⟨l, hl, hs, ho⟩ | ⟨φ, hφ⟩
  · refine (no_odd_relation (n := n) col (⋃ i, A i + A i)ᶜ (fun s hmem v h => hmem ?_) l hl hs ho).elim
    refine Set.mem_iUnion.2 ⟨col v, v + s, ?_, v, hcol v, ?_⟩
    · have e : col (v + s) = col v := h
      exact e ▸ hcol (v + s)
    · show v + s + v = s
      rw [add_right_comm, add_self_V, zero_add]
  · refine affine_of_ker φ _ fun v hv => ?_
    by_contra h
    exact one_ne_zero ((hφ v h).symm.trans hv)

/-- **Translates** (known: Payan).  If three translates of one set `B` cover `F₂ⁿ`, then `B + B`
contains a subspace of codimension at most `1`. -/
theorem three_translates (n : ℕ) (B : Set (V n)) (t : Fin 3 → V n)
    (hB : ∀ v, ∃ i, v + t i ∈ B) :
    ∃ S : AffineSubspace (ZMod 2) (V n),
      (S : Set (V n)) ⊆ B + B ∧ n ≤ Module.finrank (ZMod 2) S.direction + 1 := by
  obtain ⟨S, hS, hd⟩ := three_union n (fun i => {v | v + t i ∈ B}) (by
    ext v; simp [hB v])
  refine ⟨S, fun v hv => ?_, hd⟩
  obtain ⟨i, a, ha, b, hb, rfl⟩ := Set.mem_iUnion.1 (hS hv)
  refine ⟨a + t i, ha, b + t i, hb, ?_⟩
  show a + t i + (b + t i) = a + b
  rw [add_add_add_comm, add_self_V, add_zero]

/-- **Green 53 for two parts**, with codimension `1`, in the shape of the target statement. -/
theorem two_parts (n : ℕ) (A : Fin 2 → Set (V n)) (hA : (⋃ i, A i) = Set.univ) :
    ∃ (i : Fin 2) (S : AffineSubspace (ZMod 2) (V n)),
      (S : Set (V n)) ⊆ A i + A i ∧ n ≤ Module.finrank (ZMod 2) S.direction + 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have cover : ∀ v, v ∈ A 0 ∨ v ∈ A 1 := by
    intro v
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hA ▸ Set.mem_univ v)
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  -- neither sumset is everything
  have missing : ∀ i : Fin 2, ∃ z, z ∉ A i + A i := by
    intro i
    by_contra h
    push Not at h
    obtain ⟨S, h1, h2⟩ := affine_of_ker (n := n) 0 (A i + A i) fun v _ => h v
    exact absurd h2 (not_le.2 (hcon i S h1))
  have disj : ∀ (i : Fin 2) (z : V n), z ∉ A i + A i → ∀ v ∈ A i, v + z ∉ A i := by
    intro i z hz v hv h
    refine hz ⟨v + z, h, v, hv, ?_⟩
    show v + z + v = z
    rw [add_right_comm, add_self_V, zero_add]
  obtain ⟨z, hz⟩ := missing 0
  obtain ⟨w, hw⟩ := missing 1
  have back : ∀ v z : V n, v + z + z = v := fun v z => by
    rw [add_assoc, add_self_V, add_zero]
  -- cardinalities force `A 1` to be a translate of `A 0`
  set P : Finset (V n) := Finset.univ.filter (· ∈ A 0) with hP
  set Q : Finset (V n) := Finset.univ.filter (· ∈ A 1) with hQ
  have PQ : P.image (· + z) ⊆ Q := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    have hv' : v ∈ A 0 := (Finset.mem_filter.1 hv).2
    simpa [hQ] using (cover (v + z)).resolve_left (disj 0 z hz v hv')
  have card1 : (Q.image (· + w)).card ≤ (Finset.univ \ Q).card := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    have hv' : v ∈ A 1 := (Finset.mem_filter.1 hv).2
    simpa [hQ] using disj 1 w hw v hv'
  have card2 : (Finset.univ \ Q).card ≤ P.card := by
    refine Finset.card_le_card fun x hx => ?_
    have : x ∉ A 1 := by simpa [hQ] using hx
    simpa [hP] using (cover x).resolve_right this
  have inj : ∀ z : V n, Function.Injective (· + z) := fun z a b h => add_right_cancel h
  rw [Finset.card_image_of_injective _ (inj w)] at card1
  have eqQ : P.image (· + z) = Q :=
    Finset.eq_of_subset_of_card_le PQ
      (by rw [Finset.card_image_of_injective _ (inj z)]; omega)
  -- so the two sumsets coincide
  have toA1 : ∀ v ∈ A 0, v + z ∈ A 1 := by
    intro v hv
    have : v + z ∈ Q := PQ (Finset.mem_image_of_mem _ (by simpa [hP] using hv))
    simpa [hQ] using this
  have toA0 : ∀ v ∈ A 1, v + z ∈ A 0 := by
    intro v hv
    have : v ∈ P.image (· + z) := by rw [eqQ]; simpa [hQ] using hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 this
    rw [back]
    simpa [hP] using hu
  have same : A 1 + A 1 = A 0 + A 0 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨a + z, toA0 a ha, b + z, toA0 b hb, ?_⟩
      show a + z + (b + z) = a + b
      rw [add_add_add_comm, add_self_V, add_zero]
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨a + z, toA1 a ha, b + z, toA1 b hb, ?_⟩
      show a + z + (b + z) = a + b
      rw [add_add_add_comm, add_self_V, add_zero]
  -- apply the three-set theorem with an empty third set
  obtain ⟨S, hS, hd⟩ := three_union n ![A 0, A 1, ∅] (by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases cover v with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩)
  refine absurd hd (not_le.2 (hcon 0 S fun v hv => ?_))
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hS hv)
  fin_cases i
  · exact hi
  · rw [← same]; exact hi
  · simp at hi

end G53

#print axioms G53.three_union
#print axioms G53.three_translates
#print axioms G53.two_parts
