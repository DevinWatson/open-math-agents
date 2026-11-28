import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Obstruction for Green's Open Problem 53: colourings computed by a fixed finite automaton that
reads blocks in `F_2^m` (this contains every fixed-gadget lexicographic / colour-twisting
recursion) always have a colour class `A` with `A + A` containing a linear subspace of
codimension bounded independently of the number of blocks.

This is NOT a proof or disproof of Green 53.
-/

open scoped Pointwise

namespace G53A

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {m : ℕ}

abbrev B (m : ℕ) := Fin m → ZMod 2

/-- The transformation of the state set computed by a word of blocks. -/
def ev (T : B m → Function.End Q) (w : List (B m)) : Function.End Q := (w.map T).prod

@[simp] lemma ev_append (T : B m → Function.End Q) (a b : List (B m)) :
    ev T (a ++ b) = ev T a * ev T b := by simp [ev]

@[simp] lemma ev_replicate (T : B m → Function.End Q) (k : ℕ) (z : B m) :
    ev T (List.replicate k z) = T z ^ k := by simp [ev]

lemma ev_flatten_replicate (T : B m → Function.End Q) (k : ℕ) (w : List (B m)) :
    ev T (List.replicate k w).flatten = ev T w ^ k := by
  induction k with
  | zero => simp [ev]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ev_append, ih, pow_succ']

lemma exists_idem_pow {M : Type*} [Monoid M] [Finite M] (g : M) :
    ∃ N, 0 < N ∧ g ^ N * g ^ N = g ^ N := by
  obtain ⟨a, b, hab, h⟩ : ∃ a b : ℕ, a < b ∧ g ^ a = g ^ b := by
    obtain ⟨a, b, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g ^ n)
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨a, b, h', h⟩
    · exact ⟨b, a, h', h.symm⟩
  set p := b - a with hp
  have hp0 : 0 < p := by omega
  have step : ∀ n, a ≤ n → g ^ (n + p) = g ^ n := by
    intro n hn
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e1 : a + c + p = b + c := by omega
    rw [e1, pow_add, pow_add, h]
  have many : ∀ k n, a ≤ n → g ^ (n + k * p) = g ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn
      have e1 : n + (k + 1) * p = (n + k * p) + p := by ring
      rw [e1, step _ (le_trans hn (Nat.le_add_right _ _)), ih n hn]
  refine ⟨(a + 1) * p, Nat.mul_pos (by omega) hp0, ?_⟩
  rw [← pow_add]
  exact many (a + 1) _ (le_trans (by omega) (Nat.le_mul_of_pos_right (a + 1) hp0))

/-- A self-map of `Q` that permutes `I` returns every point of `I` after `(card Q)!` steps. -/
lemma pow_factorial_fix (g : Function.End Q) (I : Finset Q)
    (hm : ∀ x ∈ I, g x ∈ I) (hi : Set.InjOn g (I : Set Q)) (j : ℕ) :
    ∀ r ∈ I, (g ^ ((Fintype.card Q).factorial * j)) r = r := by
  intro r hr
  let σ : I → I := fun x => ⟨g x.1, hm x.1 x.2⟩
  have hσ : Function.Injective σ := by
    intro x y h
    exact Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h))
  let e : Equiv.Perm I := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have he : ∀ (k : ℕ) (x : I), ((e ^ k) x).1 = (g ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ]
      exact ih (e x)
  have hdvd : Fintype.card (Equiv.Perm I) ∣ (Fintype.card Q).factorial := by
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial (by
      rw [Fintype.card_coe]; exact Finset.card_le_univ I)
  have h1 : e ^ ((Fintype.card Q).factorial * j) = 1 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, mul_assoc, pow_mul, pow_card_eq_one, one_pow]
  have h2 := he ((Fintype.card Q).factorial * j) ⟨r, hr⟩
  rw [h1] at h2
  exact h2.symm

/-- Core combinatorial statement, with all constants depending only on the gadget `T`. -/
theorem core (T : B m → Function.End Q) :
    ∃ ℓ k R : ℕ, 0 < R ∧ ∀ (s0 : Q) (n' : ℕ), R ≤ n' →
      ∃ (v : List (B m)) (q : Q), v.length = k ∧
        ∀ M : List (B m), M.length = n' - R →
          ∃ pre : List (B m), pre.length = ℓ ∧
            ev T (pre ++ (v ++ (List.replicate R 0 ++ M) ++ v)) s0 = q ∧
            ev T (pre ++ (v ++ (M ++ List.replicate R 0) ++ v)) s0 = q := by
  classical
  haveI : Finite (Function.End Q) := inferInstanceAs (Finite (Q → Q))
  let img : Function.End Q → Finset Q := fun g => Finset.univ.image g
  -- minimal rank
  have hex : ∃ r, ∃ w : List (B m), (img (ev T w)).card = r := ⟨_, [], rfl⟩
  obtain ⟨u0, hu0⟩ := Nat.find_spec hex
  have hmin : ∀ w : List (B m), (img (ev T u0)).card ≤ (img (ev T w)).card := by
    intro w
    rw [hu0]
    exact Nat.find_min' hex ⟨w, rfl⟩
  obtain ⟨R, hR0, hR⟩ := exists_idem_pow (T 0)
  set E := T 0 ^ R with hE
  set g := E * ev T u0 * E with hg
  obtain ⟨N, hN0, hN⟩ := exists_idem_pow g
  set f := g ^ N with hf
  set v : List (B m) :=
    (List.replicate N (List.replicate R 0 ++ u0 ++ List.replicate R 0)).flatten with hv
  have hfv : ev T v = f := by
    rw [hv, ev_flatten_replicate, hf, hg]
    simp [← hE, mul_assoc]
  have hEg : E * g = g := by rw [hg, ← mul_assoc, ← mul_assoc, hR]
  have hgE : g * E = g := by rw [hg, mul_assoc, hR]
  have hEf : E * f = f := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le hN0
    rw [hf, pow_add, pow_one, ← mul_assoc, hEg]
  have hfE : f * E = f := by
    obtain ⟨N', hN'⟩ := Nat.exists_eq_add_of_le hN0
    rw [hf, hN', add_comm, pow_add, pow_one, mul_assoc, hgE]
  have hff : f * f = f := hN
  set I := img f with hI
  have hfix : ∀ x ∈ I, f x = x := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact congrFun hff y
  have hIcard : I.card ≤ (img (ev T u0)).card := by
    have hsplit : f = (E * ev T u0) * (E * g ^ (N - 1)) := by
      have : g ^ N = g * g ^ (N - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hf, this]
      conv_lhs => arg 1; rw [hg]
      simp [mul_assoc]
    have sub : I ⊆ (img (ev T u0)).image E := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hsplit]
      exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, rfl⟩
    exact le_trans (Finset.card_le_card sub) Finset.card_image_le
  -- every sandwiched word permutes I
  have hperm : ∀ M : List (B m),
      (∀ x ∈ I, (f * ev T M * f) x ∈ I) ∧ Set.InjOn (f * ev T M * f) (I : Set Q) := by
    intro M
    have hmaps : ∀ x, (f * ev T M * f) x ∈ I := fun x =>
      Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    refine ⟨fun x _ => hmaps x, ?_⟩
    have himg : I.image (f * ev T M * f) = img (f * ev T M * f) := by
      apply Finset.Subset.antisymm
      · exact Finset.image_subset_image (Finset.subset_univ _)
      · intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
        refine Finset.mem_image.2 ⟨f y, Finset.mem_image.2 ⟨y, Finset.mem_univ _, rfl⟩, ?_⟩
        have : (f * ev T M * f) * f = f * ev T M * f := by rw [mul_assoc, hff]
        exact congrFun this y
    have hword : ev T (v ++ M ++ v) = f * ev T M * f := by simp [hfv, mul_assoc]
    have hge : I.card ≤ (I.image (f * ev T M * f)).card := by
      rw [himg, ← hword]
      exact le_trans hIcard (hmin _)
    exact Finset.card_image_iff.1 (le_antisymm Finset.card_image_le hge)
  -- stabilisation of exact-length reachability from I
  set k := v.length with hk
  set P := k + R with hP
  let A : ℕ → Set (Q × Q) := fun j =>
    {p | p.1 ∈ I ∧ ∃ w : List (B m), w.length = j * P ∧ ev T w p.1 = p.2}
  have hmono : Monotone A := by
    apply monotone_nat_of_le_succ
    rintro j ⟨r, q⟩ ⟨hr, w, hw, hwr⟩
    refine ⟨hr, w ++ (v ++ List.replicate R 0), ?_, ?_⟩
    · simp [hw, hP, hk, add_mul]
    · have : ev T (w ++ (v ++ List.replicate R 0)) = ev T w * f := by
        simp [hfv, ← hE, hfE]
      rw [this]
      change ev T w (f r) = q
      rw [hfix r hr]; exact hwr
  obtain ⟨jmax, hjmax⟩ : ∃ jmax, ∀ j, A j ⊆ A jmax := by
    have : ∀ p : Q × Q, ∃ i, (∃ j, p ∈ A j) → p ∈ A i := by
      intro p
      by_cases h : ∃ j, p ∈ A j
      · obtain ⟨j, hj⟩ := h
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose idx hidx using this
    refine ⟨Finset.univ.sup idx, fun j p hp => ?_⟩
    exact hmono (Finset.le_sup (Finset.mem_univ p)) (hidx p ⟨j, hp⟩)
  refine ⟨jmax * P, k, R, hR0, ?_⟩
  intro s0 n' hn'
  set w0 : List (B m) := v ++ List.replicate (n' - R) 0 ++ v with hw0
  refine ⟨v, ev T w0 s0, hk.symm, ?_⟩
  intro M hM
  set h := f * ev T M * f with hh
  have hX : ev T (v ++ (List.replicate R 0 ++ M) ++ v) = h := by
    rw [hh]
    simp only [ev_append, ev_replicate, hfv, ← hE]
    rw [← mul_assoc f E, hfE]
  have hY : ev T (v ++ (M ++ List.replicate R 0) ++ v) = h := by
    rw [hh]
    simp only [ev_append, ev_replicate, hfv, ← hE]
    rw [mul_assoc, mul_assoc (ev T M), hEf, ← mul_assoc]
  set q0 := f s0 with hq0
  have hq0I : q0 ∈ I := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  set r := h s0 with hr
  have hhf : h * f = h := by rw [hh, mul_assoc, hff]
  have hrq : r = h q0 := (congrFun hhf s0).symm
  have hrI : r ∈ I := by rw [hrq]; exact (hperm M).1 _ hq0I
  have hw0f : ev T w0 * f = ev T w0 := by
    have : ev T w0 = f * ev T (List.replicate (n' - R) 0) * f := by
      rw [hw0, ev_append, ev_append, hfv]
    rw [this, mul_assoc _ f f, hff]
  set J := (Fintype.card Q).factorial * P with hJ
  have hJ0 : 0 < J := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  have hwlen : (v ++ M ++ v).length = w0.length := by simp [hw0, hM]
  have hmem : (r, ev T w0 s0) ∈ A ((Fintype.card Q).factorial * w0.length) := by
    refine ⟨hrI, w0 ++ (List.replicate (J - 1) (v ++ M ++ v)).flatten, ?_, ?_⟩
    · have e1 : (List.replicate (J - 1) (v ++ M ++ v)).flatten.length
          = (J - 1) * w0.length := by
        rw [List.length_flatten, List.map_replicate, List.sum_replicate, hwlen,
          smul_eq_mul]
      rw [List.length_append, e1]
      have e2 : w0.length + (J - 1) * w0.length = J * w0.length := by
        obtain ⟨J', hJ'⟩ := Nat.exists_eq_add_of_le hJ0
        rw [hJ', Nat.add_sub_cancel_left]; ring
      rw [e2, hJ]; ring
    · have hword : ev T (v ++ M ++ v) = h := by simp [hfv, hh, mul_assoc]
      rw [ev_append, ev_flatten_replicate, hword]
      change ev T w0 ((h ^ (J - 1)) r) = ev T w0 s0
      have e3 : (h ^ (J - 1)) r = q0 := by
        have e4 : (h ^ (J - 1)) r = (h ^ J) q0 := by
          have : h ^ J = h ^ (J - 1) * h := by rw [← pow_succ]; congr 1; omega
          rw [this, hrq]; rfl
        rw [e4, hJ]
        exact pow_factorial_fix h I (hperm M).1 (hperm M).2 P q0 hq0I
      rw [e3]
      exact congrFun hw0f s0
  obtain ⟨-, pre, hpre, hpr⟩ := hjmax _ hmem
  refine ⟨pre, hpre, ?_, ?_⟩
  · rw [ev_append, hX]; exact hpr
  · rw [ev_append, hY]; exact hpr

/-- Colour classes of an automaton: bounded codimension linear subspace of differences,
all realised in ONE state `q`. -/
theorem automaton_obstruction (T : B m → Function.End Q) :
    ∃ C : ℕ, ∀ (s0 : Q) (n : ℕ), ∃ q : Q, ∃ W : Submodule (ZMod 2) (Fin n → B m),
      n * m ≤ Module.finrank (ZMod 2) W + C ∧
      ∀ d ∈ W, ∃ x : Fin n → B m,
        ev T (List.ofFn x) s0 = q ∧ ev T (List.ofFn (x + d)) s0 = q := by
  classical
  obtain ⟨ℓ, k, R, hR0, H⟩ := core T
  refine ⟨(ℓ + 2 * k + 2 * R) * m, fun s0 n => ?_⟩
  by_cases hn : n < ℓ + 2 * k + R
  · refine ⟨ev T (List.ofFn (0 : Fin n → B m)) s0, ⊥, ?_, ?_⟩
    · rw [finrank_bot, zero_add]
      exact Nat.mul_le_mul_right m (by omega)
    · intro d hd
      rw [Submodule.mem_bot] at hd
      exact ⟨0, rfl, by rw [hd, add_zero]⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = ℓ + k + n' + k := ⟨n - ℓ - 2 * k, by omega⟩
  have hn' : R ≤ n' := by omega
  obtain ⟨v, q, hvk, Hv⟩ := H s0 n' hn'
  set n := ℓ + k + n' + k with hndef
  -- positions
  let mid : Fin n' → Fin n := fun t => ⟨ℓ + k + t.1, by omega⟩
  let out : Fin (ℓ + 2 * k) → Fin n := fun i =>
    ⟨if i.1 < ℓ + k then i.1 else i.1 + n', by split <;> omega⟩
  let Φ : (Fin n → B m) →ₗ[ZMod 2] (Fin (ℓ + 2 * k) → B m) × (Fin R → B m) :=
    { toFun := fun d => (fun i => d (out i),
        fun j => ∑ t : Fin n', if t.1 % R = j.1 then d (mid t) else 0)
      map_add' := by
        intro a b
        refine Prod.ext rfl (funext fun j => ?_)
        change (∑ t : Fin n', if t.1 % R = j.1 then (a + b) (mid t) else 0) = _
        simp only [Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        split <;> simp
      map_smul' := by
        intro c a
        refine Prod.ext rfl (funext fun j => ?_)
        change (∑ t : Fin n', if t.1 % R = j.1 then (c • a) (mid t) else 0) = _
        simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split <;> simp }
  refine ⟨q, LinearMap.ker Φ, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 := Submodule.finrank_le (LinearMap.range Φ)
    have e1 : Module.finrank (ZMod 2) (Fin n → B m) = n * m := by
      simp [Module.finrank_pi_fintype]
    have e2 : Module.finrank (ZMod 2) ((Fin (ℓ + 2 * k) → B m) × (Fin R → B m))
        = (ℓ + 2 * k + R) * m := by
      rw [Module.finrank_prod]
      simp [Module.finrank_pi_fintype, add_mul]
    have e3 : (ℓ + 2 * k + R) * m ≤ (ℓ + 2 * k + 2 * R) * m :=
      Nat.mul_le_mul_right m (by omega)
    omega
  intro d hd
  rw [LinearMap.mem_ker] at hd
  have hout : ∀ i, d (out i) = 0 := fun i => congrFun (congrArg Prod.fst hd) i
  have hsum : ∀ j : Fin R, (∑ t : Fin n', if t.1 % R = j.1 then d (mid t) else 0) = 0 :=
    fun j => congrFun (congrArg Prod.snd hd) j
  let d' : ℕ → B m := fun t => if h : t < n' then d (mid ⟨t, h⟩) else 0
  let p : ℕ → B m := fun t => ∑ s ∈ Finset.range t, if s % R = t % R then d' s else 0
  have p_low : ∀ t, t < R → p t = 0 := by
    intro t ht
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    rw [Nat.mod_eq_of_lt (lt_trans hs' ht), Nat.mod_eq_of_lt ht, if_neg (by omega)]
  have p_step : ∀ t, p (t + R) = p t + d' t := by
    intro t
    have hmod : (t + R) % R = t % R := Nat.add_mod_right t R
    change (∑ s ∈ Finset.range (t + R), if s % R = (t + R) % R then d' s else 0) = _
    rw [hmod, Finset.sum_range_add]
    have : (∑ x ∈ Finset.range R, if (t + x) % R = t % R then d' (t + x) else 0) = d' t := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro x hx hx0
        have hxR := Finset.mem_range.1 hx
        rw [if_neg]
        intro hc
        have : x % R = 0 % R := Nat.ModEq.add_left_cancel' t (by simpa [Nat.ModEq] using hc)
        rw [Nat.mod_eq_of_lt hxR, Nat.zero_mod] at this
        exact hx0 this
      · intro h0
        exact absurd (Finset.mem_range.2 hR0) h0
    rw [this]
  have p_high : ∀ j, j < R → p (n' + j) = 0 := by
    intro j hj
    have hjr : (n' + j) % R < R := Nat.mod_lt _ hR0
    have h0 := hsum ⟨(n' + j) % R, hjr⟩
    have h1 : (∑ s ∈ Finset.range n', if s % R = (n' + j) % R then d' s else 0) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun s => if s % R = (n' + j) % R then d' s else 0)]
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [d']
    change (∑ s ∈ Finset.range (n' + j), if s % R = (n' + j) % R then d' s else 0) = 0
    rw [Finset.sum_range_add, h1, zero_add]
    refine Finset.sum_eq_zero fun x _ => ?_
    have : d' (n' + x) = 0 := dif_neg (by omega)
    simp [this]
  let X : List (B m) := List.ofFn fun t : Fin n' => p t.1
  let Y : List (B m) := List.ofFn fun t : Fin n' => p (t.1 + R)
  let M : List (B m) := List.ofFn fun t : Fin (n' - R) => p (t.1 + R)
  have hX : X = List.replicate R 0 ++ M := by
    apply List.ext_getElem
    · simp [X, M]; omega
    · intro i h1 h2
      simp only [X, M, List.getElem_ofFn, List.getElem_append, List.length_replicate,
        List.getElem_replicate]
      split
      · rename_i h; exact p_low i h
      · rename_i h; congr 1; omega
  have hY : Y = M ++ List.replicate R 0 := by
    apply List.ext_getElem
    · simp [Y, M]; omega
    · intro i h1 h2
      simp only [Y, M, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
        List.getElem_replicate]
      split
      · rfl
      · rename_i h
        have hi : i < n' := by simpa [Y] using h1
        have : i + R = n' + (i + R - n') := by omega
        rw [this]
        exact p_high _ (by omega)
  obtain ⟨pre, hpre, e1, e2⟩ := Hv M (by simp [M])
  rw [← hX] at e1
  rw [← hY] at e2
  set L := pre ++ (v ++ X ++ v) with hL
  have hLlen : L.length = n := by
    simp [hL, X, hpre, hvk, hndef]; omega
  let x : Fin n → B m := fun i => L[i.1]'(by omega)
  have hx : List.ofFn x = L := by
    apply List.ext_getElem
    · simp [hLlen]
    · intro i h1 h2; simp [x]
  have hxd : List.ofFn (x + d) = pre ++ (v ++ Y ++ v) := by
    apply List.ext_getElem
    · simp [Y, hpre, hvk, hndef]; omega
    · intro i h1 h2
      have hin : i < n := by simpa using h1
      have hXlen : X.length = n' := by simp [X]
      have hYlen : Y.length = n' := by simp [Y]
      rw [List.getElem_ofFn]
      change x ⟨i, hin⟩ + d ⟨i, hin⟩ = _
      by_cases c1 : i < ℓ + k
      · have hd0 : d ⟨i, hin⟩ = 0 := by
          have := hout ⟨i, by omega⟩
          simpa [out, c1] using this
        rw [hd0, add_zero]
        change L[i]'(by omega) = _
        simp only [hL, List.getElem_append, List.length_append, hpre, hvk, hXlen, hYlen]
        split
        · rfl
        · rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega),
            dif_pos (by omega)]
      · by_cases c2 : i < ℓ + k + n'
        · obtain ⟨t, rfl⟩ : ∃ t, i = ℓ + k + t := ⟨i - (ℓ + k), by omega⟩
          have ht : t < n' := by omega
          have hxv : x ⟨ℓ + k + t, hin⟩ = p t := by
            change L[ℓ + k + t]'(by omega) = _
            simp only [hL, List.getElem_append, List.length_append, hpre, hvk, hXlen]
            rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
            simp only [X, List.getElem_ofFn]
            congr 1; omega
          have hdv : d ⟨ℓ + k + t, hin⟩ = d' t := by
            simp only [d', dif_pos ht]; rfl
          rw [hxv, hdv, ← p_step]
          simp only [List.getElem_append, List.length_append, hpre, hvk, hYlen]
          rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega)]
          simp only [Y, List.getElem_ofFn]
          congr 1; omega
        · have hd0 : d ⟨i, hin⟩ = 0 := by
            have := hout ⟨i - n', by omega⟩
            have e : out ⟨i - n', by omega⟩ = ⟨i, hin⟩ := by
              apply Fin.ext
              change (if i - n' < ℓ + k then i - n' else i - n' + n') = i
              rw [if_neg (by omega)]; omega
            rwa [e] at this
          rw [hd0, add_zero]
          change L[i]'(by omega) = _
          simp only [hL, List.getElem_append, List.length_append, hpre, hvk, hXlen, hYlen]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega)]
  exact ⟨x, by rw [hx]; exact e1, by rw [hxd]; exact e2⟩

/-- The same in the shape of `Green53.green_53`, for the colourings of `F_2^(n*m)` given by
running the automaton on `n` blocks and applying any output colouring `out`. -/
theorem green53_for_automaton {K : ℕ} (T : B m → Function.End Q) (out : Q → Fin K) :
    ∃ C : ℕ, ∀ (s0 : Q) (n : ℕ),
      let A : Fin K → Set (Fin (n * m) → ZMod 2) := fun i =>
        {y | out (ev T (List.ofFn fun a b => y (finProdFinEquiv (a, b))) s0) = i}
      ∃ (i : Fin K) (S : AffineSubspace (ZMod 2) (Fin (n * m) → ZMod 2)),
        (S : Set (Fin (n * m) → ZMod 2)) ⊆ A i + A i ∧
        n * m ≤ Module.finrank (ZMod 2) S.direction + C := by
  obtain ⟨C, H⟩ := automaton_obstruction T
  refine ⟨C, fun s0 n => ?_⟩
  intro A
  obtain ⟨q, W, hdim, hW⟩ := H s0 n
  let e : (Fin n → B m) ≃ₗ[ZMod 2] (Fin (n * m) → ZMod 2) :=
    (LinearEquiv.curry (ZMod 2) (ZMod 2) (Fin n) (Fin m)).symm.trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) finProdFinEquiv.symm)
  have key : ∀ x : Fin n → B m, (fun a b => e x (finProdFinEquiv (a, b))) = x := by
    intro x
    funext a b
    change Function.uncurry x (finProdFinEquiv.symm (finProdFinEquiv (a, b))) = x a b
    rw [Equiv.symm_apply_apply]; rfl
  refine ⟨out q, (W.map (e : (Fin n → B m) →ₗ[ZMod 2] _)).toAffineSubspace, ?_, ?_⟩
  · rintro z ⟨d, hd, rfl⟩
    obtain ⟨x, h1, h2⟩ := hW d hd
    refine Set.mem_add.2 ⟨e x, ?_, e (x + d), ?_, ?_⟩
    · change out (ev T (List.ofFn fun a b => e x (finProdFinEquiv (a, b))) s0) = out q
      rw [key, h1]
    · change out (ev T (List.ofFn fun a b => e (x + d) (finProdFinEquiv (a, b))) s0) = out q
      rw [key, h2]
    · change e x + e (x + d) = e d
      have two : ∀ v : Fin n → B m, v + v = 0 := by
        intro v
        funext a b
        have : ∀ c : ZMod 2, c + c = 0 := by decide
        exact this _
      rw [← map_add, ← add_assoc, two x, zero_add]
  · rw [Submodule.toAffineSubspace_direction, LinearEquiv.finrank_map_eq]
    exact hdim

/-- The constant depends only on the state set and the block size, not on the gadget. -/
theorem uniform_obstruction (Q : Type*) [Fintype Q] [DecidableEq Q] (m : ℕ) :
    ∃ C : ℕ, ∀ (T : B m → Function.End Q) (s0 : Q) (n : ℕ),
      ∃ q : Q, ∃ W : Submodule (ZMod 2) (Fin n → B m),
        n * m ≤ Module.finrank (ZMod 2) W + C ∧
        ∀ d ∈ W, ∃ x : Fin n → B m,
          ev T (List.ofFn x) s0 = q ∧ ev T (List.ofFn (x + d)) s0 = q := by
  classical
  haveI : Finite (Function.End Q) := inferInstanceAs (Finite (Q → Q))
  haveI := Fintype.ofFinite (B m → Function.End Q)
  choose C hC using fun T : B m → Function.End Q => automaton_obstruction T
  refine ⟨Finset.univ.sup C, fun T s0 n => ?_⟩
  obtain ⟨q, W, h1, h2⟩ := hC T s0 n
  exact ⟨q, W, le_trans h1 (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ T)) _), h2⟩

end G53A

#print axioms G53A.automaton_obstruction
#print axioms G53A.green53_for_automaton
#print axioms G53A.uniform_obstruction
