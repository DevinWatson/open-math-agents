import Checks

/-! Soundness of the certificate, background, seed recurrence, all scales.  No Mathlib. -/
set_option maxRecDepth 100000
namespace C493
open HL HL.Quad

/-! ### Soundness: one induction on the level -/

theorem isNode_q {k t a b c d : Nat} (h : isNode (k+2) t a b c d = true) :
    t < size (k+2) ∧ q (k+2) t = node (q (k+1) a) (q (k+1) b) (q (k+1) c) (q (k+1) d) := by
  simp only [isNode, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h0, ?_⟩
  rw [q_node, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]

theorem leaf_get (a : Quad 0) (b : Quad 0) (h : a.get 0 0 = b.get 0 0) : a = b := by
  cases a; cases b; simp only [Quad.get] at h; rw [h]

theorem quad1_ext (a b : Quad 1) (h0 : a.get 0 0 = b.get 0 0) (h1 : a.get 1 0 = b.get 1 0)
    (h2 : a.get 0 1 = b.get 0 1) (h3 : a.get 1 1 = b.get 1 1) : a = b := by
  match a, b, h0, h1, h2, h3 with
  | node (leaf _) (leaf _) (leaf _) (leaf _), node (leaf _) (leaf _) (leaf _) (leaf _),
      h0, h1, h2, h3 =>
    simp [Quad.get] at h0 h1 h2 h3
    subst h0 h1 h2 h3; rfl

/-- **Inductive verification.**  For every level and symbol the maximal HashLife step of the
denoted block is the block denoted by the result symbol. -/
theorem sound : ∀ (k s : Nat), s < size (k+2) →
    res (k+2) s < size (k+1) ∧ step 493 k (q (k+2) s) = q (k+1) (res (k+2) s) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have h := allBelow_spec chk2 s hs
    simp only [local2, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hr⟩, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    exact ⟨hr, quad1_ext _ _ h0 h1 h2 h3⟩
  | succ k ih =>
    intro s hs
    have h := chk (k+3) (by omega) s hs
    have e1 : k + 3 - 1 = k + 2 := rfl
    simp only [local_, e1, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, ht⟩, hr⟩, hres⟩ := h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩ := ht
    obtain ⟨⟨⟨r0, r1⟩, r2⟩, r3⟩ := hr
    obtain ⟨t0, u0⟩ := isNode_q t0
    obtain ⟨t1, u1⟩ := isNode_q t1
    obtain ⟨t2, u2⟩ := isNode_q t2
    obtain ⟨t3, u3⟩ := isNode_q t3
    obtain ⟨t4, u4⟩ := isNode_q t4
    obtain ⟨t5, u5⟩ := isNode_q t5
    obtain ⟨t6, u6⟩ := isNode_q t6
    obtain ⟨t7, u7⟩ := isNode_q t7
    obtain ⟨t8, u8⟩ := isNode_q t8
    obtain ⟨r0, v0⟩ := isNode_q r0
    obtain ⟨r1, v1⟩ := isNode_q r1
    obtain ⟨r2, v2⟩ := isNode_q r2
    obtain ⟨r3, v3⟩ := isNode_q r3
    obtain ⟨hres, w⟩ := isNode_q hres
    refine ⟨hres, ?_⟩
    rw [q_node (k+1) s, q_node k (ch (k+3) s 0), q_node k (ch (k+3) s 1),
      q_node k (ch (k+3) s 2), q_node k (ch (k+3) s 3)]
    simp only [step]
    rw [← u0, ← u1, ← u2, ← u3, ← u4, ← u5, ← u6, ← u7, ← u8]
    simp only [four]
    rw [(ih _ t0).2, (ih _ t1).2, (ih _ t2).2, (ih _ t3).2, (ih _ t4).2, (ih _ t5).2,
      (ih _ t6).2, (ih _ t7).2, (ih _ t8).2]
    rw [← v0, ← v1, ← v2, ← v3]
    rw [(ih _ r0).2, (ih _ r1).2, (ih _ r2).2, (ih _ r3).2]
    exact w.symm

/-! ### Background: the uniform block and the light cone -/

def uniAt (L : Nat) : Nat := if L ≤ 7 then uniList.getD (L-1) 0 else uSym
def nuAt (n : Nat) : Nat := if n ≤ 6 then nuList.getD (n-1) 0 else nuSym
def sigAt (n j : Nat) : Nat := (sigList.getD (if n ≤ 6 then n-1 else 5) []).getD j 0

def uniChk (L : Nat) : Bool :=
  isNode L (uniAt L) (uniAt (L-1)) (uniAt (L-1)) (uniAt (L-1)) (uniAt (L-1))

theorem uni_checks :
    uniAt 1 = 15 ∧ uniChk 2 = true ∧ uniChk 3 = true ∧ uniChk 4 = true ∧ uniChk 5 = true ∧
    uniChk 6 = true ∧ uniChk 7 = true ∧ uniChk 8 = true ∧ uniChk 9 = true := by decide +kernel

theorem uniAt_high (L : Nat) : uniAt (L+8) = uSym := by simp [uniAt]
theorem nuAt_high (n : Nat) : nuAt (n+7) = nuSym := by simp [nuAt]

theorem uni_isNode (L : Nat) : uniChk (L+2) = true := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := uni_checks
  match L with
  | 0 => exact h2 | 1 => exact h3 | 2 => exact h4 | 3 => exact h5 | 4 => exact h6
  | 5 => exact h7 | 6 => exact h8
  | L+7 =>
    have : uniChk (L+9) = uniChk 9 := by
      unfold uniChk
      rw [show L+9-1 = L+8 from rfl, show (9:Nat)-1 = 0+8 from rfl, show uniAt 9 = uniAt (1+8) from rfl,
        uniAt_high L, uniAt_high 0, uniAt_high 1, show uniAt (L+9) = uniAt ((L+1)+8) from rfl,
        uniAt_high (L+1)]
      rfl
    show uniChk (L+9) = true
    rw [this]; exact h9

def allOn : (L : Nat) → Quad L
  | 0 => leaf true
  | L+1 => node (allOn L) (allOn L) (allOn L) (allOn L)

theorem q_uni : ∀ L, q (L+1) (uniAt (L+1)) = allOn (L+1) := by
  intro L
  induction L with
  | zero => rw [show uniAt (0+1) = 15 from uni_checks.1]; rfl
  | succ L ih =>
    have h := (isNode_q (uni_isNode L)).2
    rw [show L+2-1 = L+1 from rfl, ih] at h
    exact h

theorem allOn_matches : ∀ (L : Nat) (g : Grid) (x0 y0 : Int),
    (∀ x y : Nat, x < 2^L → y < 2^L → g (x0+x) (y0+y) = true) → Matches (allOn L) g x0 y0 := by
  intro L g x0 y0 h x y hx hy
  rw [h x y hx hy]
  clear h hx hy
  induction L generalizing x y with
  | zero => rfl
  | succ L ih => simp only [allOn, Quad.get]; split <;> split <;> exact ih _ _

/-- Outside the light cone the cell is the background, which is ON at odd times. -/
theorem background : ∀ (t : Nat) (i j : Int), t < i.natAbs + j.natAbs →
    cell 493 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro i j h
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [cell, this]
  | succ t ih =>
    intro i j h
    simp only [cell]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · have e' : (t+1) % 2 = 1 := by omega
      simp only [e, e']; decide
    · have e' : (t+1) % 2 = 0 := by omega
      simp only [e, e']; decide

/-! ### The seed recurrence -/

def seedChk (n : Nat) : Bool :=
  let U := uniAt (n+1); let v := nuAt n
  isNode (n+2) (sigAt n 0) U U U v && isNode (n+2) (sigAt n 1) U U v U &&
  isNode (n+2) (sigAt n 2) U v U U && isNode (n+2) (sigAt n 3) v U U U &&
  isNode (n+2) (nuAt (n+1)) (res (n+2) (sigAt n 0)) (res (n+2) (sigAt n 1))
    (res (n+2) (sigAt n 2)) (res (n+2) (sigAt n 3))

theorem seed_checks :
    seedChk 1 = true ∧ seedChk 2 = true ∧ seedChk 3 = true ∧ seedChk 4 = true ∧
    seedChk 5 = true ∧ seedChk 6 = true ∧ seedChk 7 = true := by decide +kernel

theorem seed_ok (n : Nat) : seedChk (n+1) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := seed_checks
  match n with
  | 0 => exact h1 | 1 => exact h2 | 2 => exact h3 | 3 => exact h4 | 4 => exact h5
  | 5 => exact h6
  | n+6 =>
    have hs : ∀ m j, sigAt (m+6) j = (sigList.getD 5 []).getD j 0 := by
      intro m j
      cases m with
      | zero => rfl
      | succ m => unfold sigAt; rw [if_neg (by omega)]
    have : seedChk (n+7) = seedChk 7 := by
      unfold seedChk
      have e1 : uniAt (n+7+1) = uSym := uniAt_high n
      have e2 : uniAt (7+1) = uSym := uniAt_high 0
      have e3 : nuAt (n+7) = nuSym := nuAt_high n
      have e4 : nuAt 7 = nuSym := nuAt_high 0
      have e5 : nuAt (n+7+1) = nuSym := nuAt_high (n+1)
      have e6 : nuAt (7+1) = nuSym := nuAt_high 1
      have e7 : ∀ j, sigAt (n+7) j = sigAt 7 j := fun j =>
        (hs (n+1) j).trans (hs 1 j).symm
      simp only [e1, e2, e3, e4, e5, e6, e7]
      rfl
    show seedChk (n+7) = true
    rw [this]; exact h7

/-- The window `N_n = [-2^n, 2^n)^2` at time `2^n - 1`. -/
def Window (n : Nat) : Prop :=
  Matches (q (n+1) (nuAt n)) (cell 493 (2^n - 1)) (-(2^n : Nat)) (-(2^n : Nat))

theorem window_one : Window 1 := by
  intro x y hx hy
  have key : ∀ x < 4, ∀ y < 4,
      (q 2 (nuAt 1)).get x y = cell 493 1 (-2 + (x : Int)) (-2 + (y : Int)) := by decide +kernel
  exact key x hx y hy

theorem window_succ (n : Nat) (ih : Window (n+1)) : Window (n+2) := by
  have h := seed_ok n
  simp only [seedChk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e2 : n + 1 + 2 = n + 1 + 2 := rfl
  obtain ⟨s0, v0⟩ := isNode_q (k := n+1) h0
  obtain ⟨s1, v1⟩ := isNode_q (k := n+1) h1
  obtain ⟨s2, v2⟩ := isNode_q (k := n+1) h2
  obtain ⟨s3, v3⟩ := isNode_q (k := n+1) h3
  obtain ⟨-, w⟩ := isNode_q (k := n+1) h4
  unfold Window at ih ⊢
  rw [cell_eq_evolve] at ih ⊢
  -- sizes
  have hP : 2 ^ (n+2) = 2 * 2 ^ (n+1) := by rw [Nat.pow_succ]; omega
  have hP0 : 2 ≤ 2 ^ (n+1) := by
    have := Nat.one_le_two_pow (n := n)
    rw [Nat.pow_succ]; omega
  have hodd : (2 ^ (n+1) - 1) % 2 = 1 := by
    have : 2 ^ (n+1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have := Nat.one_le_two_pow (n := n); omega
  -- background blocks
  have off : ∀ (x0 y0 : Int),
      (∀ x y : Nat, x < 2^(n+2) → y < 2^(n+2) →
        2^(n+1) - 1 < (x0 + (x : Int)).natAbs + (y0 + (y : Int)).natAbs) →
      Matches (q (n+2) (uniAt (n+2))) (evolve 493 seed (2^(n+1) - 1)) x0 y0 := by
    intro x0 y0 hb
    rw [q_uni (n+1)]
    apply allOn_matches
    intro x y hx hy
    rw [← cell_eq_evolve, background _ _ _ (hb x y hx hy), hodd]
    rfl
  generalize hPdef : 2 ^ (n+1) = P at *
  -- one seed block: a window of side 4P, stepped P times
  have go : ∀ (σ : Nat), σ < size (n+3) → ∀ (x0 y0 X Y : Int),
      Matches (q (n+3) σ) (evolve 493 seed (P - 1)) x0 y0 →
      x0 + (P : Int) = X → y0 + (P : Int) = Y →
      Matches (q (n+2) (res (n+3) σ)) (evolve 493 seed (2^(n+2) - 1)) X Y := by
    intro σ hσ x0 y0 X Y hm hX hY
    have := step_correct 493 (n+1) (q (n+3) σ) _ x0 y0 hm
    rw [(sound (n+1) σ hσ).2, evolve_add, hPdef,
      show P - 1 + P = 2^(n+2) - 1 by omega] at this
    exact this.congr hX hY
  have q3 : ∀ (σ a b c d : Nat), q (n+3) σ = node (q (n+2) a) (q (n+2) b) (q (n+2) c) (q (n+2) d) →
      ∀ (x0 y0 : Int),
      Matches (q (n+2) a) (evolve 493 seed (P - 1)) x0 y0 →
      Matches (q (n+2) b) (evolve 493 seed (P - 1)) (x0 + 2 * (P:Int)) y0 →
      Matches (q (n+2) c) (evolve 493 seed (P - 1)) x0 (y0 + 2 * (P:Int)) →
      Matches (q (n+2) d) (evolve 493 seed (P - 1)) (x0 + 2 * (P:Int)) (y0 + 2 * (P:Int)) →
      Matches (q (n+3) σ) (evolve 493 seed (P - 1)) x0 y0 := by
    intro σ a b c d e x0 y0 ha hb hc hd
    rw [e, matches_node]
    exact ⟨ha, hb.congr (by omega) rfl, hc.congr rfl (by omega), hd.congr (by omega) (by omega)⟩
  rw [show (2:Nat)^(n+2) = 2 * P by omega]
  rw [show (2:Nat)^(n+2) = 2 * P by omega] at go
  rw [w, matches_node]
  have hh : (2:Nat)^(n+2) = 2 * P := by omega
  refine ⟨go _ s0 (-3 * (P:Int)) (-3 * (P:Int)) _ _ (q3 _ _ _ _ _ v0 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega),
    go _ s1 (-(P:Int)) (-3 * (P:Int)) _ _ (q3 _ _ _ _ _ v1 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega),
    go _ s2 (-3 * (P:Int)) (-(P:Int)) _ _ (q3 _ _ _ _ _ v2 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega),
    go _ s3 (-(P:Int)) (-(P:Int)) _ _ (q3 _ _ _ _ _ v3 _ _ ?_ ?_ ?_ ?_) (by omega) (by omega)⟩
  all_goals first
    | exact ih.congr (by omega) (by omega)
    | (apply off; intro x y hx hy; omega)

/-- **Every scale.**  The window at time `2^n - 1` is the block named by the certificate. -/
theorem window : ∀ n, Window (n+1) := by
  intro n
  induction n with
  | zero => exact window_one
  | succ n ih => exact window_succ n ih

end C493
