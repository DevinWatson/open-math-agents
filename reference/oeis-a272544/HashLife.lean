/-!
Kernel semantics of the centered HashLife step of `../astra_nov28_exact/hashlife.py`.
Generic in the rule `code` and in the global input `g`.  No imports.

Coordinates: `q.get x y`, `x` = column, `y` = row, matches the catalog cell
`(x0 + x, y0 + y)` (first catalog index = column).  `node nw ne sw se` is `join(a,b,c,d)`.
-/
namespace HL

/-- Verbatim copy of the catalog definition (`oeis-a272544.lean`). -/
def cell (code : Nat) : Nat → Int → Int → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

abbrev Grid := Int → Int → Bool

def next (code : Nat) (g : Grid) : Grid := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat +
    (g (i - 1) j).toNat + (g i (j + 1)).toNat + (g i (j - 1)).toNat))

def evolve (code : Nat) (g : Grid) : Nat → Grid
  | 0 => g
  | t + 1 => next code (evolve code g t)

def seed : Grid := fun i j => decide (i = 0 ∧ j = 0)

theorem cell_eq_evolve (code t : Nat) : cell code t = evolve code seed t := by
  induction t with
  | zero => rfl
  | succ t ih => funext i j; simp only [cell, evolve, next, ih]

theorem evolve_add (code : Nat) (g : Grid) (s t : Nat) :
    evolve code (evolve code g s) t = evolve code g (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evolve, ih]; rfl

/-- Quadtree of side `2^n`. -/
inductive Quad : Nat → Type
  | leaf (b : Bool) : Quad 0
  | node {n : Nat} (nw ne sw se : Quad n) : Quad (n + 1)

namespace Quad

/-- Lookup; meaningful for `x, y < 2^n`. -/
def get : {n : Nat} → Quad n → Nat → Nat → Bool
  | _, leaf b, _, _ => b
  | _, node (n := n) a b c d, x, y =>
    if y < 2 ^ n then
      if x < 2 ^ n then a.get x y else b.get (x - 2 ^ n) y
    else
      if x < 2 ^ n then c.get x (y - 2 ^ n) else d.get (x - 2 ^ n) (y - 2 ^ n)

end Quad

open Quad

/-- The window of `g` with lower corner `(x0, y0)` is the block `q`. -/
def Matches {n : Nat} (q : Quad n) (g : Grid) (x0 y0 : Int) : Prop :=
  ∀ x y : Nat, x < 2 ^ n → y < 2 ^ n → q.get x y = g (x0 + x) (y0 + y)

theorem Matches.congr {n} {q : Quad n} {g : Grid} {x0 y0 x1 y1 : Int}
    (h : Matches q g x0 y0) (hx : x0 = x1) (hy : y0 = y1) : Matches q g x1 y1 := by
  subst hx hy; exact h

theorem matches_node {n} (a b c d : Quad n) (g : Grid) (x0 y0 : Int) :
    Matches (node a b c d) g x0 y0 ↔
      Matches a g x0 y0 ∧ Matches b g (x0 + (2 ^ n : Nat)) y0 ∧
      Matches c g x0 (y0 + (2 ^ n : Nat)) ∧
      Matches d g (x0 + (2 ^ n : Nat)) (y0 + (2 ^ n : Nat)) := by
  have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x y hx hy
    · have := h x y (by omega) (by omega)
      simpa only [Quad.get, if_pos hx, if_pos hy] using this
    · have := h (x + 2 ^ n) y (by omega) (by omega)
      have h1 : ¬ x + 2 ^ n < 2 ^ n := by omega
      simp only [Quad.get, if_pos hy, if_neg h1, Nat.add_sub_cancel] at this
      rw [this]; congr 1; omega
    · have := h x (y + 2 ^ n) (by omega) (by omega)
      have h1 : ¬ y + 2 ^ n < 2 ^ n := by omega
      simp only [Quad.get, if_pos hx, if_neg h1, Nat.add_sub_cancel] at this
      rw [this]; congr 1; omega
    · have := h (x + 2 ^ n) (y + 2 ^ n) (by omega) (by omega)
      have h1 : ¬ x + 2 ^ n < 2 ^ n := by omega
      have h2 : ¬ y + 2 ^ n < 2 ^ n := by omega
      simp only [Quad.get, if_neg h1, if_neg h2, Nat.add_sub_cancel] at this
      rw [this]; congr 1 <;> omega
  · intro ⟨ha, hb, hc, hd⟩ x y hx hy
    simp only [Quad.get]
    split <;> split
    · exact ha x y (by omega) (by omega)
    · rw [hb (x - 2 ^ n) y (by omega) (by omega)]; congr 1; omega
    · rw [hc x (y - 2 ^ n) (by omega) (by omega)]; congr 1; omega
    · rw [hd (x - 2 ^ n) (y - 2 ^ n) (by omega) (by omega)]; congr 1 <;> omega

/-- The four overlapping 2×2 joins of a 3×3 grid of blocks, each mapped by `f`. -/
def four {m k : Nat} (f : Quad (m + 1) → Quad k)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : Quad m) : Quad (k + 1) :=
  node (f (node r00 r01 r10 r11)) (f (node r01 r02 r11 r12))
       (f (node r10 r11 r20 r21)) (f (node r11 r12 r21 r22))

/-- One cell of the direct update. -/
def upd (code : Nat) {n} (q : Quad n) (x y : Nat) : Quad 0 :=
  leaf (code.testBit ((q.get x y).toNat + 2 * ((q.get (x + 1) y).toNat +
    (q.get (x - 1) y).toNat + (q.get x (y + 1)).toNat + (q.get x (y - 1)).toNat)))

/-- Level 2 → level 1, one step. -/
def base (code : Nat) (q : Quad 2) : Quad 1 :=
  node (upd code q 1 1) (upd code q 2 1) (upd code q 1 2) (upd code q 2 2)

/-- Maximal advance: level `k+2` → centered level `k+1`, `2^k` steps
(`step(node, level, level-2)` in the Python). -/
def step (code : Nat) : (k : Nat) → Quad (k + 2) → Quad (k + 1)
  | 0, q => base code q
  | k + 1, node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
                (node c0 c1 c2 c3) (node d0 d1 d2 d3) =>
    four (step code k)
      (step code k (node a0 a1 a2 a3)) (step code k (node a1 b0 a3 b2))
      (step code k (node b0 b1 b2 b3))
      (step code k (node a2 a3 c0 c1)) (step code k (node a3 b2 c1 d0))
      (step code k (node b2 b3 d0 d1))
      (step code k (node c0 c1 c2 c3)) (step code k (node c1 d0 c3 d2))
      (step code k (node d0 d1 d2 d3))

def center {n} : Quad (n + 2) → Quad (n + 1)
  | node (node _ _ _ a3) (node _ _ b2 _) (node _ c1 _ _) (node d0 _ _ _) => node a3 b2 c1 d0

/-- `2^k` steps on a block of level `k+d+2`; `d = 0` is the maximal step
(`step(node, k+d+2, k)` in the Python). -/
def advance (code : Nat) : (d k : Nat) → Quad (k + d + 2) → Quad (k + d + 1)
  | 0, k, q => step code k q
  | d + 1, k, node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
                   (node c0 c1 c2 c3) (node d0 d1 d2 d3) =>
    four (advance code d k)
      (center (node a0 a1 a2 a3)) (center (node a1 b0 a3 b2)) (center (node b0 b1 b2 b3))
      (center (node a2 a3 c0 c1)) (center (node a3 b2 c1 d0)) (center (node b2 b3 d0 d1))
      (center (node c0 c1 c2 c3)) (center (node c1 d0 c3 d2)) (center (node d0 d1 d2 d3))

theorem base_correct (code : Nat) (q : Quad 2) (g : Grid) (x0 y0 : Int)
    (h : Matches q g x0 y0) : Matches (base code q) (next code g) (x0 + 1) (y0 + 1) := by
  have key : ∀ x y : Nat, 1 ≤ x → x ≤ 2 → 1 ≤ y → y ≤ 2 →
      Matches (upd code q x y) (next code g) (x0 + x) (y0 + y) := by
    intro x y hx1 hx2 hy1 hy2 u v hu hv
    have h4 : (2 : Nat) ^ 2 = 4 := rfl
    have e : ∀ (i j : Nat) (a b : Int), i < 4 → j < 4 → a = x0 + i → b = y0 + j →
        q.get i j = g a b := by
      intro i j a b hi hj ha hb
      rw [ha, hb]; exact h i j (by omega) (by omega)
    simp only [upd, Quad.get, next]
    rw [e x y (x0 + ↑x + ↑u) (y0 + ↑y + ↑v) (by omega) (by omega) (by omega) (by omega),
      e (x+1) y (x0 + ↑x + ↑u + 1) (y0 + ↑y + ↑v) (by omega) (by omega) (by omega) (by omega),
      e (x-1) y (x0 + ↑x + ↑u - 1) (y0 + ↑y + ↑v) (by omega) (by omega) (by omega) (by omega),
      e x (y+1) (x0 + ↑x + ↑u) (y0 + ↑y + ↑v + 1) (by omega) (by omega) (by omega) (by omega),
      e x (y-1) (x0 + ↑x + ↑u) (y0 + ↑y + ↑v - 1) (by omega) (by omega) (by omega) (by omega)]
  unfold base
  rw [matches_node]
  have h1 : (2 : Nat) ^ 0 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (key 1 1 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)
  · exact (key 2 1 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)
  · exact (key 1 2 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)
  · exact (key 2 2 (by omega) (by omega) (by omega) (by omega)).congr (by omega) (by omega)

/-- **Maximal centered advance is the cell recurrence.**  If the level-`k+2` block `q` is the
window of `g` at `(x0, y0)`, then `step code k q` is the window of `g` evolved `2^k` steps
at `(x0 + 2^k, y0 + 2^k)`. -/
theorem step_correct (code : Nat) : ∀ (k : Nat) (q : Quad (k + 2)) (g : Grid) (x0 y0 : Int),
    Matches q g x0 y0 →
    Matches (step code k q) (evolve code g (2 ^ k)) (x0 + (2 ^ k : Nat)) (y0 + (2 ^ k : Nat)) := by
  intro k
  induction k with
  | zero =>
    intro q g x0 y0 h
    exact base_correct code q g x0 y0 h
  | succ k ih =>
    intro q g x0 y0 h
    match q, h with
    | node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
           (node c0 c1 c2 c3) (node d0 d1 d2 d3), h =>
      have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, p1]; omega
      simp only [matches_node] at h
      obtain ⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩,
        ⟨hc0, hc1, hc2, hc3⟩, ⟨hd0, hd1, hd2, hd3⟩⟩ := h
      -- one of the nine first-half results, at grid position `(i, j)`
      have nine : ∀ (s : Quad (k + 2)) (i j : Int), Matches s g i j →
          ∀ X Y : Int, i + (2 ^ k : Nat) = X → j + (2 ^ k : Nat) = Y →
          Matches (step code k s) (evolve code g (2 ^ k)) X Y :=
        fun s i j hs X Y hX hY => (ih s g i j hs).congr hX hY
      have join : ∀ (s t u v : Quad (k + 1)) (e : Grid) (i j : Int),
          Matches s e i j → Matches t e (i + (2 ^ (k+1) : Nat)) j →
          Matches u e i (j + (2 ^ (k+1) : Nat)) →
          Matches v e (i + (2 ^ (k+1) : Nat)) (j + (2 ^ (k+1) : Nat)) →
          Matches (node s t u v) e i j :=
        fun s t u v e i j h1 h2 h3 h4 => (matches_node s t u v e i j).2 ⟨h1, h2, h3, h4⟩
      have sub : ∀ (s t u v : Quad k.succ) (i j : Int),
          Matches s g i j → Matches t g (i + (2 ^ (k+1) : Nat)) j →
          Matches u g i (j + (2 ^ (k+1) : Nat)) →
          Matches v g (i + (2 ^ (k+1) : Nat)) (j + (2 ^ (k+1) : Nat)) →
          Matches (n := k + 2) (node s t u v) g i j :=
        fun s t u v i j h1 h2 h3 h4 => join s t u v g i j h1 h2 h3 h4
      let X : Int := x0 + (2 ^ k : Nat)
      let Y : Int := y0 + (2 ^ k : Nat)
      let H : Int := (2 ^ (k+1) : Nat)
      have r00 : Matches (step code k (node a0 a1 a2 a3)) (evolve code g (2 ^ k)) X Y :=
        nine _ x0 y0 (sub _ _ _ _ _ _ ha0 ha1 ha2 ha3) _ _ rfl rfl
      have r01 : Matches (step code k (node a1 b0 a3 b2)) (evolve code g (2 ^ k)) (X + H) Y :=
        nine _ (x0 + H) y0
          (sub _ _ _ _ _ _ (ha1.congr (by omega) (by omega)) (hb0.congr (by omega) (by omega))
            (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r02 : Matches (step code k (node b0 b1 b2 b3)) (evolve code g (2 ^ k)) (X + H + H) Y :=
        nine _ (x0 + H + H) y0
          (sub _ _ _ _ _ _ (hb0.congr (by omega) (by omega)) (hb1.congr (by omega) (by omega))
            (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r10 : Matches (step code k (node a2 a3 c0 c1)) (evolve code g (2 ^ k)) X (Y + H) :=
        nine _ x0 (y0 + H)
          (sub _ _ _ _ _ _ (ha2.congr (by omega) (by omega)) (ha3.congr (by omega) (by omega))
            (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r11 : Matches (step code k (node a3 b2 c1 d0)) (evolve code g (2 ^ k)) (X + H) (Y + H) :=
        nine _ (x0 + H) (y0 + H)
          (sub _ _ _ _ _ _ (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega))
            (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r12 : Matches (step code k (node b2 b3 d0 d1)) (evolve code g (2 ^ k))
          (X + H + H) (Y + H) :=
        nine _ (x0 + H + H) (y0 + H)
          (sub _ _ _ _ _ _ (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega))
            (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r20 : Matches (step code k (node c0 c1 c2 c3)) (evolve code g (2 ^ k)) X (Y + H + H) :=
        nine _ x0 (y0 + H + H)
          (sub _ _ _ _ _ _ (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega))
            (hc2.congr (by omega) (by omega)) (hc3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r21 : Matches (step code k (node c1 d0 c3 d2)) (evolve code g (2 ^ k))
          (X + H) (Y + H + H) :=
        nine _ (x0 + H) (y0 + H + H)
          (sub _ _ _ _ _ _ (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega))
            (hc3.congr (by omega) (by omega)) (hd2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r22 : Matches (step code k (node d0 d1 d2 d3)) (evolve code g (2 ^ k))
          (X + H + H) (Y + H + H) :=
        nine _ (x0 + H + H) (y0 + H + H)
          (sub _ _ _ _ _ _ (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega))
            (hd2.congr (by omega) (by omega)) (hd3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      -- second half: four joins, `2^k` more steps
      have second : ∀ (s : Quad (k + 2)) (i j : Int), Matches s (evolve code g (2 ^ k)) i j →
          ∀ U V : Int, i + (2 ^ k : Nat) = U → j + (2 ^ k : Nat) = V →
          Matches (step code k s) (evolve code g (2 ^ (k + 1))) U V := by
        intro s i j hs U V hU hV
        have := ih s _ i j hs
        rw [evolve_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by omega] at this
        exact this.congr hU hV
      simp only [step, four]
      rw [matches_node]
      refine ⟨second _ X Y (join _ _ _ _ _ _ _ r00 r01 r10 r11) _ _ (by omega) (by omega),
        second _ (X + H) Y (join _ _ _ _ _ _ _ r01 r02 r11 r12) _ _ (by omega) (by omega),
        second _ X (Y + H) (join _ _ _ _ _ _ _ r10 r11 r20 r21) _ _ (by omega) (by omega),
        second _ (X + H) (Y + H) (join _ _ _ _ _ _ _ r11 r12 r21 r22) _ _ (by omega) (by omega)⟩

theorem center_correct {n} (q : Quad (n + 2)) (g : Grid) (x0 y0 : Int) (h : Matches q g x0 y0) :
    Matches (center q) g (x0 + (2 ^ n : Nat)) (y0 + (2 ^ n : Nat)) := by
  match q, h with
  | node (node a0 a1 a2 a3) (node b0 b1 b2 b3) (node c0 c1 c2 c3) (node d0 d1 d2 d3), h =>
    have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [matches_node] at h
    obtain ⟨⟨-, -, -, ha3⟩, ⟨-, -, hb2, -⟩, ⟨-, hc1, -, -⟩, ⟨hd0, -, -, -⟩⟩ := h
    simp only [center]
    rw [matches_node]
    exact ⟨ha3, hb2.congr (by omega) (by omega), hc1.congr (by omega) (by omega),
      hd0.congr (by omega) (by omega)⟩

/-- **Every advance.**  `advance code d k` moves a level-`k+d+2` window `2^k` steps and returns
the centered level-`k+d+1` window (offset: a quarter of the input side). -/
theorem advance_correct (code : Nat) : ∀ (d k : Nat) (q : Quad (k + d + 2)) (g : Grid)
    (x0 y0 : Int), Matches q g x0 y0 →
    Matches (advance code d k q) (evolve code g (2 ^ k))
      (x0 + (2 ^ (k + d) : Nat)) (y0 + (2 ^ (k + d) : Nat)) := by
  intro d
  induction d with
  | zero =>
    intro k q g x0 y0 h
    simpa only [advance, Nat.add_zero] using step_correct code k q g x0 y0 h
  | succ d ih =>
    intro k q g x0 y0 h
    match q, h with
    | node (node a0 a1 a2 a3) (node b0 b1 b2 b3)
           (node c0 c1 c2 c3) (node d0 d1 d2 d3), h =>
      have p1 : 2 ^ (k + d + 1) = 2 * 2 ^ (k + d) := by rw [Nat.pow_succ]; omega
      have p3 : 2 ^ (k + (d + 1)) = 2 * 2 ^ (k + d) := p1
      simp only [matches_node] at h
      obtain ⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩,
        ⟨hc0, hc1, hc2, hc3⟩, ⟨hd0, hd1, hd2, hd3⟩⟩ := h
      let Q : Int := (2 ^ (k + d) : Nat)
      let H : Int := (2 ^ (k + d + 1) : Nat)
      let X : Int := x0 + Q
      let Y : Int := y0 + Q
      have join : ∀ (s t u v : Quad (k + d + 1)) (i j : Int),
          Matches s g i j → Matches t g (i + H) j → Matches u g i (j + H) →
          Matches v g (i + H) (j + H) → Matches (n := k + d + 2) (node s t u v) g i j :=
        fun s t u v i j h1 h2 h3 h4 => (matches_node s t u v g i j).2 ⟨h1, h2, h3, h4⟩
      have cen : ∀ (s : Quad (k + d + 2)) (i j : Int), Matches s g i j →
          ∀ U V : Int, i + Q = U → j + Q = V → Matches (center s) g U V :=
        fun s i j hs U V hU hV => (center_correct s g i j hs).congr hU hV
      have r00 : Matches (center (n := k+d) (node a0 a1 a2 a3)) g X Y :=
        cen _ x0 y0 (join _ _ _ _ _ _ ha0 ha1 ha2 ha3) _ _ rfl rfl
      have r01 : Matches (center (n := k+d) (node a1 b0 a3 b2)) g (X + H) Y :=
        cen _ (x0 + H) y0
          (join _ _ _ _ _ _ (ha1.congr (by omega) (by omega)) (hb0.congr (by omega) (by omega))
            (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r02 : Matches (center (n := k+d) (node b0 b1 b2 b3)) g (X + H + H) Y :=
        cen _ (x0 + H + H) y0
          (join _ _ _ _ _ _ (hb0.congr (by omega) (by omega)) (hb1.congr (by omega) (by omega))
            (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r10 : Matches (center (n := k+d) (node a2 a3 c0 c1)) g X (Y + H) :=
        cen _ x0 (y0 + H)
          (join _ _ _ _ _ _ (ha2.congr (by omega) (by omega)) (ha3.congr (by omega) (by omega))
            (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r11 : Matches (center (n := k+d) (node a3 b2 c1 d0)) g (X + H) (Y + H) :=
        cen _ (x0 + H) (y0 + H)
          (join _ _ _ _ _ _ (ha3.congr (by omega) (by omega)) (hb2.congr (by omega) (by omega))
            (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r12 : Matches (center (n := k+d) (node b2 b3 d0 d1)) g (X + H + H) (Y + H) :=
        cen _ (x0 + H + H) (y0 + H)
          (join _ _ _ _ _ _ (hb2.congr (by omega) (by omega)) (hb3.congr (by omega) (by omega))
            (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r20 : Matches (center (n := k+d) (node c0 c1 c2 c3)) g X (Y + H + H) :=
        cen _ x0 (y0 + H + H)
          (join _ _ _ _ _ _ (hc0.congr (by omega) (by omega)) (hc1.congr (by omega) (by omega))
            (hc2.congr (by omega) (by omega)) (hc3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r21 : Matches (center (n := k+d) (node c1 d0 c3 d2)) g (X + H) (Y + H + H) :=
        cen _ (x0 + H) (y0 + H + H)
          (join _ _ _ _ _ _ (hc1.congr (by omega) (by omega)) (hd0.congr (by omega) (by omega))
            (hc3.congr (by omega) (by omega)) (hd2.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have r22 : Matches (center (n := k+d) (node d0 d1 d2 d3)) g (X + H + H) (Y + H + H) :=
        cen _ (x0 + H + H) (y0 + H + H)
          (join _ _ _ _ _ _ (hd0.congr (by omega) (by omega)) (hd1.congr (by omega) (by omega))
            (hd2.congr (by omega) (by omega)) (hd3.congr (by omega) (by omega)))
          _ _ (by omega) (by omega)
      have last : ∀ (s : Quad (k + d + 2)) (i j : Int), Matches s g i j →
          ∀ U V : Int, i + Q = U → j + Q = V →
          Matches (advance code d k s) (evolve code g (2 ^ k)) U V :=
        fun s i j hs U V hU hV => (ih k s g i j hs).congr hU hV
      simp only [advance, four]
      refine (matches_node _ _ _ _ _ _ _).2 ?_
      refine ⟨last _ X Y (join _ _ _ _ _ _ r00 r01 r10 r11) _ _ (by omega) (by omega),
        last _ (X + H) Y (join _ _ _ _ _ _ r01 r02 r11 r12) _ _ (by omega) (by omega),
        last _ X (Y + H) (join _ _ _ _ _ _ r10 r11 r20 r21) _ _ (by omega) (by omega),
        last _ (X + H) (Y + H) (join _ _ _ _ _ _ r11 r12 r21 r22) _ _ (by omega) (by omega)⟩

/-- The catalog form: indices and step count for the single-cell evolution at any time `t`. -/
theorem step_cell (code k t : Nat) (q : Quad (k + 2)) (x0 y0 : Int)
    (h : ∀ x y : Nat, x < 2 ^ (k+2) → y < 2 ^ (k+2) → q.get x y = cell code t (x0 + x) (y0 + y)) :
    ∀ x y : Nat, x < 2 ^ (k+1) → y < 2 ^ (k+1) →
      (step code k q).get x y =
        cell code (t + 2 ^ k) (x0 + (2 ^ k : Nat) + x) (y0 + (2 ^ k : Nat) + y) := by
  rw [cell_eq_evolve] at h
  have := step_correct code k q _ x0 y0 h
  rw [evolve_add, ← cell_eq_evolve] at this
  exact this

end HL
