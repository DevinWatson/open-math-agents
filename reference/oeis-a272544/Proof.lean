import OMAStatements.S_oeis_a272544
import Pop

/-!
The dyadic run loop of `hashlife.py` (`run`): pad twice with the background, advance `2^n`.
Generic in the rule.  `N code n` is the window `[-2^n, 2^n)^2` at time `2^n - 1`.
-/
namespace HL
open Quad

def uniform : (n : Nat) → Bool → Quad n
  | 0, b => leaf b
  | n + 1, b => node (uniform n b) (uniform n b) (uniform n b) (uniform n b)

theorem uniform_get (n : Nat) (b : Bool) : ∀ x y, (uniform n b).get x y = b := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro x y; simp only [uniform, Quad.get, ih, ite_self]

/-- python `pad` -/
def pad {n} : Quad (n + 1) → Quad n → Quad (n + 2)
  | node a b c d, u => node (node u u u a) (node u u b u) (node u c u u) (node d u u u)

theorem pad_correct {n} (q : Quad (n + 1)) (g : Grid) (x0 y0 : Int) (bg : Bool)
    (h : Matches q g x0 y0)
    (out : ∀ i j : Int, (i < x0 ∨ x0 + (2 ^ (n+1) : Nat) ≤ i ∨
      j < y0 ∨ y0 + (2 ^ (n+1) : Nat) ≤ j) → g i j = bg) :
    Matches (pad q (uniform n bg)) g (x0 - (2 ^ n : Nat)) (y0 - (2 ^ n : Nat)) := by
  match q, h with
  | node a b c d, h =>
    have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [matches_node] at h
    obtain ⟨ha, hb, hc, hd⟩ := h
    let P : Int := (2 ^ n : Nat)
    have U : ∀ X Y : Int, (X + P ≤ x0 ∨ x0 + P + P ≤ X ∨ Y + P ≤ y0 ∨ y0 + P + P ≤ Y) →
        Matches (uniform n bg) g X Y := by
      intro X Y hXY x y hx hy
      rw [uniform_get, out]
      omega
    have j : ∀ (s t u v : Quad n) (X Y : Int), Matches s g X Y → Matches t g (X + P) Y →
        Matches u g X (Y + P) → Matches v g (X + P) (Y + P) → Matches (node s t u v) g X Y :=
      fun s t u v X Y h1 h2 h3 h4 => (matches_node s t u v g X Y).2 ⟨h1, h2, h3, h4⟩
    have j2 : ∀ (s t u v : Quad (n+1)) (X Y : Int), Matches s g X Y →
        Matches t g (X + P + P) Y → Matches u g X (Y + P + P) →
        Matches v g (X + P + P) (Y + P + P) → Matches (node s t u v) g X Y :=
      fun s t u v X Y h1 h2 h3 h4 => (matches_node s t u v g X Y).2
        ⟨h1, h2.congr (by omega) rfl, h3.congr rfl (by omega), h4.congr (by omega) (by omega)⟩
    simp only [pad]
    refine j2 _ _ _ _ _ _
      (j _ _ _ _ _ _ (U _ _ (by omega)) (U _ _ (by omega)) (U _ _ (by omega))
        (ha.congr (by omega) (by omega)))
      (j _ _ _ _ _ _ (U _ _ (by omega)) (U _ _ (by omega))
        (hb.congr (by omega) (by omega)) (U _ _ (by omega)))
      (j _ _ _ _ _ _ (U _ _ (by omega)) (hc.congr (by omega) (by omega))
        (U _ _ (by omega)) (U _ _ (by omega)))
      (j _ _ _ _ _ _ (hd.congr (by omega) (by omega)) (U _ _ (by omega))
        (U _ _ (by omega)) (U _ _ (by omega)))

/-- Value of the far background after `t` steps. -/
def bgSeq (code : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => code.testBit ((bgSeq code t).toNat + 2 * ((bgSeq code t).toNat +
      (bgSeq code t).toNat + (bgSeq code t).toNat + (bgSeq code t).toNat))

/-- Light cone. -/
theorem outside (code : Nat) : ∀ (t : Nat) (i j : Int),
    (i < -(t : Int) ∨ (t : Int) < i ∨ j < -(t : Int) ∨ (t : Int) < j) →
    evolve code seed t i j = bgSeq code t := by
  intro t
  induction t with
  | zero =>
    intro i j h
    simp only [evolve, seed, bgSeq, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i j h
    simp only [evolve, next, bgSeq]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]

/-- The window `[-2^n, 2^n)^2` at time `2^n - 1`, computed as `hashlife.run` does. -/
def N (code : Nat) : (n : Nat) → Quad (n + 1)
  | 0 => node (leaf false) (leaf false) (leaf false) (leaf true)
  | n + 1 => advance code 1 n
      (pad (pad (N code n) (uniform n (bgSeq code (2 ^ n - 1))))
        (uniform (n + 1) (bgSeq code (2 ^ n - 1))))

theorem run_correct (code : Nat) : ∀ n,
    Matches (N code n) (evolve code seed (2 ^ n - 1)) (-(2 ^ n : Nat)) (-(2 ^ n : Nat)) := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    have h2 : (2 : Nat) ^ (0+1) = 2 := rfl
    have : (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by omega
    obtain ⟨hx | hx, hy | hy⟩ := this <;> subst hx hy <;> rfl
  | succ n ih =>
    have pos : 0 < 2 ^ n := Nat.two_pow_pos n
    have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have p2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_succ, p1]; omega
    have far := outside code (2 ^ n - 1)
    have h1 := pad_correct (N code n) _ _ _ (bgSeq code (2 ^ n - 1)) ih
      (fun i j h => far i j (by omega))
    have h2 := pad_correct _ _ _ _ (bgSeq code (2 ^ n - 1)) h1
      (fun i j h => far i j (by omega))
    have h3 := advance_correct code 1 n _ _ _ _ h2
    rw [evolve_add, show 2 ^ n - 1 + 2 ^ n = 2 ^ (n + 1) - 1 by omega] at h3
    simp only [N]
    exact h3.congr (by omega) (by omega)

/-- One turn of the loop as four maximal steps. -/
theorem N_succ (code n : Nat) (u : Quad (n + 1)) (hu : u = uniform (n+1) (bgSeq code (2^n - 1))) :
    N code (n + 1) = node (step code n (node u u u (N code n)))
      (step code n (node u u (N code n) u)) (step code n (node u (N code n) u u))
      (step code n (node (N code n) u u u)) := by
  subst hu
  simp only [N]
  generalize N code n = q
  generalize bgSeq code (2 ^ n - 1) = b
  match q with
  | node _ _ _ _ => rfl

/-- Number of live cells. -/
def pop : {n : Nat} → Quad n → Nat
  | _, leaf b => b.toNat
  | _, node a b c d => pop a + pop b + pop c + pop d

end HL

namespace Blomberg493
open OMA.S_oeis_a272544

def background : ℕ → Bool
  | 0 => false
  | t+1 => !(background t)

theorem outside (t : ℕ) (i j : ℤ)
    (h : i < -(t : ℤ) ∨ (t : ℤ) < i ∨ j < -(t : ℤ) ∨ (t : ℤ) < j) :
    cell 493 t i j = background t := by
  induction t generalizing i j with
  | zero =>
    simp only [cell, background, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    try simp only [Int.natCast_succ] at h
    simp only [cell, background]
    rw [ih i j (by omega), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega)]
    cases background t <;> decide

theorem background_odd (m : ℕ) : background (2*m+1) = true := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega, background, background, ih]
    rfl

def blockCount (t w : ℕ) (x y : ℤ) : ℕ :=
  ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w,
    if cell 493 t (x + i) (y + j) then 1 else 0

theorem padded_count (t : ℕ) (hb : background t = true) :
    blockCount t (2*t+2) (-(t:ℤ)-1) (-(t:ℤ)-1) =
    onCount 493 t + (4*t+3) := by
  let N := 2*t+1
  let f := fun i j : ℕ => if cell 493 t (-(t:ℤ)-1+i) (-(t:ℤ)-1+j) then 1 else 0
  have firstrow (j : ℕ) : f 0 j = 1 := by
    have h := (outside t (-(t:ℤ)-1+(0:ℕ)) (-(t:ℤ)-1+j) (Or.inl (by omega))).trans hb
    simp [f] at h ⊢
    exact h
  have firstcol (i : ℕ) : f i 0 = 1 := by
    have h := (outside t (-(t:ℤ)-1+i) (-(t:ℤ)-1+(0:ℕ)) (Or.inr (Or.inr (Or.inl (by omega))))).trans hb
    simp [f] at h ⊢
    exact h
  have interior (i j : ℕ) : f (i+1) (j+1) =
      if cell 493 t ((i:ℤ)-t) ((j:ℤ)-t) then 1 else 0 := by
    simp only [f]
    rw [show -(t:ℤ)-1+((i+1:ℕ):ℤ)=i-t by omega, show -(t:ℤ)-1+((j+1:ℕ):ℤ)=j-t by omega]
  change (∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1), f i j) = _
  rw [Finset.sum_range_succ']
  simp_rw [Finset.sum_range_succ', firstcol, firstrow, interior]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, mul_one, N, onCount]
  omega

theorem dyadic_count (m : ℕ) :
    blockCount (2^(m+1)-1) (2^(m+2)) (-((2^(m+1):ℕ):ℤ)) (-((2^(m+1):ℕ):ℤ)) =
    onCount 493 (2^(m+1)-1) + (2^(m+3)-1) := by
  have hp : 0 < 2^m := Nat.pow_pos (by decide)
  have hh : 0 < 2^(m+1) := Nat.pow_pos (by decide)
  have ha : 2^(m+1)-1 = 2*(2^m-1)+1 := by rw [pow_succ]; omega
  have hb : background (2^(m+1)-1) = true := ha ▸ background_odd _
  have hw : 2^(m+2) = 2*(2^(m+1)-1)+2 := by rw [pow_succ (2:ℕ) (m+1)]; omega
  have hc : -((2^(m+1):ℕ):ℤ) = -((2^(m+1)-1:ℕ):ℤ)-1 := by omega
  have he : 4*(2^(m+1)-1)+3 = 2^(m+3)-1 := by
    rw [pow_succ (2:ℕ) (m+2), pow_succ (2:ℕ) (m+1)]
    omega
  rw [hw,hc,padded_count _ hb,he]

end Blomberg493

namespace Blomberg493
open HL hiding cell
open OMA.S_oeis_a272544

abbrev HGrid := HL.Grid

private theorem same_cell (t : Nat) : HL.cell 493 t = cell 493 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x y
    simp only [HL.cell, cell, ih]

private def total (g : HGrid) (w : ℕ) (x y : ℤ) : ℕ :=
  ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w, (g (x+i) (y+j)).toNat

private theorem total_double (g : HGrid) (w : ℕ) (x y : ℤ) :
    total g (w+w) x y =
    total g w x y + total g w (x+w) y + total g w x (y+w) + total g w (x+w) (y+w) := by
  simp only [total, Finset.sum_range_add, Finset.sum_add_distrib, Int.natCast_add, add_assoc] <;> omega

theorem population_matches {n : ℕ} (q : Quad n) (g : HGrid) (x y : ℤ) (hm : Matches q g x y) :
    HL.pop q = total g (2^n) x y := by
  induction q generalizing x y with
  | leaf b =>
    have eq := hm 0 0 (by decide) (by decide)
    simpa [total, HL.pop, Quad.get] using congrArg Bool.toNat eq
  | @node n a b c d iha ihb ihc ihd =>
    obtain ⟨ha,hb,hc,hd⟩ := (matches_node ..).mp hm
    rw [HL.pop, iha _ _ ha, ihb _ _ hb, ihc _ _ hc, ihd _ _ hd,
      show 2^(n+1)=2^n+2^n by rw [pow_succ]; omega, total_double]

theorem pop_count (n t : ℕ) (q : Quad n) (x y : ℤ) (hm : Matches q (cell 493 t) x y) :
    HL.pop q = blockCount t (2^n) x y := by
  rw [population_matches q _ x y hm]
  unfold total blockCount
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  cases cell 493 t (x+i) (y+j) <;> rfl

theorem run_pop (m : ℕ) :
    HL.pop (HL.N 493 (m+1)) = onCount 493 (2^(m+1)-1) + (2^(m+3)-1) := by
  have h := HL.run_correct 493 (m+1)
  rw [← HL.cell_eq_evolve, same_cell] at h
  exact (pop_count _ _ _ _ _ h).trans (dyadic_count m)

end Blomberg493

namespace Blomberg493
open OMA.S_oeis_a272544

def poly493 (k : ℕ) : ℤ :=
  2142 * 4^(k+3) + 196 * 3^(k+2) - 531 * 2^(k+3) + 144 + 9*(2^(k+8)-1)

theorem poly493_rec (k : ℕ) :
    poly493 (k+4) = 10*poly493 (k+3) - 35*poly493 (k+2) + 50*poly493 (k+1) - 24*poly493 k := by
  simp only [poly493, pow_add]
  ring

theorem pop_polynomial (v : ℕ → ℤ) (v0 : v 0 = 15227) (v1 : v 1 = 61099)
    (v2 : v 2 = 244627) (v3 : v 3 = 978427)
    (hr : ∀ k, v (k+4) = 10*v (k+3) - 35*v (k+2) + 50*v (k+1) - 24*v k) :
    ∀ k, 9*v k = poly493 k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [v0]; decide
    | 1 => rw [v1]; decide
    | 2 => rw [v2]; decide
    | 3 => rw [v3]; decide
    | k+4 =>
      rw [hr k, poly493_rec k, ← ih (k+3) (by omega), ← ih (k+2) (by omega),
        ← ih (k+1) (by omega), ← ih k (by omega)]
      ring

theorem catalogue_formula
    (hc : ∀ k : ℕ, 9 * (HL.pop (HL.N 493 (k+6)) : ℤ) = poly493 k)
    (n : ℕ) (hn : 6 ≤ n) :
    ((onCount 493 (2^n-1) : ℕ) : ℚ) =
      (2142* (4:ℚ)^(n-3) + 196*(3:ℚ)^(n-4) - 531*(2:ℚ)^(n-3) + 144)/9 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 6 k]
  have h := hc k
  have hp := run_pop (k+5)
  have hpow : (1:ℕ) ≤ 2^(k+8) := Nat.one_le_pow _ _ (by decide)
  change HL.pop (HL.N 493 (k+6)) = onCount 493 (2^(k+6)-1) + (2^(k+8)-1) at hp
  rw [hp] at h
  simp only [poly493, Nat.cast_add, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  have h' : 9 * (onCount 493 (2^(k+6)-1) : ℤ) =
      2142* (4:ℤ)^(k+3) + 196*(3:ℤ)^(k+2) - 531*(2:ℤ)^(k+3) + 144 := by omega
  rw [show k+6-3=k+3 by omega, show k+6-4=k+2 by omega]
  apply (eq_div_iff (by norm_num : (9:ℚ) ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast h'

end Blomberg493

namespace Blomberg493
open C493
open OMA.S_oeis_a272544

private theorem pop_same {n : ℕ} (z : HL.Quad n) : C493.qpop z = HL.pop z := by
  induction z with
  | leaf b => rfl
  | node a b c d ha hb hc hd => simp only [C493.qpop, HL.pop, ha, hb, hc, hd]

private theorem dyadic_population (k : ℕ) : w k nuSym = HL.pop (HL.N 493 (k+6)) := by
  have hn : nuAt (k+6) = nuSym := by
    cases k with
    | zero => exact nu_facts.2.2.1
    | succ k => exact nuAt_high k
  have h := C493.window (k+5)
  unfold Window at h
  rw [hn] at h
  have hc : ∀ t, HL.cell 493 t = OMA.S_oeis_a272544.cell 493 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => funext x y; simp only [HL.cell, OMA.S_oeis_a272544.cell, ih]
  rw [hc] at h
  rw [w, pop_same]
  exact ((pop_count _ _ _ _ _ h).trans (dyadic_count (k+5))).trans (run_pop (k+5)).symm

theorem rule493 (n : ℕ) (hn : 6 ≤ n) :
    ((onCount 493 (2^n-1) : ℕ) : ℚ) =
      (2142* (4:ℚ)^(n-3) + 196*(3:ℚ)^(n-4) - 531*(2:ℚ)^(n-3) + 144)/9 := by
  apply catalogue_formula _ n hn
  intro k
  rw [← dyadic_population]
  obtain ⟨a,b,c,d⟩ := init_nu
  apply pop_polynomial (fun j => (w j nuSym : ℤ)) (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast c) (by exact_mod_cast d) _ k
  intro j
  have hj := rec_nu j
  omega

end Blomberg493

theorem OMA.solution : type_of% @OMA.S_oeis_a272544.main := Blomberg493.rule493
example : type_of% @_root_.OMA.S_oeis_a272544.main := _root_.OMA.solution
#print axioms OMA.solution
