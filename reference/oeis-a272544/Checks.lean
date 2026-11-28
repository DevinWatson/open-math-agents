import HashLife
import Data

/-!
Definitions and the finite table checks of the Rule 493 certificate (kernel).  No Mathlib.

`q L s` is the block of side `2^L` named by symbol `s`; levels `L ≥ 8` all use one table
(`tbl8`), which is the scale-invariant dependency graph.
-/
set_option maxRecDepth 100000
namespace C493
open HL HL.Quad

def tbl (L : Nat) : Tree :=
  match L with
  | 2 => tbl2 | 3 => tbl3 | 4 => tbl4 | 5 => tbl5 | 6 => tbl6 | 7 => tbl7 | _ => tbl8

def size (L : Nat) : Nat :=
  match L with
  | 0 => 2 | 1 => 16
  | 2 => size2 | 3 => size3 | 4 => size4 | 5 => size5 | 6 => size6 | 7 => size7 | _ => size8

/-- Field `f` of symbol `s` of layer `L`: `0..3` children, `4` result, `5..13` tau, `14..17` rho. -/
def field (L s f : Nat) : Nat := ((tbl L).entry 234 s >>> (13 * f)) % 8192

def ch (L s j : Nat) : Nat := field L s j
def res (L s : Nat) : Nat := field L s 4
def tau (L s i : Nat) : Nat := field L s (5 + i)
def rho (L s i : Nat) : Nat := field L s (14 + i)

def bit (s i : Nat) : Bool := s.testBit i

/-- The denotation of a symbol (this is `lambda_L`). -/
def q : (L : Nat) → Nat → Quad L
  | 0, s => leaf (s % 2 == 1)
  | 1, s => node (leaf (bit s 0)) (leaf (bit s 1)) (leaf (bit s 2)) (leaf (bit s 3))
  | L + 2, s => node (q (L+1) (ch (L+2) s 0)) (q (L+1) (ch (L+2) s 1))
                     (q (L+1) (ch (L+2) s 2)) (q (L+1) (ch (L+2) s 3))

theorem q_node (L s : Nat) :
    q (L+2) s = node (q (L+1) (ch (L+2) s 0)) (q (L+1) (ch (L+2) s 1))
                     (q (L+1) (ch (L+2) s 2)) (q (L+1) (ch (L+2) s 3)) := rfl

/-! ### Exhaustive checking over a range -/

def allR (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | d + 1, a => allR p d a && allR p d (a + 2 ^ d)

theorem allR_spec (p : Nat → Bool) : ∀ d a i, allR p d a = true → a ≤ i → i < a + 2 ^ d → p i = true := by
  intro d
  induction d with
  | zero =>
    intro a i h h1 h2
    have : i = a := by simp at h2; omega
    subst this; exact h
  | succ d ih =>
    intro a i h h1 h2
    simp only [allR, Bool.and_eq_true] at h
    have hp : 2 ^ (d+1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases c : i < a + 2 ^ d
    · exact ih a i h.1 h1 c
    · exact ih (a + 2 ^ d) i h.2 (by omega) (by omega)

/-- `p s` for every `s < n` (all tables have fewer than `2^13` entries). -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.ble n 8192 && allR (fun s => bif Nat.blt s n then p s else true) 13 0

theorem allBelow_spec {n p} (h : allBelow n p = true) (s : Nat) (hs : s < n) : p s = true := by
  simp only [allBelow, Bool.and_eq_true] at h
  have hn : n ≤ 8192 := Nat.le_of_ble_eq_true h.1
  have := allR_spec _ 13 0 s h.2 (Nat.zero_le _) (by omega)
  have hb : Nat.blt s n = true := by simp [Nat.blt_eq, hs]
  simpa [hb] using this

/-! ### The local rule -/

/-- `c` is the quadruple of children of symbol `t` of layer `L`. -/
def isNode (L t a b c d : Nat) : Bool :=
  Nat.blt t (size L) && Nat.beq (ch L t 0) a && Nat.beq (ch L t 1) b &&
  Nat.beq (ch L t 2) c && Nat.beq (ch L t 3) d

/-- The macrostep obligation for symbol `s` of layer `L ≥ 3`. -/
def local_ (L s : Nat) : Bool :=
  let c0 := ch L s 0; let c1 := ch L s 1; let c2 := ch L s 2; let c3 := ch L s 3
  Nat.blt c0 (size (L-1)) && Nat.blt c1 (size (L-1)) && Nat.blt c2 (size (L-1)) &&
  Nat.blt c3 (size (L-1)) &&
  (let a0 := ch (L-1) c0 0; let a1 := ch (L-1) c0 1; let a2 := ch (L-1) c0 2; let a3 := ch (L-1) c0 3
   let b0 := ch (L-1) c1 0; let b1 := ch (L-1) c1 1; let b2 := ch (L-1) c1 2; let b3 := ch (L-1) c1 3
   let d0 := ch (L-1) c2 0; let d1 := ch (L-1) c2 1; let d2 := ch (L-1) c2 2; let d3 := ch (L-1) c2 3
   let e0 := ch (L-1) c3 0; let e1 := ch (L-1) c3 1; let e2 := ch (L-1) c3 2; let e3 := ch (L-1) c3 3
   isNode (L-1) (tau L s 0) a0 a1 a2 a3 && isNode (L-1) (tau L s 1) a1 b0 a3 b2 &&
   isNode (L-1) (tau L s 2) b0 b1 b2 b3 && isNode (L-1) (tau L s 3) a2 a3 d0 d1 &&
   isNode (L-1) (tau L s 4) a3 b2 d1 e0 && isNode (L-1) (tau L s 5) b2 b3 e0 e1 &&
   isNode (L-1) (tau L s 6) d0 d1 d2 d3 && isNode (L-1) (tau L s 7) d1 e0 d3 e2 &&
   isNode (L-1) (tau L s 8) e0 e1 e2 e3) &&
  (let r := fun i => res (L-1) (tau L s i)
   isNode (L-1) (rho L s 0) (r 0) (r 1) (r 3) (r 4) &&
   isNode (L-1) (rho L s 1) (r 1) (r 2) (r 4) (r 5) &&
   isNode (L-1) (rho L s 2) (r 3) (r 4) (r 6) (r 7) &&
   isNode (L-1) (rho L s 3) (r 4) (r 5) (r 7) (r 8)) &&
  isNode (L-1) (res L s) (res (L-1) (rho L s 0)) (res (L-1) (rho L s 1))
    (res (L-1) (rho L s 2)) (res (L-1) (rho L s 3))

/-- Level 2: the result is one direct step of the 4×4 block. -/
def local2 (s : Nat) : Bool :=
  Nat.blt (ch 2 s 0) 16 && Nat.blt (ch 2 s 1) 16 && Nat.blt (ch 2 s 2) 16 &&
  Nat.blt (ch 2 s 3) 16 && Nat.blt (res 2 s) 16 &&
  (let g := base 493 (q 2 s)
   let r := q 1 (res 2 s)
   (g.get 0 0 == r.get 0 0) && (g.get 1 0 == r.get 1 0) &&
   (g.get 0 1 == r.get 0 1) && (g.get 1 1 == r.get 1 1))

theorem chk2 : allBelow (size 2) local2 = true := by decide +kernel
theorem chk3 : allBelow (size 3) (local_ 3) = true := by decide +kernel
theorem chk4 : allBelow (size 4) (local_ 4) = true := by decide +kernel
theorem chk5 : allBelow (size 5) (local_ 5) = true := by decide +kernel
theorem chk6 : allBelow (size 6) (local_ 6) = true := by decide +kernel
theorem chk7 : allBelow (size 7) (local_ 7) = true := by decide +kernel
theorem chk8 : allBelow (size 8) (local_ 8) = true := by decide +kernel
theorem chk9 : allBelow (size 9) (local_ 9) = true := by decide +kernel

/-- Above level 9 every check is literally the level-9 check. -/
theorem local_uniform (L s : Nat) : local_ (L+9) s = local_ 9 s := rfl

theorem chk (L : Nat) (h : 3 ≤ L) (s : Nat) (hs : s < size L) : local_ L s = true := by
  match L, h, hs with
  | 3, _, hs => exact allBelow_spec chk3 s hs
  | 4, _, hs => exact allBelow_spec chk4 s hs
  | 5, _, hs => exact allBelow_spec chk5 s hs
  | 6, _, hs => exact allBelow_spec chk6 s hs
  | 7, _, hs => exact allBelow_spec chk7 s hs
  | 8, _, hs => exact allBelow_spec chk8 s hs
  | L+9, _, hs => rw [local_uniform]; exact allBelow_spec chk9 s hs

end C493
