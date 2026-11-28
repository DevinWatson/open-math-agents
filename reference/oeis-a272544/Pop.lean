import Cert

/-! Populations: the incidence recurrence and its annihilator `x(x-1)(x-2)(x-3)(x-4)`.  No Mathlib. -/
set_option maxRecDepth 100000
namespace C493
open HL HL.Quad

def qpop : {n : Nat} → Quad n → Nat
  | _, leaf b => b.toNat
  | _, node a b c d => qpop a + qpop b + qpop c + qpop d

def popTbl (L : Nat) : Tree :=
  match L with
  | 2 => pop2 | 3 => pop3 | 4 => pop4 | 5 => pop5 | 6 => pop6 | _ => pop7

def popV (L s : Nat) : Nat :=
  if L = 1 then (bit s 0).toNat + (bit s 1).toNat + (bit s 2).toNat + (bit s 3).toNat
  else (popTbl L).entry 32 s % 4294967296

def popChk (L s : Nat) : Bool :=
  Nat.blt (ch L s 0) (size (L-1)) && Nat.blt (ch L s 1) (size (L-1)) &&
  Nat.blt (ch L s 2) (size (L-1)) && Nat.blt (ch L s 3) (size (L-1)) &&
  Nat.beq (popV L s) (popV (L-1) (ch L s 0) + popV (L-1) (ch L s 1) +
    popV (L-1) (ch L s 2) + popV (L-1) (ch L s 3))

theorem pc2 : allBelow (size 2) (popChk 2) = true := by decide +kernel
theorem pc3 : allBelow (size 3) (popChk 3) = true := by decide +kernel
theorem pc4 : allBelow (size 4) (popChk 4) = true := by decide +kernel
theorem pc5 : allBelow (size 5) (popChk 5) = true := by decide +kernel
theorem pc6 : allBelow (size 6) (popChk 6) = true := by decide +kernel
theorem pc7 : allBelow (size 7) (popChk 7) = true := by decide +kernel

theorem pop_step (L s : Nat)
    (h : popChk (L+2) s = true)
    (ih : ∀ t, t < size (L+1) → qpop (q (L+1) t) = popV (L+1) t) :
    qpop (q (L+2) s) = popV (L+2) s := by
  simp only [popChk, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have e : L + 2 - 1 = L + 1 := rfl
  rw [e] at h0 h1 h2 h3 h4
  rw [Nat.eq_of_beq_eq_true h4, q_node]
  simp only [qpop]
  rw [ih _ h0, ih _ h1, ih _ h2, ih _ h3]

theorem pop1 : ∀ s, s < size 1 → qpop (q 1 s) = popV 1 s := fun _ _ => rfl

theorem p2 (s) (h : s < size 2) : qpop (q 2 s) = popV 2 s :=
  pop_step 0 s (allBelow_spec pc2 s h) pop1
theorem p3 (s) (h : s < size 3) : qpop (q 3 s) = popV 3 s :=
  pop_step 1 s (allBelow_spec pc3 s h) p2
theorem p4 (s) (h : s < size 4) : qpop (q 4 s) = popV 4 s :=
  pop_step 2 s (allBelow_spec pc4 s h) p3
theorem p5 (s) (h : s < size 5) : qpop (q 5 s) = popV 5 s :=
  pop_step 3 s (allBelow_spec pc5 s h) p4
theorem p6 (s) (h : s < size 6) : qpop (q 6 s) = popV 6 s :=
  pop_step 4 s (allBelow_spec pc6 s h) p5
theorem p7 (s) (h : s < size 7) : qpop (q 7 s) = popV 7 s :=
  pop_step 5 s (allBelow_spec pc7 s h) p6

/-! ### The uniform levels -/

def vecTbl (i : Nat) : Tree :=
  match i with
  | 0 => vec0 | 1 => vec1 | 2 => vec2 | 3 => vec3 | 4 => vec4 | _ => vec5

def V (i s : Nat) : Nat := (vecTbl i).entry 32 s % 4294967296

def sumCh (f : Nat → Nat) (s : Nat) : Nat := f (ch 8 s 0) + f (ch 8 s 1) + f (ch 8 s 2) + f (ch 8 s 3)

def vecChk (s : Nat) : Bool :=
  Nat.blt (ch 8 s 0) size8 && Nat.blt (ch 8 s 1) size8 && Nat.blt (ch 8 s 2) size8 &&
  Nat.blt (ch 8 s 3) size8 &&
  Nat.beq (V 0 s) (popV 7 s) &&
  Nat.beq (V 1 s) (sumCh (V 0) s) && Nat.beq (V 2 s) (sumCh (V 1) s) &&
  Nat.beq (V 3 s) (sumCh (V 2) s) && Nat.beq (V 4 s) (sumCh (V 3) s) &&
  Nat.beq (V 5 s) (sumCh (V 4) s) &&
  Nat.beq (V 5 s + 35 * V 3 s + 24 * V 1 s) (10 * V 4 s + 50 * V 2 s)

theorem vc : allBelow size8 vecChk = true := by decide +kernel

theorem nu_facts :
    size 7 = size8 ∧ nuSym < size8 ∧ nuAt 6 = nuSym ∧
    V 4 nuSym + 35 * V 2 nuSym + 24 * V 0 nuSym = 10 * V 3 nuSym + 50 * V 1 nuSym ∧
    V 0 nuSym = 15227 ∧ V 1 nuSym = 61099 ∧ V 2 nuSym = 244627 ∧ V 3 nuSym = 978427 := by
  decide +kernel

/-- Population of symbol `s` at level `7 + j`. -/
def w (j s : Nat) : Nat := qpop (q (j+7) s)

theorem vc_spec (s : Nat) (h : s < size8) :
    (ch 8 s 0 < size8 ∧ ch 8 s 1 < size8 ∧ ch 8 s 2 < size8 ∧ ch 8 s 3 < size8) ∧
    V 0 s = popV 7 s ∧ V 1 s = sumCh (V 0) s ∧ V 2 s = sumCh (V 1) s ∧ V 3 s = sumCh (V 2) s ∧
    V 4 s = sumCh (V 3) s ∧ V 5 s = sumCh (V 4) s ∧
    V 5 s + 35 * V 3 s + 24 * V 1 s = 10 * V 4 s + 50 * V 2 s := by
  have k := allBelow_spec vc s h
  simp only [vecChk, Bool.and_eq_true, Nat.blt_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, r⟩ := k
  exact ⟨⟨c0, c1, c2, c3⟩, Nat.eq_of_beq_eq_true a0, Nat.eq_of_beq_eq_true a1,
    Nat.eq_of_beq_eq_true a2, Nat.eq_of_beq_eq_true a3, Nat.eq_of_beq_eq_true a4,
    Nat.eq_of_beq_eq_true a5, Nat.eq_of_beq_eq_true r⟩

theorem w_succ (j s : Nat) : w (j+1) s = sumCh (w j) s := by
  unfold w sumCh
  rw [show j + 1 + 7 = (j+6)+2 from rfl, q_node]
  rfl

theorem sumCh_congr {f g : Nat → Nat} (h : ∀ t, t < size8 → f t = g t) (s : Nat) (hs : s < size8) :
    sumCh f s = sumCh g s := by
  obtain ⟨⟨c0, c1, c2, c3⟩, -⟩ := vc_spec s hs
  unfold sumCh; rw [h _ c0, h _ c1, h _ c2, h _ c3]

theorem w0 (s) (h : s < size8) : w 0 s = V 0 s := by
  rw [(vc_spec s h).2.1]
  exact p7 s (by rw [nu_facts.1]; exact h)

theorem w_next (j : Nat) (f g : Nat → Nat) (ih : ∀ t, t < size8 → w j t = f t)
    (hg : ∀ s, s < size8 → g s = sumCh f s) : ∀ s, s < size8 → w (j+1) s = g s := by
  intro s hs
  rw [w_succ, hg s hs]
  exact sumCh_congr ih s hs

theorem w1 : ∀ s, s < size8 → w 1 s = V 1 s := w_next 0 _ _ w0 fun s h => (vc_spec s h).2.2.1
theorem w2 : ∀ s, s < size8 → w 2 s = V 2 s := w_next 1 _ _ w1 fun s h => (vc_spec s h).2.2.2.1
theorem w3 : ∀ s, s < size8 → w 3 s = V 3 s := w_next 2 _ _ w2 fun s h => (vc_spec s h).2.2.2.2.1
theorem w4 : ∀ s, s < size8 → w 4 s = V 4 s := w_next 3 _ _ w3 fun s h => (vc_spec s h).2.2.2.2.2.1
theorem w5 : ∀ s, s < size8 → w 5 s = V 5 s := w_next 4 _ _ w4 fun s h => (vc_spec s h).2.2.2.2.2.2.1

theorem rec_all : ∀ (j s : Nat), s < size8 →
    w (j+5) s + 35 * w (j+3) s + 24 * w (j+1) s = 10 * w (j+4) s + 50 * w (j+2) s := by
  intro j
  induction j with
  | zero =>
    intro s h
    simp only [Nat.zero_add]
    rw [w1 s h, w2 s h, w3 s h, w4 s h, w5 s h]
    exact (vc_spec s h).2.2.2.2.2.2.2
  | succ j ih =>
    intro s h
    obtain ⟨⟨c0, c1, c2, c3⟩, -⟩ := vc_spec s h
    have h0 := ih _ c0
    have h1 := ih _ c1
    have h2 := ih _ c2
    have h3 := ih _ c3
    rw [show j+1+5 = (j+5)+1 by omega, show j+1+3 = (j+3)+1 by omega,
      show j+1+1 = (j+1)+1 from rfl, show j+1+4 = (j+4)+1 by omega,
      show j+1+2 = (j+2)+1 by omega, w_succ (j+5), w_succ (j+3), w_succ (j+1), w_succ (j+4),
      w_succ (j+2)]
    unfold sumCh
    omega

/-- The weight of the initial symbol `nu` obeys the order-four recurrence at every level. -/
theorem rec_nu (j : Nat) :
    w (j+4) nuSym + 35 * w (j+2) nuSym + 24 * w j nuSym
      = 10 * w (j+3) nuSym + 50 * w (j+1) nuSym := by
  have h := nu_facts.2.1
  cases j with
  | zero =>
    simp only [Nat.zero_add]
    rw [w0 _ h, w1 _ h, w2 _ h, w3 _ h, w4 _ h]
    exact nu_facts.2.2.2.1
  | succ j =>
    rw [show j+1+4 = j+5 by omega, show j+1+2 = j+3 by omega, show j+1+3 = j+4 by omega,
      show j+1+1 = j+2 by omega]
    exact rec_all j _ h

theorem init_nu :
    w 0 nuSym = 15227 ∧ w 1 nuSym = 61099 ∧ w 2 nuSym = 244627 ∧ w 3 nuSym = 978427 := by
  have h := nu_facts.2.1
  obtain ⟨-, -, -, -, a, b, c, d⟩ := nu_facts
  exact ⟨(w0 _ h).trans a, (w1 _ h).trans b, (w2 _ h).trans c, (w3 _ h).trans d⟩

end C493
