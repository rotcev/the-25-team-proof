import Dual

namespace Covering

def incidenceBits (r : Nat → Bool) : List Nat → Nat
  | [] => 0
  | b :: bs => (if r b then 1 else 0) ||| ((incidenceBits r bs) <<< 1)

theorem rowBit_zero (r : Nat → Bool) (b : Nat) (bs : List Nat) :
    (incidenceBits r (b :: bs)).testBit 0 = r b := by
  cases h : r b <;> simp [incidenceBits, h, Nat.testBit_shiftLeft]

theorem rowBit_succ (r : Nat → Bool) (b : Nat) (bs : List Nat) (j : Nat) :
    (incidenceBits r (b :: bs)).testBit (j+1) = (incidenceBits r bs).testBit j := by
  have h₂ : (1 : Nat).testBit (j+1) = false := by
    exact Nat.testBit_two_pow_of_ne (n := 0) (m := j+1) (by omega)
  cases h : r b <;> simp [incidenceBits, h, Nat.testBit_shiftLeft, h₂]

theorem incidence_bounded (r : Nat → Bool) (bs : List Nat) :
    incidenceBits r bs < 2 ^ bs.length := by
  induction bs with
  | nil => change 0 < 1; decide
  | cons b bs ih =>
    change (if r b then 1 else 0) ||| (_ <<< 1) < 2^(bs.length+1)
    apply Nat.or_lt_two_pow
    · have h := Nat.two_pow_pos bs.length
      rw [Nat.pow_succ]
      split <;> omega
    · rw [Nat.shiftLeft_eq, Nat.pow_succ]
      change incidenceBits r bs * 2 < 2^bs.length * 2
      omega

theorem incidence_count (r q : Nat → Bool) (rows : List Nat) (n : Nat)
    (h : rows.length ≤ n) :
    (List.range n).countP (fun i => (incidenceBits r rows &&& incidenceBits q rows).testBit i) =
      rows.countP (fun b => r b && q b) := by
  induction rows generalizing n with
  | nil => simp [incidenceBits]
  | cons b bs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.range_succ_eq_map, List.countP_cons, List.countP_map, List.countP_cons]
      simp only [Function.comp_def, Nat.testBit_and, rowBit_zero, rowBit_succ]
      rw [← ih n (by simpa using h)]
      simp only [Nat.testBit_and]

theorem dualWeight_row (pred : Nat → Bool) (rows : List Nat) (h : rows.length ≤ 9) :
    dualWeights (incidenceBits pred rows) = rows.countP pred := by
  have ht := incidence_count pred pred rows 9 h
  simp only [Nat.and_self, Bool.and_self] at ht
  exact List.countP_eq_length_filter.symm.trans ht

theorem exact_dual_row (r q : Nat → Bool) (rows : List Nat) (h : rows.length ≤ 9) :
    meetsOnce (incidenceBits r rows) (incidenceBits q rows) = true ↔
      rows.countP (fun b => r b && q b) = 1 := by
  unfold meetsOnce dualWeights
  rw [← List.countP_eq_length_filter, incidence_count r q rows 9 h]
  exact beq_iff_eq

end Covering
