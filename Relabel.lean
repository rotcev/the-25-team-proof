import Covering

namespace Covering

def encode : List Nat → Nat
  | [] => 0
  | i :: rest => 2^i ||| encode rest

theorem encode_test (xs : List Nat) (i : Nat) :
    (encode xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons j xs ih =>
    simp only [encode, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem encode_bound (xs : List Nat) (n : Nat) (h : ∀ i ∈ xs, i < n) :
    encode xs < 2^n := by
  induction xs with
  | nil => simpa [encode] using Nat.two_pow_pos n
  | cons i xs ih =>
    change 2^i ||| encode xs < 2^n
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_of_lt (show 1 < 2 by decide) (h i (by simp)))
      (ih (fun j hj => h j (by simp [hj])))

def relabel (f : Nat → Nat) (b : Nat) : Nat :=
  encode ((List.range 14).filter (fun j => b.testBit (f j)))

theorem relabel_test (f : Nat → Nat) (b j : Nat) :
    (relabel f b).testBit j = (decide (j < 14) && b.testBit (f j)) := by
  apply Bool.eq_iff_iff.mpr
  simp [relabel, encode_test, List.mem_filter, List.mem_range]

theorem relabel_bound (f : Nat → Nat) (b : Nat) : relabel f b < 16384 :=
  encode_bound _ 14 (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)

theorem relabel_weight (f : Nat → Nat) (b : Nat)
    (hf : ((List.range 14).map f).Perm (List.range 14)) :
    weight (relabel f b) = weight b := by
  simp only [weight, ← List.countP_eq_length_filter]
  have eq : ((List.range 14).countP fun j => (relabel f b).testBit j) =
     (List.range 14).countP (fun j => b.testBit (f j)) := by
    apply List.countP_congr
    intro j hj
    simp [relabel_test, List.mem_range.mp hj]
  rw [eq]
  change (List.range 14).countP (b.testBit ∘ f) = _
  rw [← List.countP_map]
  exact hf.countP_eq b.testBit

theorem relabel_masks (f : Nat → Nat) (b k : Nat)
    (hf : ((List.range 14).map f).Perm (List.range 14))
    (hb : b ∈ masks k) : relabel f b ∈ masks k := by
  unfold masks at hb ⊢
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (relabel_bound f b), by
    rw [relabel_weight f _ hf]
    exact (List.mem_filter.mp hb).2⟩

theorem contains_iff_test (b t : Nat) :
    contains b t = true ↔ ∀ i, t.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i ht
    have q := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp h)
    simpa [ht] using q
  · intro h
    unfold contains
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    cases ht : t.testBit i
    · simp [ht]
    · simp [ht, h i ht]

theorem relabel_contains (f : Nat → Nat) {b t : Nat} (h : contains b t = true) :
    contains (relabel f b) (relabel f t) = true := by
  apply (contains_iff_test _ _).mpr
  intro i hi
  rw [relabel_test, Bool.and_eq_true_iff] at hi ⊢
  exact ⟨hi.1, (contains_iff_test _ _).mp h _ hi.2⟩

theorem relabel_inverse (f g : Nat → Nat) (b : Nat) (hb : b < 16384)
    (h₁ : ∀ j < 14, f j < 14) (h₂ : ∀ j < 14, g (f j) = j) :
    relabel f (relabel g b) = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 14
  · simp [relabel_test, hj, h₁ _ hj, h₂ _ hj]
  · have hb' : b < 2^j := by
      exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (show 2 > 0 by decide) (show 14 ≤ j by omega))
    simp [relabel_test, hj, Nat.testBit_lt_two_pow hb']

theorem relabel_covers (f g : Nat → Nat) (blocks : List Nat) (h : Covers blocks)
    (h₁ : ∀ j < 14, f j < 14) (h₂ : ∀ j < 14, g (f j) = j)
    (hg : ((List.range 14).map g).Perm (List.range 14)) : Covers (blocks.map (relabel f)) := by
  intro t ht
  obtain ⟨b, hb, hbt⟩ := h (relabel g t) (relabel_masks g t _ hg ht)
  refine ⟨relabel f b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
  have hit := relabel_contains f hbt
  have ht' : t < 16384 := List.mem_range.mp (List.mem_filter.mp ht).1
  rwa [relabel_inverse f g t ht' h₁ h₂] at hit

end Covering
