import Links

namespace Covering

theorem link_need_is_triple :
    pairs.all (fun p => !(p &&& 7 == 0) || triples.contains (p ||| 1)) = true := by native_decide

theorem link_need_avoids_zero :
    pairs.all (fun p => !(p &&& 7 == 0) || !p.testBit 0) = true := by native_decide

theorem or_incl_left (p q : Nat) : contains (p ||| q) p = true := by
  apply (contains_iff_test _ _).mpr
  intro i hi
  simp [Nat.testBit_or, hi]

theorem or_incl_right (p q : Nat) : contains (p ||| q) q = true := by
  apply (contains_iff_test _ _).mpr
  intro i hi
  simp [Nat.testBit_or, hi]

theorem belongs_no_zero (b p : Nat) (hp : p.testBit 0 = false)
    (hh : contains (b ||| 1) p = true) : contains b p = true := by
  apply (contains_iff_test _ _).mpr
  intro i hi
  have hh := (contains_iff_test _ _).mp hh i hi
  have hi₀ : i ≠ 0 := by intro e; subst i; simp [hp] at hi
  have hj : (1 : Nat).testBit i = false := by
    have h := Nat.testBit_two_pow_of_ne (n := 0) (m := i) (Ne.symm hi₀)
    exact h
  simpa [Nat.testBit_or, hj] using hh

theorem normalized_link_requirements (mode : Nat) (rest others : List Nat)
    (hc : Covers (fixedLink mode ++ rest.map (fun b => b ||| 1) ++ others))
    (ho : ∀ b ∈ others, b.testBit 0 = false) :
    ∀ p ∈ linkNeed mode, ∃ b ∈ rest, contains b p = true := by
  intro p hp
  obtain ⟨hp', h⟩ := List.mem_filter.mp hp
  obtain ⟨hzero, hn⟩ := Bool.and_eq_true_iff.mp h
  have htri := List.all_eq_true.mp link_need_is_triple p hp'
  have hpf := List.all_eq_true.mp link_need_avoids_zero p hp'
  rw [hzero] at htri hpf
  simp only [Bool.not_true, Bool.false_or, List.contains_iff_mem, Bool.not_eq_true'] at htri hpf
  obtain ⟨b, hb, hb'⟩ := hc _ htri
  have yes : contains b p = true := contains_trans hb' (or_incl_left _ _)
  rcases List.mem_append.mp hb with hl|hr
  · rcases List.mem_append.mp hl with hl|hr
    · have yes' : (fixedLink mode).any (fun c => contains c p) = true := List.any_eq_true.mpr ⟨b,hl,yes⟩
      rw [yes'] at hn
      simp at hn
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
      exact ⟨c,hc,belongs_no_zero c p hpf yes⟩
  · have one := contains_trans hb' (or_incl_right p 1)
    have hasZero : b.testBit 0 = true := (contains_iff_test _ _).mp one 0 (by decide)
    rw [ho b hr] at hasZero
    exact Bool.noConfusion hasZero

end Covering
#print axioms Covering.normalized_link_requirements
