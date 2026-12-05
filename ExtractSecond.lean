import SecondVerify

namespace Covering

def secondKey (j : Nat) := 1 ||| (2^j)

def twoAdditional (xs : List Nat) (j : Nat) :=
  (xs.filter (fun b => contains b (secondKey j))).filter (fun b => !b.testBit 1)

theorem three_equals_bits (b : Nat) :
    contains b 3 = (b.testBit 0 && b.testBit 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff]
  constructor
  · intro h
    have h' : contains b ((2^0) ||| (2^1)) = true := h
    exact ⟨(testBit_contains_pt _ _).mp (contains_trans h' (or_incl_left _ _)),
      (testBit_contains_pt _ _).mp (contains_trans h' (or_incl_right _ _))⟩
  · intro h
    apply (contains_iff_test _ _).mpr
    intro i hi
    have hi' : ((2^0) ||| (2^1)).testBit i = true := hi
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi'
    rcases hi' with eq | eq <;> subst i
    · exact h.1
    · exact h.2

theorem second_equals_bits (b j : Nat) :
    contains b (secondKey j) = (b.testBit 0 && b.testBit j) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff]
  constructor
  · intro h
    exact ⟨(testBit_contains_pt _ _).mp (contains_trans h (or_incl_left _ _)),
      (testBit_contains_pt _ _).mp (contains_trans h (or_incl_right _ _))⟩
  · intro h
    apply (contains_iff_test _ _).mpr
    intro i hi
    simp only [secondKey, Nat.testBit_or, Bool.or_eq_true] at hi
    have hh : (1 : Nat).testBit i = true ↔ 0 = i := by
      change (2^0 : Nat).testBit i = true ↔ 0 = i
      rw [Nat.testBit_two_pow, decide_eq_true_eq]
    rw [hh, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    rcases hi with e|e <;> subst i
    · exact h.1
    · exact h.2

theorem first_second_overlap (xs : List Nat) (j : Nat)
    (h : xs.filter (fun b => contains b 3) = fixedLinkBase) :
    ((xs.filter (fun w => contains w (secondKey j))).filter (fun x => x.testBit 1)) =
       fixedLinkBase.filter (fun b => b.testBit j) := by
  rw [← h, List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro b hb
  simp only [three_equals_bits, second_equals_bits]
  simp [Bool.and_comm, Bool.and_left_comm]

theorem singleOverlap :
    (bitLabels.drop 2).all (fun j => (fixedLinkBase.filter (fun b => b.testBit j)).length == 1) = true := by
  native_decide

theorem second_two (xs : List Nat) (j : Nat) (hj : j ∈ bitLabels.drop 2)
    (h : xs.filter (fun b => contains b 3) = fixedLinkBase)
    (hd : degree xs (secondKey j) = 3) : (twoAdditional xs j).length = 2 := by
  have hlen : (xs.filter (fun b => contains b (secondKey j))).length = 3 :=
    List.countP_eq_length_filter.symm.trans hd
  have hsplit := (List.filter_append_perm (fun b : Nat => b.testBit 1)
    (xs.filter (fun b => contains b (secondKey j)))).length_eq
  rw [first_second_overlap xs j h, List.length_append, hlen,
    beq_iff_eq.mp (List.all_eq_true.mp singleOverlap j hj)] at hsplit
  change 1 + (twoAdditional xs j).length = 3 at hsplit
  omega

theorem secondPairUnion (xs : List Nat) (j a b : Nat) (hj : j ∈ bitLabels.drop 2)
    (hL : Legal xs) (hC : Covers xs)
    (hbase : xs.filter (fun w => contains w 3) = fixedLinkBase)
    (hab : (twoAdditional xs j).Perm [a,b]) : hasFullUnion j a b = true := by
  have split := List.filter_append_perm (fun b : Nat => b.testBit 1)
    (xs.filter (fun b => contains b (secondKey j)))
  rw [first_second_overlap xs j hbase] at split
  have all := (hab.append_left (fixedLinkBase.filter (fun x => x.testBit j))).symm.trans split
  have jprops : j < 14 ∧ j ≠ 0 := by
    have q : (List.range 14).drop 2 = (List.range 12).map (fun i => i + 2) := by decide
    unfold bitLabels at hj
    rw [q] at hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp hk
    omega
  have valid (w : Nat) (hw : w ∈ [a,b] ++ fixedLinkBase.filter (fun x => x.testBit j)) :
      w ∈ xs.filter (fun v => contains v (secondKey j)) := by
    have h := List.mem_append.mp hw
    exact all.subset (List.mem_append.mpr (h.elim Or.inr Or.inl))
  have aPair := (List.mem_filter.mp (valid a (by simp))).2
  have unionBit (start : Nat) (ws : List Nat) (k : Nat) :
    (ws.foldl (· ||| ·) start).testBit k =
      (start.testBit k || ws.any (fun w => w.testBit k)) := by
    induction ws generalizing start with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]
  unfold hasFullUnion
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro k
  rw [unionBit, Nat.testBit_or]
  change ((a.testBit k || b.testBit k) ||
    (List.filter (fun w => w.testBit j) fixedLinkBase).any (fun w => w.testBit k)) =
    (2^14 - 1 : Nat).testBit k
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 14
  · simp only [hk, decide_true]
    by_cases hk0 : k = 0
    · have h := (Bool.and_eq_true_iff.mp (show (a.testBit 0 && a.testBit j) = true by
          simpa [second_equals_bits] using aPair)).1
      simp [hk0,h]
    by_cases hkj : k = j
    · have h := (Bool.and_eq_true_iff.mp (show (a.testBit 0 && a.testBit j) = true by
          simpa [second_equals_bits] using aPair)).2
      simp [hkj,h]
    have km : k ∈ without (without bitLabels 0) j :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [hk0]⟩, by simp [hkj]⟩
    have jm : j ∈ without bitLabels 0 := List.mem_filter.mpr ⟨List.mem_range.mpr jprops.1, by simp [jprops.2]⟩
    have ht := List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tripleLabelCheck 0 (by decide)) j jm) k km)
    obtain ⟨v,hv,hvr⟩ := hC _ ht
    have vPair : v ∈ xs.filter (fun w => contains w (secondKey j)) :=
      List.mem_filter.mpr ⟨hv, contains_trans hvr (or_incl_left _ _)⟩
    have hbit := (testBit_contains_pt _ _).mp (contains_trans hvr (or_incl_right _ _))
    rcases List.mem_append.mp (all.symm.subset vPair) with hcase | hcase
    · have yes := List.any_eq_true.mpr
          (show ∃ x ∈ (fixedLinkBase.filter (fun w => w.testBit j)), x.testBit k = true from ⟨v,hcase,hbit⟩)
      simp [yes]
    · simp at hcase
      rcases hcase with eq | eq <;> subst v <;> simp [hbit]
  · have bounded (w : Nat) (hw : w ∈ [a,b] ++ fixedLinkBase.filter (fun x => x.testBit j)) :
        w.testBit k = false := by
      have x := (hL w (List.mem_filter.mp (valid w hw)).1).1
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le x (Nat.pow_le_pow_right (n := 2) (i := 14) (j := k) (by decide) (show 14 ≤ k by omega)))
    have ha := bounded a (by simp)
    have hb := bounded b (by simp)
    have hs : ((List.filter (fun w => w.testBit j) fixedLinkBase).any (fun w => w.testBit k)) = false := by
      cases h : (List.filter (fun w => w.testBit j) fixedLinkBase).any (fun w => w.testBit k) with
      | false => rfl
      | true =>
        obtain ⟨v,hv,hvb⟩ := List.any_eq_true.mp h
        exact Bool.noConfusion ((bounded v (List.mem_append_right _ hv)).symm.trans hvb)
    simp [hk,ha,hb,hs]

end Covering
