import FirstPartition

namespace Covering

theorem label_segment (left mid right : List Nat)
    (hnd : (left ++ mid ++ right).Nodup)
    (k : Nat) (hk : k < (left ++ mid ++ right).length) :
    labelAt (left ++ mid ++ right) k ∈ mid ↔
      left.length ≤ k ∧ k < left.length + mid.length := by
  have forIdx (j : Nat) (hj : j < mid.length) :
      labelAt (left ++ mid ++ right) (left.length+j) = mid[j] := by
    have hk' : left.length + j < (left ++ mid ++ right).length := by simp; omega
    rw [labelAt, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    congr 1
    omega
  constructor
  · intro h
    obtain ⟨j,hj,hval⟩ := List.mem_iff_getElem.mp h
    have e := (forIdx j hj).trans hval
    have h₁ := idx_lookup (left ++ mid ++ right) hnd k hk
    have h₂ := idx_lookup (left ++ mid ++ right) hnd (left.length+j) (by simp; omega)
    rw [e, h₁] at h₂
    omega
  · intro hi
    have h₁ : k - left.length < mid.length := by omega
    have e := forIdx (k-left.length) h₁
    rw [show left.length + (k-left.length) = k by omega] at e
    exact List.mem_iff_getElem.mpr ⟨_, h₁, e.symm⟩

theorem point_in_group_or_anchor (i j w k : Nat)
    (hij : contains w ((2^i) ||| (2^j)) = true) (hk : k < 14) :
    w.testBit k = true ↔ k ∈ [i,j] ∨ k ∈ groupFour i j w := by
  constructor
  · intro yes
    by_cases h : k = i ∨ k = j
    · exact Or.inl (by simpa using h)
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hk, by
        have hn₁ : k ≠ i := fun e => h (Or.inl e)
        have hn₂ : k ≠ j := fun e => h (Or.inr e)
        simp [hn₁,hn₂,yes]⟩)
  · intro h
    rcases h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact (testBit_contains_pt _ _).mp (contains_trans hij (or_incl_left _ _))
      · exact (testBit_contains_pt _ _).mp (contains_trans hij (or_incl_right _ _))
    · have h := (List.mem_filter.mp h).2
      exact (Bool.and_eq_true_iff.mp h).2

theorem normalized_group (i j w : Nat) (earlier later : List Nat)
    (hij : contains w ((2^i) ||| (2^j)) = true)
    (ls : List Nat) (eq : ls = [i,j] ++ earlier ++ groupFour i j w ++ later)
    (hperm : ls.Perm bitLabels) :
    relabel (labelAt ls) w =
      encode (bitLabels.filter (fun k => k < 2 ||
        (2 + earlier.length ≤ k && k < 2 + earlier.length + (groupFour i j w).length))) := by
  have nd := hperm.symm.nodup List.nodup_range
  have len : ls.length = 14 := hperm.length_eq
  have label := labeling ls hperm
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [relabel_test, Bool.and_eq_true_iff, decide_eq_true_eq, encode_test, List.mem_filter]
  by_cases hk : k < 14
  · have hk' : k < ls.length := by simpa [len] using hk
    have h₁ : labelAt ls k ∈ [i,j] ↔ k < 2 := by
      have e : ls = [] ++ [i,j] ++ (earlier ++ groupFour i j w ++ later) := by
        simp only [List.nil_append, eq, List.append_assoc]
      have p := label_segment [] [i,j] (earlier ++ groupFour i j w ++ later)
      rw [← e] at p
      simpa using p nd k hk'
    have h₂ := label_segment ([i,j] ++ earlier) (groupFour i j w) later
    rw [← eq] at h₂
    have h₃ := h₂ nd k hk'
    simp only [List.length_append, List.length_cons, List.length_nil] at h₃
    simp [bitLabels, hk, point_in_group_or_anchor i j w _ hij (label.fBound k hk), h₁, h₃]
  · simp [bitLabels, hk]


theorem relabel_or (f : Nat → Nat) (a b : Nat) :
    relabel f (a ||| b) = relabel f a ||| relabel f b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or]
  simp only [relabel_test, Nat.testBit_or]
  cases hk : decide (k < 14) <;> simp [hk]

theorem relabel_point (f g : Nat → Nat) (h : LabelPair f g) (i : Nat) (hi : i < 14) :
    relabel f (2^i) = 2^(g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 14
  · have he : i = f k ↔ g i = k := by
      constructor
      · intro e
        rw [e, h.gf k hk]
      · intro e
        rw [← e, h.fg i hi]
    simp [relabel_test, Nat.testBit_two_pow, hk, he]
  · have hgi := h.gBound i hi
    have ne : g i ≠ k := by omega
    simp [relabel_test, Nat.testBit_two_pow, hk, ne]

theorem relabel_contains_iff (f g : Nat → Nat) (h : LabelPair f g)
    (b p : Nat) (hb : b < 16384) (hp : p < 16384) :
    contains (relabel f b) (relabel f p) = contains b p := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hh
    have q := relabel_contains g hh
    rwa [relabel_inverse g f b hb h.gBound h.fg, relabel_inverse g f p hp h.gBound h.fg] at q
  · exact relabel_contains f

theorem relabel_through (f g : Nat → Nat) (hp : LabelPair f g)
    (xs : List Nat) (hL : Legal xs) (key : Nat) (hk : key < 16384) :
    ((xs.map (relabel f)).filter (fun b => contains b (relabel f key))) =
      (xs.filter (fun b => contains b key)).map (relabel f) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b hb
  exact relabel_contains_iff f g hp b key (hL b hb).1 hk

theorem first_pair_normalization (xs : List Nat) (hL : Legal xs) (hC : Covers xs)
    (i j : Nat) (hi : i < 14) (hj : j < 14) (hn : j ≠ i)
    (hdeg : degree xs ((2^i) ||| (2^j)) = 3) :
    ∃ f g, LabelPair f g ∧ f 0 = i ∧ f 1 = j ∧
      ((xs.map (relabel f)).filter (fun b => contains b 3)) = fixedLinkBase := by
  obtain ⟨a,b,c,eq,ha,hb,hc,hp⟩ := normalize_partition_data xs hL hC i j hi hj hn hdeg
  let labels := [i,j] ++ groupFour i j a ++ groupFour i j b ++ groupFour i j c
  let f := labelAt labels
  let g := fun k => labels.idxOf k
  have hpair : LabelPair f g := labeling labels hp
  have h₀ : f 0 = i := rfl
  have h₁ : f 1 = j := rfl
  have hgi : g i = 0 := by simpa [h₀] using hpair.gf 0 (by decide)
  have hgj : g j = 1 := by simpa [h₁] using hpair.gf 1 (by decide)
  have hkey : ((2^i) ||| (2^j)) < 16384 := Nat.or_lt_two_pow
    (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hi) (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hj)
  have mapped : relabel f ((2^i) ||| (2^j)) = 3 := by
    rw [relabel_or, relabel_point f g hpair i hi, relabel_point f g hpair j hj, hgi,hgj]
    rfl
  have acts := relabel_through f g hpair xs hL _ hkey
  rw [mapped, eq] at acts
  simp only [List.map_cons, List.map_nil] at acts
  have in3 (w : Nat) (h : w ∈ [a,b,c]) : contains w ((2^i) ||| (2^j)) = true :=
    (List.mem_filter.mp (eq ▸ h : w ∈ xs.filter (fun v => contains v ((2^i) ||| (2^j)) ))).2
  have ea := normalized_group i j a [] (groupFour i j b ++ groupFour i j c)
    (in3 a (by simp)) labels (by simp [labels, List.append_assoc]) hp
  have eb := normalized_group i j b (groupFour i j a) (groupFour i j c)
    (in3 b (by simp)) labels rfl hp
  have ec := normalized_group i j c (groupFour i j a ++ groupFour i j b) []
    (in3 c (by simp)) labels (by simp [labels, List.append_assoc]) hp
  rw [ha] at ea
  rw [ha,hb] at eb
  rw [List.length_append,ha,hb,hc] at ec
  rw [show relabel f a = 63 from ea, show relabel f b = 963 from eb, show relabel f c = 15363 from ec] at acts
  exact ⟨f,g,hpair,h₀,h₁,acts⟩

end Covering
#print axioms Covering.first_pair_normalization
