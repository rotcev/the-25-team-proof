import MinimumPoint
import LabelTools

namespace Covering

def bitLabels := List.range 14

def groupFour (p q : Nat) (b : Nat) :=
  bitLabels.filter (fun k => k != p && k != q && b.testBit k)

theorem pairLabelCheck :
    bitLabels.all (fun i => pairs.all (fun u => !contains u (2^i) ||
      bitLabels.any (fun j => j != i && u == ((2^i) ||| (2^j))))) = true := by
  native_decide

theorem tripleLabelCheck :
    bitLabels.all (fun i => (without bitLabels i).all (fun j =>
      (without (without bitLabels i) j).all (fun k =>
        triples.contains ((2^i) ||| (2^j) ||| (2^k))))) = true := by native_decide

theorem groupFourCheck :
    bitLabels.all (fun i => (without bitLabels i).all (fun j => teams.all (fun b =>
      !contains b ((2^i) ||| (2^j)) || (groupFour i j b).length == 4))) = true := by native_decide

theorem testBit_contains_pt (b k : Nat) :
    contains b (2^k) = true ↔ b.testBit k = true := by
  rw [contains_iff_test]
  constructor
  · intro h
    exact h k (by simp)
  · intro hh j hj
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    simpa [← hj] using hh

theorem normalize_partition_data (xs : List Nat) (hL : Legal xs) (hC : Covers xs)
    (i j : Nat) (hi : i < 14) (hj : j < 14) (hn : j ≠ i)
    (hdeg : degree xs ((2^i) ||| (2^j)) = 3) :
    ∃ a b c, (xs.filter (fun w => contains w ((2^i) ||| (2^j)))) = [a,b,c] ∧
      (groupFour i j a).length = 4 ∧
      (groupFour i j b).length = 4 ∧
      (groupFour i j c).length = 4 ∧
      ([i,j] ++ groupFour i j a ++ groupFour i j b ++ groupFour i j c).Perm bitLabels := by
  let pair : Nat := (2^i) ||| (2^j)
  let through := xs.filter (fun w => contains w pair)
  have ln : through.length = 3 := (List.countP_eq_length_filter (p := fun w => contains w pair)).symm.trans hdeg
  have hmem (w : Nat) (hw : w ∈ through) : w ∈ teams ∧ contains w pair = true := by
    exact ⟨legal_team hL (List.mem_filter.mp hw).1, (List.mem_filter.mp hw).2⟩
  have iMem : i ∈ bitLabels := List.mem_range.mpr hi
  have jMem : j ∈ without bitLabels i := List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hn]⟩
  have eachLen (w : Nat) (hw : w ∈ through) : (groupFour i j w).length = 4 := by
    obtain ⟨hwt, hwp⟩ := hmem w hw
    have fact := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp groupFourCheck i iMem) j jMem) w hwt
    change (!(contains w pair) || (groupFour i j w).length == 4) = true at fact
    simpa [hwp] using fact
  have split : ∃ a b c, through = [a,b,c] := by
    cases he : through with
    | nil => rw [he] at ln; simp at ln
    | cons a as =>
      cases as with
      | nil => rw [he] at ln; simp at ln
      | cons b bs =>
        cases bs with
        | nil => rw [he] at ln; simp at ln
        | cons c cs =>
          have hc : cs = [] := by
            rw [he] at ln
            apply List.length_eq_zero_iff.mp
            change cs.length + 1 + 1 + 1 = 3 at ln
            omega
          subst cs
          exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,hx⟩ := split
  have ha := eachLen a (by simp [hx])
  have hb := eachLen b (by simp [hx])
  have hc := eachLen c (by simp [hx])
  refine ⟨a,b,c,hx,ha,hb,hc, ?_⟩
  apply complete_list_perm bitLabels _ List.nodup_range
  · simp [bitLabels,ha,hb,hc]
  · intro k hk
    by_cases hh₁ : k = i
    · simp [hh₁]
    by_cases hh₂ : k = j
    · simp [hh₂]
    have kMem : k ∈ without (without bitLabels i) j :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hk, by simp [hh₁]⟩, by simp [hh₂]⟩
    have ht := List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tripleLabelCheck i iMem) j jMem) k kMem)
    obtain ⟨w, hw, hwp⟩ := hC _ ht
    have wIn : w ∈ through := List.mem_filter.mpr ⟨hw, contains_trans hwp (or_incl_left _ _)⟩
    have hkw : w.testBit k = true := (testBit_contains_pt _ _).mp (contains_trans hwp (or_incl_right _ _))
    have groupMem : k ∈ groupFour i j w := List.mem_filter.mpr ⟨hk, by simp [hh₁,hh₂,hkw]⟩
    simp only [hx, List.mem_cons, List.not_mem_nil, or_false] at wIn
    rcases wIn with rfl | rfl | rfl
    · simp [groupMem]
    · simp [groupMem]
    · simp [groupMem]

end Covering
#print axioms Covering.normalize_partition_data
