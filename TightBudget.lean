import MinimumPoint

namespace Covering

def highPoints (xs : List Nat) := points.filter (fun p => degree xs p > 10)

theorem total_with_excess (xs : List Nat) (vs : List Nat) (h : ∀ v ∈ vs, 10 ≤ degree xs v) :
    10 * vs.length + (vs.filter (fun p => degree xs p > 10)).length ≤ (vs.map (degree xs)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have lo := h v (by simp)
    have rest := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [gt_iff_lt] at rest
    simp only [List.length_cons, List.filter_cons, List.map_cons, List.sum_cons, gt_iff_lt]
    by_cases h' : 10 < degree xs v <;> simp [h'] <;> omega

theorem at_most_four_high (xs : List Nat) (hlen : xs.length ≤ 24) (hL : Legal xs) (hC : Covers xs) :
    (highPoints xs).length ≤ 4 := by
  have b := point_budget xs hL
  have h := total_with_excess xs points (fun p hp => min_degree xs p hp hL hC)
  have len : points.length = 14 := by decide
  unfold highPoints
  omega

theorem card_subset_nodup (a b : List Nat) (ha : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    have choose := hsub x (by simp)
    have nd := List.nodup_cons.mp ha
    have hnext : ∀ y ∈ xs, y ∈ b.erase x := by
      intro y hy
      have he : y ≠ x := by intro e; exact nd.1 (e ▸ hy)
      exact (List.mem_erase_of_ne he).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hlen := ih (b.erase x) nd.2 hnext
    rw [List.length_erase_of_mem choose] at hlen
    have hpos : 0 < b.length := List.length_pos_iff.mpr (List.ne_nil_of_mem choose)
    simp; omega

theorem any_five_have_tight (xs candidates : List Nat) (hlen : xs.length ≤ 24)
    (hL : Legal xs) (hC : Covers xs) (hN : candidates.Nodup) (hfive : 5 ≤ candidates.length)
    (hps : ∀ p ∈ candidates, p ∈ points) :
    ∃ p ∈ candidates, degree xs p = 10 := by
  classical
  by_cases h : ∃ p ∈ candidates, degree xs p = 10
  · exact h
  · exfalso
    have sub : ∀ p ∈ candidates, p ∈ highPoints xs := by
      intro p hp
      have hn : degree xs p ≠ 10 := fun e => h ⟨p,hp,e⟩
      have hm := min_degree xs p (hps p hp) hL hC
      exact List.mem_filter.mpr ⟨hps p hp, by simp; omega⟩
    have count := card_subset_nodup candidates (highPoints xs) hN sub
    have cap := at_most_four_high xs hlen hL hC
    omega

end Covering
#print axioms Covering.any_five_have_tight
