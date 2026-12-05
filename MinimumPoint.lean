import PairCover
import NormalizedLink

namespace Covering

def pointLink (xs : List Nat) (p : Nat) : List Nat :=
  (xs.filter (fun b => contains b p)).map (fun b => b ^^^ p)

theorem triCheck :
    points.all (fun p => (thirteen p).all (fun q => (without (thirteen p) q).all
      (fun r => triples.contains (p ||| q ||| r)))) = true := by native_decide

theorem teamRemovalCheck :
    points.all (fun p => teams.all (fun b =>
      !contains b p || (b ^^^ p) < 16384 && weight (b ^^^ p) == 5 && !contains (b ^^^ p) p)) = true := by
  native_decide

theorem teamRemovalOtherCheck :
    points.all (fun p => (thirteen p).all (fun q => p &&& q == 0)) = true := by native_decide

theorem removal_preserves (source p q : Nat) (hp : p &&& q = 0)
    (hq : contains source q = true) : contains (source ^^^ p) q = true := by
  apply (contains_iff_test _ _).mpr
  intro i hi
  have h₁ := congrArg (fun n : Nat => n.testBit i) hp
  simp [hi] at h₁
  have h₂ := (contains_iff_test _ _).mp hq i hi
  simp [Nat.testBit_xor, h₁, h₂]

theorem link_pairs (xs : List Nat) (p : Nat) (hp : p ∈ points) (hc : Covers xs) :
    PairCover (thirteen p) (pointLink xs p) := by
  intro q hq r hr hneq
  have hr' : r ∈ without (thirteen p) q := List.mem_filter.mpr ⟨hr, by simp [hneq.symm]⟩
  have ht := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp triCheck p hp) q hq) r hr')
  obtain ⟨b,hb,hbt⟩ := hc _ ht
  have hb₁ := contains_trans hbt (contains_trans (or_incl_left _ _) (or_incl_left _ _))
  have hb₂ := contains_trans hbt (contains_trans (or_incl_left _ _) (or_incl_right _ _))
  have hb₃ := contains_trans hbt (or_incl_right _ _)
  have hq' := beq_iff_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp teamRemovalOtherCheck p hp) q hq)
  have hr' := beq_iff_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp teamRemovalOtherCheck p hp) r hr)
  exact ⟨b ^^^ p, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb,hb₁⟩, rfl⟩,
    removal_preserves b p q hq' hb₂, removal_preserves b p r hr' hb₃⟩

theorem min_degree (xs : List Nat) (p : Nat) (hp : p ∈ points) (hl : Legal xs)
    (hc : Covers xs) : 10 ≤ degree xs p := by
  by_cases h : 10 ≤ degree xs p
  · exact h
  exfalso
  have small : (pointLink xs p).length ≤ 9 := by
    simp only [pointLink, List.length_map, ← List.countP_eq_length_filter]
    unfold degree at h
    omega
  have admissible : ∀ b ∈ pointLink xs p, b ∈ lowerPool p := by
    intro b hb
    unfold pointLink at hb
    obtain ⟨orig,hin,rfl⟩ := List.mem_map.mp hb
    obtain ⟨ho, hh⟩ := List.mem_filter.mp hin
    have test := List.all_eq_true.mp (List.all_eq_true.mp teamRemovalCheck p hp) orig (legal_team hl ho)
    simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at test
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr test.1.1, test.1.2⟩, test.2⟩
  exact no_nine_pair_cover p hp (pointLink xs p) admissible small (link_pairs xs p hp hc)

theorem tight_exists_unconditional (xs : List Nat) (hlen : xs.length ≤ 24)
    (hl : Legal xs) (hc : Covers xs) : ∃ p ∈ points, degree xs p = 10 :=
  exists_tight xs hl hlen (fun p hp => min_degree xs p hp hl hc)

theorem twenty_four_required (xs : List Nat) (hl : Legal xs) (hc : Covers xs) :
    24 ≤ xs.length := by
  have h := point_budget xs hl
  have d := sum_map_mono points (fun _ => 10) (degree xs)
    (fun p hp => min_degree xs p hp hl hc)
  rw [sum_const] at d
  have : points.length = 14 := by decide
  omega

end Covering
#print axioms Covering.min_degree
#print axioms Covering.twenty_four_required
