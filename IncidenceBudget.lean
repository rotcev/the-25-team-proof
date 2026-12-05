import TightBudget

namespace Covering

def deficits (fixed : List Nat) (required : Nat → Nat) : Nat :=
  (points.map (fun p => required p - degree fixed p)).sum

theorem bound_remaining_incidence (fixed rest : List Nat) (required : Nat → Nat)
    (hL : Legal rest)
    (h : ∀ p ∈ points, required p ≤ degree (fixed ++ rest) p) :
    deficits fixed required ≤ 6 * rest.length := by
  apply Nat.le_trans _ (point_budget rest hL)
  unfold deficits
  apply sum_map_mono
  intro p hp
  have t := h p hp
  simp only [degree, List.countP_append] at t ⊢
  omega

theorem deficits_inflate (fixed eligible : List Nat) (req : Nat → Nat)
    (hE : ∀ p ∈ eligible, p ∈ points)
    (hN : eligible.Nodup)
    (hD : ∀ p ∈ eligible, degree fixed p ≤ req p) :
    deficits fixed (fun p => req p + if eligible.contains p then 1 else 0) =
      deficits fixed req + eligible.length := by
  have split (xs : List Nat) :
      (xs.map (fun p => (req p - degree fixed p) + if eligible.contains p then 1 else 0)).sum =
      (xs.map (fun p => req p - degree fixed p)).sum + xs.countP (fun p => eligible.contains p) := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,List.countP_cons]
      omega
  have hl : ((points.filter (fun p => eligible.contains p)).length) = eligible.length := by
    have f : ∀ p ∈ points.filter (fun p => eligible.contains p), p ∈ eligible :=
      fun p hp => List.contains_iff_mem.mp (List.mem_filter.mp hp).2
    have g : ∀ p ∈ eligible, p ∈ points.filter (fun p => eligible.contains p) :=
      fun p hp => List.mem_filter.mpr ⟨hE p hp,List.contains_iff_mem.mpr hp⟩
    have pN : points.Nodup := by decide
    have h₁ := card_subset_nodup _ _ (List.filter_sublist.nodup pN) f
    have h₂ := card_subset_nodup _ _ hN g
    omega
  rw [deficits, deficits, ← hl, ← List.countP_eq_length_filter, ← split]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  cases h : eligible.contains p
  · simp [h]
  · have v := hD p (List.contains_iff_mem.mp h)
    simp [h]
    omega

theorem slack_forces_tight (fixed rest eligible : List Nat) (req : Nat → Nat)
    (hL : Legal rest)
    (h : ∀ p ∈ points, req p ≤ degree (fixed ++ rest) p)
    (hm : ∀ p ∈ eligible, p ∈ points) (hn : eligible.Nodup)
    (hd : ∀ p ∈ eligible, degree fixed p ≤ req p) :
    6 * rest.length < deficits fixed req + eligible.length →
      ∃ p ∈ eligible, degree (fixed ++ rest) p = req p := by
  intro cap
  classical
  by_cases R : ∃ p ∈ eligible, degree (fixed ++ rest) p = req p
  · exact R
  · exfalso
    have hi (p : Nat) (hp : p ∈ points) :
        req p + (if eligible.contains p then 1 else 0) ≤ degree (fixed ++ rest) p := by
      have lo := h p hp
      cases yes : eligible.contains p
      · simpa [yes] using lo
      · have no : degree (fixed ++ rest) p ≠ req p :=
          fun eq => R ⟨p,List.contains_iff_mem.mp yes,eq⟩
        simp only [yes, Bool.true_eq, if_true]
        omega
    have q := bound_remaining_incidence fixed rest _ hL hi
    rw [deficits_inflate fixed eligible req hm hn hd] at q
    omega

end Covering
#print axioms Covering.slack_forces_tight
