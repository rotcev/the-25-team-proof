import Counting

namespace Covering

def partnerPairs (p : Nat) := pairs.filter (fun q => contains q p)

theorem partner_count : points.all (fun p => (partnerPairs p).length == 13) = true := by native_decide

theorem partner_contrib :
    points.all (fun p => teams.all (fun b =>
      (partnerPairs p).countP (contains b) == if contains b p then 5 else 0)) = true := by
  native_decide

theorem partner_incidence (blocks : List Nat) (p : Nat) (hp : p ∈ points)
    (hl : Legal blocks) :
    ((partnerPairs p).map (degree blocks)).sum = 5 * degree blocks p := by
  have hh (xs : List Nat) :
    (xs.map (fun b => if contains b p then 5 else 0)).sum = 5 * degree xs p := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, degree, List.countP_cons] at ih ⊢
      split <;> omega
  have eq := incidence_swap (partnerPairs p) blocks (fun q b => contains b q)
  unfold degree at ⊢
  rw [eq]
  have hr (b : Nat) (hb : b ∈ blocks) :
      (partnerPairs p).countP (contains b) = if contains b p then 5 else 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp partner_contrib p hp) b (legal_team hl hb))
  have maps : blocks.map (fun b => (partnerPairs p).countP (contains b)) =
    blocks.map (fun b => if contains b p then 5 else 0) := List.map_congr_left hr
  rw [maps, hh]
  rfl

theorem countAtThree (xs : List α) (d : α → Nat)
    (hl : ∀ x ∈ xs, 3 ≤ d x) :
    4 * xs.length ≤ (xs.map d).sum + xs.countP (fun x => d x == 3) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have low := hl x (by simp)
    have rest := ih (fun p h => hl p (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.countP_cons, beq_iff_eq]
    change 4 * (xs.length+1) ≤ d x + (xs.map d).sum +
      (xs.countP (fun x => d x == 3) + if d x = 3 then 1 else 0)
    split <;> omega

theorem has_two_partners (blocks : List Nat) (p : Nat) (hp : p ∈ points)
    (hl : Legal blocks) (hc : Covers blocks) (hd : degree blocks p = 10) :
    ∃ q ∈ partnerPairs p, ∃ r ∈ partnerPairs p,
      q ≠ r ∧ degree blocks q = 3 ∧ degree blocks r = 3 := by
  have h := countAtThree (partnerPairs p) (degree blocks) (fun q hq =>
    pair_minimum blocks hl hc q (List.mem_filter.mp hq).1)
  have hlen := beq_iff_eq.mp (List.all_eq_true.mp partner_count p hp)
  rw [hlen, partner_incidence blocks p hp hl, hd, List.countP_eq_length_filter] at h
  let pairs3 := (partnerPairs p).filter (fun q => degree blocks q == 3)
  have len : 2 ≤ pairs3.length := by unfold pairs3; omega
  have ns : pairs3.Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range))
  cases he : pairs3 with
  | nil => rw [he] at len; simp at len
  | cons q qs =>
    cases qs with
    | nil => rw [he] at len; simp at len
    | cons r rest =>
      have hq : q ∈ pairs3 := by rw [he]; simp
      have hr : r ∈ pairs3 := by rw [he]; simp
      obtain ⟨hq, hq'⟩ := List.mem_filter.mp hq
      obtain ⟨hr, hr'⟩ := List.mem_filter.mp hr
      rw [he] at ns
      exact ⟨q, hq, r, hr, fun eq => (List.nodup_cons.mp ns).1 (by simp [eq]),
        beq_iff_eq.mp hq', beq_iff_eq.mp hr'⟩

end Covering
#print axioms Covering.has_two_partners
