import DualRows
import SmallLink
import TightPairs

namespace Covering

def without (ps : List Nat) (p : Nat) := ps.filter (fun q => q != p)
def thirteen (p : Nat) := without points p
def lowerPool (p : Nat) := (masks 5).filter (fun b => !contains b p)

def PairCover (ps rows : List Nat) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → ∃ b ∈ rows, contains b p = true ∧ contains b q = true

def pairDegree (rows : List Nat) (p q : Nat) :=
  rows.countP (fun b => contains b p && contains b q)

theorem thirteen_counts :
    points.all (fun p => (thirteen p).length == 13 &&
      (thirteen p).all (fun q => (without (thirteen p) q).length == 12)) = true := by native_decide

theorem thirteen_caps :
    points.all (fun p => (lowerPool p).all (fun b => (thirteen p).countP (contains b) == 5 &&
      (thirteen p).all (fun q =>
        ((without (thirteen p) q).countP (contains b)) == (if contains b q then 4 else 5)))) = true := by
  native_decide

theorem count_indicator (rows : List Nat) (test : Nat → Bool) (k : Nat) :
    (rows.map (fun b => if test b then k else 0)).sum = k * rows.countP test := by
  induction rows with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, Nat.mul_add]
    split <;> simp_all [Nat.add_comm]

theorem thirteen_point_sum (excl : Nat) (he : excl ∈ points) (rows : List Nat)
    (hr : ∀ b ∈ rows, b ∈ lowerPool excl) :
    ((thirteen excl).map (degree rows)).sum = 5 * rows.length := by
  unfold degree
  rw [incidence_swap (thirteen excl) rows (fun p b => contains b p), ← sum_const rows]
  congr 1
  apply List.map_congr_left
  intro b hb
  have this := List.all_eq_true.mp (List.all_eq_true.mp thirteen_caps excl he) b (hr b hb)
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp this).1

theorem pairs_around (excl p : Nat) (he : excl ∈ points) (hp : p ∈ thirteen excl) (rows : List Nat)
    (hr : ∀ b ∈ rows, b ∈ lowerPool excl) :
    ((without (thirteen excl) p).map (pairDegree rows p)).sum = 4 * degree rows p := by
  unfold pairDegree
  rw [incidence_swap _ rows (fun q b => contains b p && contains b q)]
  have z : (rows.map (fun b => (without (thirteen excl) p).countP
      (fun q => contains b p && contains b q))) =
      (rows.map (fun b => if contains b p then 4 else 0)) := by
    apply List.map_congr_left
    intro b hb
    cases h : contains b p with
    | false => simp [h]
    | true =>
      have this := List.all_eq_true.mp (List.all_eq_true.mp thirteen_caps excl he) b (hr b hb)
      have hcap := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp this).2 p hp)
      simpa [h] using hcap
  rw [z, count_indicator]
  rfl

theorem pairDegree_pos (ps rows : List Nat) (hc : PairCover ps rows)
    (p q : Nat) (hp : p ∈ ps) (hq : q ∈ ps) (hne : p ≠ q) :
    1 ≤ pairDegree rows p q := by
  obtain ⟨b, hb, h₁, h₂⟩ := hc p hp q hq hne
  exact List.countP_pos_iff.mpr ⟨b, hb, Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩⟩

theorem low_degree_info (excl p : Nat) (he : excl ∈ points) (hp : p ∈ thirteen excl)
    (rows : List Nat) (hr : ∀ b ∈ rows, b ∈ lowerPool excl)
    (hc : PairCover (thirteen excl) rows) :
    3 ≤ degree rows p ∧ (degree rows p = 3 → ∀ q ∈ thirteen excl, p ≠ q →
        pairDegree rows p q = 1) := by
  have h := pairs_around excl p he hp rows hr
  have hn : (without (thirteen excl) p).length = 12 :=
    beq_iff_eq.mp (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp thirteen_counts excl he)).2 p hp)
  have witness (q : Nat) (hq : q ∈ without (thirteen excl) p) : 1 ≤ pairDegree rows p q := by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hq
    have hne : q ≠ p := by simpa using h₂
    exact pairDegree_pos _ _ hc _ _ hp h₁ hne.symm
  have total := sum_map_mono (without (thirteen excl) p) (fun _ => 1) _ witness
  rw [sum_const, hn, h] at total
  refine ⟨by omega, ?_⟩
  intro low q hq hneq
  have ub : ((without (thirteen excl) p).map (pairDegree rows p)).sum ≤ 1 * (without (thirteen excl) p).length := by
    rw [h, hn, low]; decide
  exact sum_eq_each_lower _ _ _ witness ub q (List.mem_filter.mpr ⟨hq, by simp [hneq.symm]⟩)


theorem no_nine_pair_cover (excl : Nat) (he : excl ∈ points) (rows : List Nat)
    (hr : ∀ b ∈ rows, b ∈ lowerPool excl) (hlen : rows.length ≤ 9)
    (hc : PairCover (thirteen excl) rows) : False := by
  let ps := thirteen excl
  let small := ps.filter (fun p => degree rows p == 3)
  have h13 : ps.length = 13 := beq_iff_eq.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp thirteen_counts excl he)).1
  have degreeMin : ∀ p ∈ ps, 3 ≤ degree rows p :=
    fun p hp => (low_degree_info excl p he hp rows hr hc).1
  have total : (ps.map (degree rows)).sum = 5 * rows.length :=
    thirteen_point_sum excl he rows hr
  have hsb : 7 ≤ small.length := by
    have ht := countAtThree ps (degree rows) degreeMin
    rw [h13, total, List.countP_eq_length_filter] at ht
    change _ ≤ _ + small.length at ht
    omega
  obtain ⟨outside, ho, hn⟩ : ∃ p ∈ ps, degree rows p ≠ 3 := by
    classical
    by_cases h : ∃ p ∈ ps, degree rows p ≠ 3
    · exact h
    · exfalso
      have hm : (ps.map (degree rows)).sum = (ps.map (fun _ => 3)).sum := by
        apply congrArg List.sum
        exact List.map_congr_left (fun p hp => Classical.byContradiction (fun hl => h ⟨p, hp, hl⟩))
      rw [sum_const, h13, total] at hm
      omega
  let sel := small.take 7
  let bits (p : Nat) := incidenceBits (fun b => contains b p) rows
  let raw := sel.map bits
  let ordered := raw.mergeSort (fun a b => a ≤ b)
  have selLow (p : Nat) (hp : p ∈ sel) : p ∈ ps ∧ degree rows p = 3 := by
    have hp' : p ∈ small := List.mem_of_mem_take hp
    exact ⟨(List.mem_filter.mp hp').1, beq_iff_eq.mp (List.mem_filter.mp hp').2⟩
  have hlm (p : Nat) (hp : p ∈ sel) (q : Nat) (hq : q ∈ ps) (hne : p ≠ q) :
      meetsOnce (bits p) (bits q) = true := by
    have ⟨hm, hh⟩ := selLow p hp
    exact (exact_dual_row _ _ rows hlen).mpr
      ((low_degree_info excl p he hm rows hr hc).2 hh q hq hne)
  have ptsNd : points.Nodup := by decide
  have nodup : sel.Nodup := (List.take_sublist 7 small).nodup
    (List.filter_sublist.nodup (List.filter_sublist.nodup ptsNd))
  have forAny : ∀ x ∈ raw, x ∈ dualTriples := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hwt : dualWeights (bits p) = 3 := (dualWeight_row _ rows hlen).trans (selLow p hp).2
    have hb : bits p < 512 :=
      Nat.lt_of_lt_of_le (incidence_bounded _ rows) (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, beq_iff_eq.mpr hwt⟩
  have rawPair : raw.Pairwise (fun a b => a ≠ b ∧ meetsOnce a b = true) := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (by
      intro p q hp hq hne
      have fact := hlm p hp q (selLow q hq).1 hne
      refine ⟨?_, fact⟩
      intro eq
      have w := dualWeight_row (fun b => contains b q) rows hlen
      rw [eq] at fact
      simp only [meetsOnce, Nat.and_self, beq_iff_eq] at fact
      have hqt := (selLow q hq).2
      change dualWeights (bits q) = degree rows q at w
      omega) nodup
  have orderedPair :=
    ((List.mergeSort_perm raw (fun a b => a ≤ b)).pairwise_iff
      (fun ⟨h₁,h₂⟩ => ⟨Ne.symm h₁, by simpa [meetsOnce, Nat.and_comm] using h₂⟩)).mpr rawPair
  have sorted : ordered.Pairwise (fun a b => a ≤ b) := by
    have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intro a b c hab hbc; simp at *; omega)
      (by intro a b; simp; omega) raw
    simpa only [decide_eq_true_eq] using h
  have strong : ordered.Pairwise (fun a b => a < b ∧ meetsOnce a b = true) :=
    (sorted.and orderedPair).imp (fun h => ⟨Nat.lt_of_le_of_ne h.1 h.2.1, h.2.2⟩)
  have count : ordered.length = 7 := by
    simp [ordered, raw, sel, Nat.min_eq_left hsb]
  apply no_seven_dual ordered (bits outside) strong count
    (fun x hx => forAny x (List.mem_mergeSort.mp hx))
    (Nat.lt_of_lt_of_le (incidence_bounded _ rows) (Nat.pow_le_pow_right (by decide : 0 < 2) hlen))
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hx)
  have npo : p ≠ outside := fun eq => hn (eq ▸ (selLow p hp).2)
  simpa [meetsOnce, Nat.and_comm] using hlm p hp outside ho npo

end Covering
#print axioms Covering.no_nine_pair_cover
