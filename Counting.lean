import Relabel

namespace Covering

theorem sum_map_mono (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem sum_const (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = k * xs.length := by
  induction xs <;> simp_all [Nat.mul_succ, Nat.add_comm]

theorem incidence_swap (xs : List α) (ys : List β) (r : α → β → Bool) :
    (xs.map (fun x => ys.countP (r x))).sum =
      (ys.map (fun y => xs.countP (fun x => r x y))).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil]
    rw [sum_const]
    simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [List.countP_cons (a := x), List.countP_cons (a := y)]
      omega

theorem legal_team {blocks : List Nat} (hl : Legal blocks) {b : Nat} (hb : b ∈ blocks) :
    b ∈ teams :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (hl b hb).1, beq_iff_eq.mpr (hl b hb).2⟩

theorem point_budget (blocks : List Nat) (hl : Legal blocks) :
    (points.map (degree blocks)).sum ≤ 6 * blocks.length := by
  unfold degree
  rw [incidence_swap points blocks (fun p b => contains b p)]
  rw [← sum_const blocks]
  apply sum_map_mono
  intro b hb
  have h := List.all_eq_true.mp full_capacity b (legal_team hl hb)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem exists_tight (blocks : List Nat) (hl : Legal blocks)
    (hn : blocks.length ≤ 24) (hd : ∀ p ∈ points, 10 ≤ degree blocks p) :
    ∃ p ∈ points, degree blocks p = 10 := by
  classical
  by_cases hf : ∃ p ∈ points, degree blocks p = 10
  · exact hf
  exfalso
  have h₁ := point_budget blocks hl
  have h₂ := sum_map_mono points (fun _ => 11) (degree blocks) (by
    intro p hp
    have hne : degree blocks p ≠ 10 := fun h => hf ⟨p, hp, h⟩
    have hlow := hd p hp
    change 11 ≤ degree blocks p
    omega)
  rw [sum_const] at h₂
  have : points.length = 14 := by decide
  omega

def pairs := masks 2

def pairTriples (p : Nat) := triples.filter (fun t => contains t p)

theorem pair_triples_count : pairs.all (fun p => (pairTriples p).length == 12) = true := by
  native_decide

theorem pair_triples_cap :
    pairs.all (fun p => teams.all (fun b =>
      (pairTriples p).countP (contains b) ≤ 4)) = true := by
  native_decide

theorem pair_minimum (blocks : List Nat) (hl : Legal blocks)
    (hc : Covers blocks) (p : Nat) (hp : p ∈ pairs) : 3 ≤ degree blocks p := by
  let sol := blocks.filter (fun b => contains b p)
  let rs : List Rule := (pairTriples p).map (fun t => ⟨t, 1, [], false⟩)
  have hm : meets rs sol := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (show r ∈ (pairTriples p).map _ from hr)
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp ht
    obtain ⟨b, hb, hc⟩ := hc t h₁
    change 0 < sol.countP (fun b => contains b t)
    exact List.countP_pos_iff.mpr ⟨b, List.mem_filter.mpr ⟨hb, contains_trans hc h₂⟩, hc⟩
  have hbound := tally_bound false 4 sol rs hm (by
    intro b hb
    have hh := List.all_eq_true.mp (List.all_eq_true.mp pair_triples_cap p hp) b
      (legal_team hl (List.mem_filter.mp hb).1)
    simp only [hit, rs, List.countP_map, Function.comp_def, Bool.true_and] at ⊢
    exact of_decide_eq_true hh)
  have hlr : (pairTriples p).length = 12 := beq_iff_eq.mp (List.all_eq_true.mp pair_triples_count p hp)
  have sumOnes (xs : List Nat) : tally false (xs.map (fun t => ⟨t, 1, [], false⟩)) = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.length_cons] at ⊢
      change 1 + tally false (xs.map (fun t => ⟨t, 1, [], false⟩)) = _
      omega
  rw [show tally false rs = 12 by rw [sumOnes (pairTriples p), hlr]] at hbound
  have he : sol.length = degree blocks p := (List.countP_eq_length_filter).symm
  omega

end Covering
