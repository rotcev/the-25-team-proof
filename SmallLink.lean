import Counting

namespace Covering

def crossGroups (b : Nat) : Nat := if b < 5 then 0 else if b < 9 then 1 else 2

def crossPairs : List Nat :=
  ((List.range 13).drop 1).flatMap (fun i =>
    (((List.range 13).drop (i+1)).filter (fun j => crossGroups i != crossGroups j)).map
     (fun j => encode [i,j]))

def interior := ((List.range 13).drop 1).map (fun i => 2^i)
def fiveNoZero := (masks 5).filter (fun b => b < 8192 && !b.testBit 0)
def circ (p : Nat) := crossPairs.filter (fun e => contains e p)
def hits (edges : List Nat) (b : Nat) := edges.countP (contains b)

theorem crossPairLen : crossPairs.length = 48 := by native_decide
theorem interiorLen : interior.length = 12 := by decide
theorem cross_capacity :
  fiveNoZero.all (fun b => hits crossPairs b ≤ 8 && hits interior b == 5) = true := by native_decide
theorem interior_count :
  interior.all (fun p => (circ p).length == 8) = true := by native_decide
theorem cross_min_incident :
  fiveNoZero.all (fun b =>
    hits crossPairs b != 8 || interior.all (fun p => !contains b p || hits (circ p) b ≥ 3)) = true := by
  native_decide

theorem sum_append_N (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem sum_eq_each_lower (xs : List α) (f : α → Nat) (k : Nat)
  (hl : ∀ x ∈ xs, k ≤ f x) (hu : (xs.map f).sum ≤ k * xs.length) :
    ∀ x ∈ xs, f x = k := by
  intro x hx
  obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp hx
  have h₁ := sum_map_mono as (fun _ => k) f (fun y h => hl y (List.mem_append_left _ h))
  have h₂ := sum_map_mono bs (fun _ => k) f (fun y h => hl y (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  have hx := hl x (by simp)
  rw [sum_const] at h₁ h₂
  simp only [List.map_append, List.map_cons, sum_append_N, List.sum_cons,
    List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ] at hu
  omega

theorem sum_eq_each_upper (xs : List α) (f : α → Nat) (k : Nat)
  (hu : ∀ x ∈ xs, f x ≤ k) (hl : k * xs.length ≤ (xs.map f).sum) :
    ∀ x ∈ xs, f x = k := by
  intro x hx
  obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp hx
  have h₁ := sum_map_mono as f (fun _ => k) (fun y h => hu y (List.mem_append_left _ h))
  have h₂ := sum_map_mono bs f (fun _ => k) (fun y h => hu y (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  have hx := hu x (by simp)
  rw [sum_const] at h₁ h₂
  simp only [List.map_append, List.map_cons, sum_append_N, List.sum_cons,
    List.length_append, List.length_cons, Nat.mul_add, Nat.mul_succ] at hl
  omega

theorem no_normalized_six (extra : List Nat)
    (hlen : extra.length ≤ 6)
    (hl : ∀ b ∈ extra, b ∈ fiveNoZero)
    (hc : ∀ e ∈ crossPairs, ∃ b ∈ extra, contains b e = true) : False := by
  have cap : ∀ b ∈ extra, hits crossPairs b ≤ 8 ∧ hits interior b = 5 := by
    intro b hb
    have h := List.all_eq_true.mp cross_capacity b (hl b hb)
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using h
  have pos : ∀ e ∈ crossPairs, 1 ≤ degree extra e := by
    intro e he
    exact List.countP_pos_iff.mpr (hc e he)
  have lo := sum_map_mono crossPairs (fun _ => 1) (degree extra) pos
  rw [sum_const, crossPairLen] at lo
  have hi := sum_map_mono extra (hits crossPairs) (fun _ => 8) (fun b hb => (cap b hb).1)
  rw [sum_const] at hi
  have eq (es : List Nat) :
    (es.map (degree extra)).sum = (extra.map (hits es)).sum :=
    incidence_swap es extra (fun e b => contains b e)
  rw [← eq] at hi
  have fullLen : extra.length = 6 := by omega
  have edgeOnce : ∀ e ∈ crossPairs, degree extra e = 1 :=
    sum_eq_each_lower _ _ _ pos (by simp [crossPairLen]; omega)
  have blockEight : ∀ b ∈ extra, hits crossPairs b = 8 :=
    sum_eq_each_upper _ _ _ (fun b hb => (cap b hb).1) (by rw [← eq, fullLen]; omega)
  have hpt : ∀ p ∈ interior, degree extra p ≤ 2 := by
    intro p hp
    have h₁ : ∀ b ∈ extra, (if contains b p then 3 else 0) ≤ hits (circ p) b := by
      intro b hb
      have h := List.all_eq_true.mp cross_min_incident b (hl b hb)
      simp only [blockEight b hb, bne_self_eq_false, Bool.false_or] at h
      have hh := List.all_eq_true.mp h p hp
      cases hp' : contains b p <;> simp [hp'] at hh ⊢ <;> omega
    have h₂ := sum_map_mono extra (fun b => if contains b p then 3 else 0) (hits (circ p)) h₁
    have h₃ : ((circ p).map (degree extra)).sum = 8 := by
      have h₄ : (circ p).length = 8 := beq_iff_eq.mp (List.all_eq_true.mp interior_count p hp)
      have a := sum_map_mono (circ p) (degree extra) (fun _ => 1)
        (fun e he => by rw [edgeOnce e (List.mem_filter.mp he).1]; exact Nat.le_refl _)
      have b := sum_map_mono (circ p) (fun _ => 1) (degree extra)
        (fun e he => by rw [edgeOnce e (List.mem_filter.mp he).1]; exact Nat.le_refl _)
      rw [sum_const, h₄] at a b
      omega
    have h₅ (xs : List Nat) :
      (xs.map (fun b => if contains b p then 3 else 0)).sum = 3 * degree xs p := by
      induction xs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons, degree, List.countP_cons] at ih ⊢
        split <;> omega
    rw [← eq, h₃, h₅] at h₂
    omega
  have less := sum_map_mono interior (degree extra) (fun _ => 2) hpt
  rw [sum_const, interiorLen, eq] at less
  have more := sum_map_mono extra (fun _ => 5) (hits interior)
    (fun b hb => by rw [(cap b hb).2]; exact Nat.le_refl _)
  rw [sum_const, fullLen] at more
  omega

end Covering
#print axioms Covering.no_normalized_six
