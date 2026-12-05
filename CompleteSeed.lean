import FullSeed

namespace Covering

def zeroMask := 1

def extrasAtZero (ys : List Nat) (mode : Nat) :=
  (seedRest ys mode).filter (fun b => b.testBit 0)

def awayZero (ys : List Nat) (mode : Nat) :=
  (seedRest ys mode).filter (fun b => !b.testBit 0)

def unrootedExtras (ys : List Nat) (mode : Nat) :=
  (extrasAtZero ys mode).map (fun b => b ^^^ 1)

theorem seed_basic (m : Nat) (hm : m ≤ 2) :
    (fixedLink m).Nodup ∧ (fixedLink m).length = 5 ∧
     degree (fixedLink m) 1 = 5 ∧ degree (fixedLink m) 3 = 3 ∧ degree (fixedLink m) 5 = 3 := by
  have h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases h with rfl|rfl|rfl <;> decide

theorem flag_one (b : Nat) : contains b 1 = b.testBit 0 := by
  apply Bool.eq_iff_iff.mpr
  exact testBit_contains_pt b 0

theorem shift_away_zero (b : Nat) (h : b.testBit 0 = true) :
    (b ^^^ 1) ||| 1 = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [h]
  | succ j =>
    have k : (1 : Nat).testBit (j+1) = false :=
      Nat.testBit_two_pow_of_ne (n:=0) (m:=j+1) (by omega)
    simp [Nat.testBit_xor,k]

theorem no_markers (b : Nat) (h₀ : b.testBit 0 = true) (h₁ : b.testBit 1 = false) (h₂ : b.testBit 2 = false) :
    (b ^^^ 1) &&& 7 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have k : (7 : Nat).testBit i = decide (i < 3) := Nat.testBit_two_pow_sub_one 3 i
  by_cases h : i < 3
  · have z : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases z with rfl|rfl|rfl
    · simp only [Nat.testBit_and, Nat.testBit_xor, h₀]
      decide
    · simp only [Nat.testBit_and, Nat.testBit_xor, h₁]
      decide
    · simp only [Nat.testBit_and, Nat.testBit_xor, h₂]
      decide
  · simp [Nat.testBit_and,k,h]

theorem rooted_five_split (ys : List Nat) (m : Nat) (hm : m ≤ 2)
    (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup)
    (d1 : degree ys 1 = 10) (d3 : degree ys 3 = 3) (d5 : degree ys 5 = 3)
    (hsub : ∀ b ∈ fixedLink m, b ∈ ys) :
    let rest := unrootedExtras ys m
    Covers (fixedLink m ++ rest.map (fun b => b ||| 1) ++ awayZero ys m) ∧
      rest.length = 5 ∧ rest.Nodup ∧ (∀ b ∈ rest, b ∈ linkPool) ∧
      (ys.filter (fun b => b.testBit 0)).Perm (fixedLink m ++ rest.map (fun b => b ||| 1)) := by
  let site := fixedLink m
  have hs := seed_basic m hm
  have perm := split_by_subfamily ys site hN hs.1 hsub
  have test (k n : Nat) (h : degree ys k = n) (hf : degree site k = n) : degree (seedRest ys m) k = 0 := by
    have q := perm.countP_eq (fun b => contains b k)
    change degree (site ++ seedRest ys m) k = degree ys k at q
    simp only [degree, List.countP_append] at q
    unfold degree at hf h ⊢
    omega
  have no3 := test 3 3 d3 hs.2.2.2.1
  have no5 := test 5 3 d5 hs.2.2.2.2
  have part := List.filter_append_perm (fun b : Nat => b.testBit 0) (seedRest ys m)
  have siteLen : (extrasAtZero ys m).length = 5 := by
    have q := perm.countP_eq (contains · 1)
    change degree (site ++ seedRest ys m) 1 = degree ys 1 at q
    have y : degree site 1 = 5 := hs.2.2.1
    unfold degree at q y d1
    rw [List.countP_append, y, d1] at q
    unfold extrasAtZero
    rw [← List.countP_eq_length_filter]
    simpa only [flag_one] using (show List.countP (fun b => contains b 1) (seedRest ys m) = 5 by omega)
  have nd : (extrasAtZero ys m).Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hN)
  have rejoin : (unrootedExtras ys m).map (fun b => b ||| 1) = extrasAtZero ys m := by
    unfold unrootedExtras
    rw [List.map_map]
    calc _ = (extrasAtZero ys m).map id := List.map_congr_left
           (fun b hb => shift_away_zero b (List.mem_filter.mp hb).2)
         _ = _ := List.map_id _
  have fit (b : Nat) (hb : b ∈ unrootedExtras ys m) : b ∈ linkPool := by
    unfold unrootedExtras at hb
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hb
    obtain ⟨he, hb0⟩ := List.mem_filter.mp ho
    have origin := (List.mem_filter.mp he).1
    have bad3 : contains old 3 = false := by
      cases e : contains old 3
      · rfl
      · have c : 0 < degree (seedRest ys m) 3 := List.countP_pos_iff.mpr ⟨old,he,e⟩
        omega
    have bad5 : contains old 5 = false := by
      cases e : contains old 5
      · rfl
      · have c : 0 < degree (seedRest ys m) 5 := List.countP_pos_iff.mpr ⟨old,he,e⟩
        omega
    have bad1 : old.testBit 1 = false := by rw [three_equals_bits,hb0] at bad3; simpa using bad3
    have bad2 : old.testBit 2 = false := by
      change contains old (secondKey 2) = false at bad5
      rw [second_equals_bits,hb0] at bad5
      simpa using bad5
    have t := List.all_eq_true.mp
      (List.all_eq_true.mp teamRemovalCheck 1 (by decide)) old (legal_team hL origin)
    simp only [flag_one,hb0,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
    exact List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨List.mem_range.mpr t.1.1,t.1.2⟩,beq_iff_eq.mpr (no_markers old hb0 bad1 bad2)⟩
  have rootPerm : ((ys.filter (fun b => b.testBit 0))).Perm
      (fixedLink m ++ (unrootedExtras ys m).map (fun b => b ||| 1)) := by
    rw [rejoin]
    have each : site.filter (fun b => b.testBit 0) = site := by
      have mm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases mm with rfl|rfl|rfl <;> decide
    have pp := (perm.filter (fun b => b.testBit 0)).symm
    rw [List.filter_append, each] at pp
    exact pp
  refine ⟨?_,by simpa [unrootedExtras] using siteLen,?_,fit,rootPerm⟩
  · rw [rejoin]
    exact covers_perm _ _ (by simpa only [List.append_assoc] using ((part.append_left site).trans perm).symm) hC
  · unfold unrootedExtras
    apply List.pairwise_map.mpr
    apply nd.imp
    intro x y h eq
    have q := congrArg (fun z => z ^^^ 1) eq
    exact h (by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using q)

end Covering
#print axioms Covering.rooted_five_split
