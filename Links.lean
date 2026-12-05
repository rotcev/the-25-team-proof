import CatalogueSearch

namespace Covering

def fixedLinkBase : List Nat := [encode [0,1,2,3,4,5],
  encode [0,1,6,7,8,9], encode [0,1,10,11,12,13]]

def fixedLink (mode : Nat) : List Nat :=
  fixedLinkBase ++ (match mode with
  | 0 => [encode [0,2,6,7,8,9], encode [0,2,10,11,12,13]]
  | 1 => [encode [0,2,6,10,11,12], encode [0,2,7,8,9,13]]
  | _ => [encode [0,2,6,7,10,11], encode [0,2,8,9,12,13]])

def linkPool : List Nat := (masks 5).filter (fun b => b &&& 7 == 0)

def linkNeed (mode : Nat) : List Nat :=
  pairs.filter (fun p => p &&& 7 == 0 && !( (fixedLink mode).any (fun b => contains b p)))

def linkRules (mode : Nat) : List Rule :=
  (linkNeed mode).map (fun p => ⟨p, 1, linkPool.filter (fun b => contains b p), false⟩)

def linkCheck (mode : Nat) (bounds : List (List Nat)) : Bool :=
  linkPool.all (fun b => (linkNeed mode).countP (contains b) ≤ 8) &&
  checkAll linkPool 8 (fun v => bounds.contains (v.mergeSort (fun a b => a ≤ b)))
    0 [] 5 (linkRules mode)

theorem linkCheck_sound (mode : Nat) (cat : List (List Nat)) (sol : List Nat)
    (h : linkCheck mode cat = true) (hn : sol.Nodup) (hl : sol.length = 5)
    (hp : ∀ b ∈ sol, b ∈ linkPool)
    (hm : ∀ p ∈ linkNeed mode, ∃ b ∈ sol, contains b p = true) :
    ∃ item ∈ cat, item.Perm sol := by
  obtain ⟨hcap, hcheck⟩ := Bool.and_eq_true_iff.mp h
  have hs : supports (linkRules mode) linkPool := by
    intro r hr b hb hh
    unfold linkRules at hr
    obtain ⟨p, ht, rfl⟩ := List.mem_map.mp hr
    simp only at hh ⊢
    apply List.mem_filter.mpr
    exact ⟨hb, hh⟩
  have hc : ∀ b ∈ linkPool, hit false (linkRules mode) b ≤ 8 := by
    intro b hb
    simpa only [hit, linkRules, List.countP_map, Function.comp_def, Bool.true_and] using
      (of_decide_eq_true (List.all_eq_true.mp hcap b hb))
  have hmet : meets (linkRules mode) sol := by
    intro r hr
    unfold linkRules at hr
    obtain ⟨p, ht, rfl⟩ := List.mem_map.mp hr
    exact List.countP_pos_iff.mpr (hm p ht)
  obtain ⟨out, hperm, ho⟩ := checkAll_sound linkPool 8 _ 5 _ sol [] 0
    hn (by simp) hl hp hs hc hmet hcheck
  simp only [List.append_nil] at hperm
  refine ⟨_, List.contains_iff_mem.mp ho, ?_⟩
  exact (List.mergeSort_perm _ _).trans hperm

end Covering
#print axioms Covering.linkCheck_sound
