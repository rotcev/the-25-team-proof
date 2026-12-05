import LinkIso
namespace Covering
def looseCheck (src tgt lf lg : List Nat) : Bool :=
  (labels14.map (labelList lf)).mergeSort (fun a b => a ≤ b) == labels14 &&
  (labels14.map (labelList lg)).mergeSort (fun a b => a ≤ b) == labels14 &&
  labels14.all (fun j => labelList lf j < 14 && labelList lg j < 14 &&
    labelList lg (labelList lf j) == j && labelList lf (labelList lg j) == j) &&
  (src.map (relabel (labelList lf))).mergeSort (fun a b => a ≤ b) ==
    tgt.mergeSort (fun a b => a ≤ b)

structure LooseIso (src tgt : List Nat) (f g : Nat → Nat) : Prop where
  fPerm : (labels14.map f).Perm labels14
  gPerm : (labels14.map g).Perm labels14
  fBound : ∀ j < 14, f j < 14
  gBound : ∀ j < 14, g j < 14
  gf : ∀ j < 14, g (f j) = j
  fg : ∀ j < 14, f (g j) = j
  teamsPerm : (src.map (relabel f)).Perm tgt

theorem looseCheck_sound (src tgt lf lg : List Nat) (h : looseCheck src tgt lf lg = true) :
    LooseIso src tgt (labelList lf) (labelList lg) := by
  simp only [looseCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hf, hg⟩, hs⟩, hmaps⟩ := h
  have ht (j : Nat) (hj : j < 14) := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have q := (List.mergeSort_perm (labels14.map (labelList lf)) (fun a b => a ≤ b)).symm
    rwa [hf] at q
  · have q := (List.mergeSort_perm (labels14.map (labelList lg)) (fun a b => a ≤ b)).symm
    rwa [hg] at q
  · intro j hj
    have q := ht j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at q
    exact q.1.1.1
  · intro j hj
    have q := ht j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at q
    exact q.1.1.2
  · intro j hj
    have q := ht j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at q
    exact q.1.2
  · intro j hj
    have q := ht j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at q
    exact q.2
  · have q := (List.mergeSort_perm (src.map (relabel (labelList lf))) (fun a b => a ≤ b)).symm
    rw [hmaps] at q
    exact q.trans (List.mergeSort_perm _ _)


end Covering
