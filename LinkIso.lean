import LinkReps

namespace Covering

def labelList (l : List Nat) (j : Nat) : Nat := l[j]?.getD 0

def labels14 := List.range 14

def isoCheck (src tgt lf lg : List Nat) : Bool :=
  (labels14.map (labelList lf)).mergeSort (fun a b => a ≤ b) == labels14 &&
  (labels14.map (labelList lg)).mergeSort (fun a b => a ≤ b) == labels14 &&
  labels14.all (fun j => labelList lf j < 14 && labelList lg j < 14 &&
    labelList lg (labelList lf j) == j && labelList lf (labelList lg j) == j) &&
  labelList lf 0 == 0 && labelList lg 0 == 0 &&
  (src.map (relabel (labelList lf))).mergeSort (fun a b => a ≤ b) ==
    tgt.mergeSort (fun a b => a ≤ b)

structure Iso (src tgt : List Nat) (f g : Nat → Nat) : Prop where
  fPerm : (labels14.map f).Perm labels14
  gPerm : (labels14.map g).Perm labels14
  fBound : ∀ j < 14, f j < 14
  gBound : ∀ j < 14, g j < 14
  gf : ∀ j < 14, g (f j) = j
  fg : ∀ j < 14, f (g j) = j
  f0 : f 0 = 0
  g0 : g 0 = 0
  teamsPerm : (src.map (relabel f)).Perm tgt

theorem isoCheck_sound (src tgt lf lg : List Nat) (h : isoCheck src tgt lf lg = true) :
    Iso src tgt (labelList lf) (labelList lg) := by
  simp only [isoCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hf, hg⟩, hs⟩, h0⟩, h0'⟩, hmaps⟩ := h
  have ht (j : Nat) (hj : j < 14) := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h0, h0', ?_⟩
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

def rawLink (mode : Nat) (rest : List Nat) :=
  fixedLink mode ++ rest.map (fun x => x ||| 1)

def checkCompress (mode : Nat) (rows : List (List Nat)) (certs : List (Nat × List Nat × List Nat)) : Bool :=
  rows.length == certs.length &&
    (rows.zip certs).all (fun (src, i, f, g) =>
      i < linkReps.length && isoCheck (rawLink mode src) (linkReps[i]?.getD []) f g)

theorem checkCompress_sound (mode : Nat) (rows : List (List Nat)) (certs : List (Nat × List Nat × List Nat))
    (h : checkCompress mode rows certs = true) (row : List Nat) (hr : row ∈ rows) :
    ∃ target ∈ linkReps, ∃ f g, Iso (rawLink mode row) target f g := by
  obtain ⟨len, h⟩ := Bool.and_eq_true_iff.mp h
  have hlen : rows.length = certs.length := beq_iff_eq.mp len
  have eq : (rows.zip certs).map Prod.fst = rows := by simp [List.map_fst_zip, hlen]
  rw [← eq] at hr
  obtain ⟨⟨r, ⟨i,f,g⟩⟩, hn, he⟩ := List.mem_map.mp hr
  change r = row at he
  subst r
  have test := List.all_eq_true.mp h _ hn
  change (decide (i < linkReps.length) &&
    isoCheck (rawLink mode row) (linkReps[i]?.getD []) f g) = true at test
  obtain ⟨hi, hx⟩ := Bool.and_eq_true_iff.mp test
  have hi' : i < linkReps.length := of_decide_eq_true hi
  refine ⟨linkReps[i]?.getD [], ?_, _, _, isoCheck_sound _ _ f g hx⟩
  rw [List.getElem?_eq_getElem hi']
  exact List.getElem_mem _


end Covering
