import Placement
import Counting

namespace Covering

def labelAt (l : List Nat) (j : Nat) : Nat := l[j]?.getD 0

theorem idx_lookup (l : List Nat) (hn : l.Nodup) (j : Nat) (hj : j < l.length) :
    l.idxOf (labelAt l j) = j := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [labelAt]
    | succ j =>
      have hsmall : j < xs.length := by simpa using hj
      have hx := (List.nodup_cons.mp hn).1
      have labelMem : labelAt xs j ∈ xs := by
        unfold labelAt
        rw [List.getElem?_eq_getElem hsmall]
        exact List.getElem_mem _
      have neq : labelAt xs j ≠ x := fun e => hx (e ▸ labelMem)
      simp [labelAt] at *
      rw [List.idxOf_cons]
      rw [show (x == xs[j]?.getD 0) = false by simpa using Ne.symm neq]
      simp only [Bool.false_eq_true, Bool.cond_false]
      exact congrArg (fun x : Nat => x + 1) (ih hn.2 j hsmall)

theorem map_labels (l : List Nat) :
    (List.range l.length).map (labelAt l) = l := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [List.getElem_map, List.getElem_range, labelAt, List.getElem?_eq_getElem hi']

structure LabelPair (f g : Nat → Nat) : Prop where
  fPerm : ((List.range 14).map f).Perm (List.range 14)
  gPerm : ((List.range 14).map g).Perm (List.range 14)
  fBound : ∀ j < 14, f j < 14
  gBound : ∀ j < 14, g j < 14
  gf : ∀ j < 14, g (f j) = j
  fg : ∀ j < 14, f (g j) = j

theorem labeling (l : List Nat) (hp : l.Perm (List.range 14)) :
    LabelPair (labelAt l) (fun j => l.idxOf j) := by
  have len : l.length = 14 := hp.length_eq.trans (by simp)
  have hn := hp.symm.nodup List.nodup_range
  have hf : ((List.range 14).map (labelAt l)).Perm (List.range 14) := by
    simpa only [len] using (show ((List.range l.length).map (labelAt l)).Perm _ by
      rw [map_labels]; exact hp)
  have gf : ∀ j < 14, l.idxOf (labelAt l j) = j :=
    fun j hj => idx_lookup l hn j (by simpa [len] using hj)
  have gP := hf.map (fun j => l.idxOf j)
  rw [List.map_map] at gP
  have fgId : (List.range 14).map ((fun j => l.idxOf j) ∘ labelAt l) = List.range 14 := by
    rw [← List.map_id (List.range 14)] at ⊢
    -- The last rewrite rewrites the range on both sides, so instead use map congruence below.
    simp only [List.map_id]
    have h : (List.range 14).map ((fun j => l.idxOf j) ∘ labelAt l) =
        (List.range 14).map id := List.map_congr_left (fun j hj => gf j (List.mem_range.mp hj))
    simpa using h
  rw [fgId] at gP
  refine ⟨hf, gP.symm, ?_, ?_, gf, ?_⟩
  · intro j hj
    exact List.mem_range.mp (hf.subset (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  · intro j hj
    exact List.mem_range.mp (gP.symm.subset (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  · intro j hj
    have hm : j ∈ l := hp.symm.subset (List.mem_range.mpr hj)
    obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp hm
    have a : labelAt l i = j := by
      simp only [labelAt, List.getElem?_eq_getElem hi, Option.getD_some, hi']
    have b := gf i (by simpa [len] using hi)
    rw [a] at b
    rw [b, a]


theorem complete_list_perm (target listed : List Nat)
    (ht : target.Nodup) (hl : listed.length = target.length)
    (hs : ∀ p ∈ target, p ∈ listed) : listed.Perm target := by
  induction target generalizing listed with
  | nil =>
    have hl' : listed = [] := List.length_eq_zero_iff.mp hl
    simp [hl']
  | cons p ps ih =>
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp (hs p (by simp))
    have pr : (pre ++ p :: post).Perm (p :: (pre ++ post)) := List.perm_middle
    have pn := List.nodup_cons.mp ht
    apply pr.trans
    apply List.Perm.cons
    apply ih _ pn.2
    · simp at hl ⊢
      omega
    · intro q hq
      have y := hs q (List.mem_cons_of_mem _ hq)
      rcases List.mem_append.mp y with hleft | hright
      · exact List.mem_append_left _ hleft
      · rcases List.mem_cons.mp hright with eq | hm
        · exact False.elim (pn.1 (eq ▸ hq))
        · exact List.mem_append_right _ hm

theorem relabel_legal (f g : Nat → Nat) (h : LabelPair f g) (xs : List Nat)
    (hl : Legal xs) : Legal (xs.map (relabel f)) := by
  intro b hb
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hb
  exact ⟨relabel_bound _ _, (relabel_weight f orig h.fPerm).trans (hl orig ho).2⟩

theorem reindexed_covers (f g : Nat → Nat) (h : LabelPair f g) (xs : List Nat)
    (hc : Covers xs) : Covers (xs.map (relabel f)) :=
  relabel_covers f g xs hc h.fBound h.gf h.gPerm

theorem relabel_nodup (f g : Nat → Nat) (h : LabelPair f g) (xs : List Nat)
    (hl : Legal xs) (hn : xs.Nodup) : (xs.map (relabel f)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hn
  intro a b ha hb hne eq
  have z := congrArg (relabel g) eq
  rw [relabel_inverse g f a (hl a ha).1 h.gBound h.fg,
      relabel_inverse g f b (hl b hb).1 h.gBound h.fg] at z
  exact hne z

theorem relabel_degree (f g : Nat → Nat) (h : LabelPair f g) (xs : List Nat)
    (hl : Legal xs) (key : Nat) (hk : key < 16384) :
    degree (xs.map (relabel f)) (relabel f key) = degree xs key := by
  unfold degree
  rw [List.countP_map]
  apply List.countP_congr
  intro b hb
  constructor
  · intro hf
    have hf' : contains (relabel g (relabel f b)) (relabel g (relabel f key)) = true :=
      relabel_contains g hf
    simpa only [relabel_inverse g f b (hl b hb).1 h.gBound h.fg,
      relabel_inverse g f key hk h.gBound h.fg] using hf'
  · exact relabel_contains f


theorem labelPair_comp (f g h k : Nat → Nat) (a : LabelPair f g) (b : LabelPair h k) :
    LabelPair (f ∘ h) (k ∘ g) := by
  constructor
  · rw [← List.map_map]
    exact (b.fPerm.map f).trans a.fPerm
  · rw [← List.map_map]
    exact (a.gPerm.map k).trans b.gPerm
  · intro j hj
    exact a.fBound _ (b.fBound _ hj)
  · intro j hj
    exact b.gBound _ (a.gBound _ hj)
  · intro j hj
    simp [Function.comp_def, a.gf _ (b.fBound _ hj), b.gf j hj]
  · intro j hj
    simp [Function.comp_def, b.fg _ (a.gBound _ hj), a.fg j hj]

theorem relabel_comp (f h : Nat → Nat) (b : Nat) (hk : ∀ i < 14, h i < 14) :
    relabel h (relabel f b) = relabel (f ∘ h) b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 14
  · simp [relabel_test, Function.comp_def, hi,hk i hi]
  · simp [relabel_test,hi]

end Covering
