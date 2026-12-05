import LabelTools
import DualRows

namespace Covering

def coordinates := List.range 14
def obsSignature (rows : List Nat) (j : Nat) :=
  incidenceBits (fun b => b.testBit j) rows

def labelMatch (template observed : List Nat) (allowed : Nat → Nat → Bool) : List (List Nat) :=
  (unrestrictedPerms observed).flatMap (fun observed' =>
    placements (fun j k => allowed j k &&
      obsSignature template k == obsSignature observed' j) coordinates coordinates)

theorem signature_relabel_equal (rows : List Nat) (f : Nat → Nat) (j : Nat) (hj : j < 14) :
    obsSignature (rows.map (relabel f)) j = obsSignature rows (f j) := by
  unfold obsSignature
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    simp [incidenceBits, relabel_test, hj, ih]

theorem map_compatible (ok : Nat → Nat → Bool) (ls : List Nat) (f : Nat → Nat)
    (h : ∀ j ∈ ls, ok j (f j) = true) :
    compatible ok ls (ls.map f) := by
  induction ls with
  | nil => trivial
  | cons j js ih =>
    exact ⟨h j (by simp),ih (fun k hk => h k (List.mem_cons_of_mem _ hk))⟩

theorem labelMatch_complete (template observed : List Nat) (allowed : Nat → Nat → Bool)
    (f g : Nat → Nat) (h : LabelPair f g) (hn : observed.Nodup)
    (hp : (template.map (relabel f)).Perm observed)
    (ha : ∀ j < 14, allowed j (f j) = true) :
    coordinates.map f ∈ labelMatch template observed allowed := by
  have p := unrestrictedPerms_complete _ _ hp hn
  apply List.mem_flatMap.mpr
  refine ⟨template.map (relabel f), p, ?_⟩
  apply placements_complete
  · apply map_compatible
    intro j hj
    have hl : j < 14 := List.mem_range.mp hj
    rw [ha j hl, signature_relabel_equal template f j hl]
    simp
  · exact h.fPerm.symm.nodup List.nodup_range
  · exact h.fPerm.subset

theorem labelAt_map (f : Nat → Nat) (j : Nat) (hj : j < 14) :
    labelAt (coordinates.map f) j = f j := by
  have hh : j < (coordinates.map f).length := by simpa [coordinates] using hj
  simp [labelAt,List.getElem?_eq_getElem hh,List.getElem_map,List.getElem_range,coordinates,List.getElem?_range hj]

theorem labelMatch_reproduces (template observed future : List Nat)
    (allowed : Nat → Nat → Bool) (f g : Nat → Nat) (h : LabelPair f g)
    (hn : observed.Nodup) (hp : (template.map (relabel f)).Perm observed)
    (ha : ∀ j < 14, allowed j (f j) = true) :
    future.map (relabel f) ∈
      (labelMatch template observed allowed).map (fun labels => future.map (relabel (labelAt labels))) := by
  apply List.mem_map.mpr
  refine ⟨coordinates.map f,labelMatch_complete _ _ _ _ _ h hn hp ha,?_⟩
  apply List.map_congr_left
  intro b _
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 14
  · simp [relabel_test, hj, labelAt_map f j hj]
  · simp [relabel_test, hj]

end Covering
#print axioms Covering.labelMatch_reproduces
