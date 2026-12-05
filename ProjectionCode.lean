import ProjectionMatch
import LinkReps
import Std.Data.HashSet.Lemmas

namespace Covering

def natOrder (a b : Nat) : Bool := a ≤ b
def natSort (xs : List Nat) := xs.mergeSort natOrder
theorem natSorted (xs : List Nat) : (natSort xs).Pairwise (fun a b => a ≤ b) := by
  have h := List.sorted_mergeSort (le:=natOrder)
    (by intro a b c h₁ h₂; simp [natOrder] at *; omega)
    (by intro a b; simp [natOrder]; omega) xs
  simpa [natSort,natOrder] using h
theorem natSort_perm {a b : List Nat} (hp : a.Perm b) : natSort a = natSort b :=
  List.Perm.eq_of_sorted (fun a b _ _ h k => Nat.le_antisymm h k)
    (natSorted a) (natSorted b)
    ((List.mergeSort_perm a natOrder).trans (hp.trans (List.mergeSort_perm b natOrder).symm))

/-- A key identifies ordered incidence rows and two ordered marked columns, up to
    arbitrary permutation of the remaining columns. -/
def projectionKey (rows : List Nat) (a b : Nat) : List Nat :=
  obsSignature rows a :: obsSignature rows b :: natSort (coordinates.map (obsSignature rows))

theorem projectionKey_relabel (rows : List Nat) (a b : Nat) (ha : a < 14) (hb : b < 14)
    (f g : Nat → Nat) (lab : LabelPair f g) :
    projectionKey (rows.map (relabel f)) a b = projectionKey rows (f a) (f b) := by
  unfold projectionKey
  rw [signature_relabel_equal _ _ _ ha, signature_relabel_equal _ _ _ hb]
  have eq : coordinates.map (obsSignature (rows.map (relabel f))) =
      (coordinates.map f).map (obsSignature rows) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    exact signature_relabel_equal rows f j (List.mem_range.mp hj)
  rw [eq]
  unfold coordinates
  rw [natSort_perm (lab.fPerm.map (obsSignature rows))]

def bucket (r a b : Nat) (flag : Nat) :=
  (r.testBit a == flag.testBit 0) && (r.testBit b == flag.testBit 1)

def bucketRows (rows : List Nat) (a b flag : Nat) :=
  rows.filter (fun r => bucket r a b flag)

def observedOrder (rows : List Nat) (a b : Nat) :=
  bucketRows rows a b 1 ++ bucketRows rows a b 2 ++ bucketRows rows a b 3

def bucketOrders (rows : List Nat) (a b : Nat) : List (List Nat) :=
  (unrestrictedPerms (bucketRows rows a b 1)).flatMap fun x =>
    (unrestrictedPerms (bucketRows rows a b 2)).flatMap fun y =>
      (unrestrictedPerms (bucketRows rows a b 3)).map fun z => x ++ y ++ z

def projectedKeysList : List (List Nat) :=
  linkReps.flatMap fun rows => (coordinates.drop 1).flatMap fun a =>
    ((coordinates.drop 1).filter (fun b => b != a)).flatMap fun b =>
      (bucketOrders rows a b).map (fun ordered => projectionKey ordered a b)

def projectedKeys : Std.HashSet (List Nat) := Std.HashSet.ofList projectedKeysList

def mayBeTight (rows : List Nat) (a b : Nat) : Bool :=
  projectedKeys.contains (projectionKey (observedOrder rows a b) a b)

theorem map_bucket (rows : List Nat) (a b flag : Nat) (ha : a < 14) (hb : b < 14)
    (f : Nat → Nat) :
    bucketRows (rows.map (relabel f)) a b flag =
      (bucketRows rows (f a) (f b) flag).map (relabel f) := by
  unfold bucketRows
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r hr
  simp [Function.comp_def,bucket,relabel_test,ha,hb]

theorem permitted_projection
    (rows template : List Nat) (a b : Nat) (ha : a < 14) (hb : b < 14)
    (f g : Nat → Nat) (lab : LabelPair f g)
    (ht : template ∈ linkReps) (hn : template.Nodup)
    (fa : f a ∈ coordinates.drop 1) (fb : f b ∈ coordinates.drop 1) (fab : f b ≠ f a)
    (hL : ∀ r ∈ rows, r < 16384)
    (hp : ∀ flag ∈ [1,2,3], (bucketRows (rows.map (relabel g)) (f a) (f b) flag).Perm
                      (bucketRows template (f a) (f b) flag)) :
    mayBeTight rows a b = true := by
  let img : List Nat := rows.map (relabel g)
  have matchOne (flag : Nat) :
      ((bucketRows img (f a) (f b) flag).map (relabel f)) = bucketRows rows a b flag := by
    unfold img
    rw [map_bucket _ _ _ _ (lab.fBound _ ha) (lab.fBound _ hb) g]
    rw [lab.gf _ ha,lab.gf _ hb,List.map_map]
    rw [← List.map_id (bucketRows rows a b flag)]
    simp only [List.map_id]
    have eq : (bucketRows rows a b flag).map (relabel f ∘ relabel g) =
        (bucketRows rows a b flag).map id := List.map_congr_left (fun r hr =>
      relabel_inverse f g r (hL r (List.mem_filter.mp hr).1) lab.fBound lab.gf)
    simpa using eq
  have chosen (flag : Nat) (hh : flag ∈ [1,2,3]) : bucketRows img (f a) (f b) flag ∈
      unrestrictedPerms (bucketRows template (f a) (f b) flag) :=
    unrestrictedPerms_complete _ _ (hp flag hh) (List.filter_sublist.nodup hn)
  have hin : observedOrder img (f a) (f b) ∈ bucketOrders template (f a) (f b) := by
    apply List.mem_flatMap.mpr
    refine ⟨_,chosen 1 (by simp),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨_,chosen 2 (by simp),?_⟩
    exact List.mem_map.mpr ⟨_,chosen 3 (by simp),rfl⟩
  have eq : (observedOrder img (f a) (f b)).map (relabel f) = observedOrder rows a b := by
    simp only [observedOrder,List.map_append,matchOne]
  have ky := projectionKey_relabel (observedOrder img (f a) (f b)) a b ha hb f g lab
  rw [eq] at ky
  unfold mayBeTight projectedKeys
  rw [Std.HashSet.contains_ofList]
  apply List.contains_iff_mem.mpr
  apply List.mem_flatMap.mpr
  refine ⟨template,ht,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f a,fa,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f b,List.mem_filter.mpr ⟨fb,by simp [fab]⟩,?_⟩
  exact List.mem_map.mpr ⟨_,hin,ky.symm⟩

theorem exact_projection_plan
    (rows template : List Nat) (a b : Nat) (ha : a < 14) (hb : b < 14)
    (f g : Nat → Nat) (lab : LabelPair f g)
    (ht : template ∈ linkReps) (hn : template.Nodup)
    (fa : f a ∈ coordinates.drop 1) (fb : f b ∈ coordinates.drop 1) (fab : f b ≠ f a)
    (hL : ∀ r ∈ rows, r < 16384)
    (hp : ∀ flag ∈ [1,2,3], (bucketRows (rows.map (relabel g)) (f a) (f b) flag).Perm
                      (bucketRows template (f a) (f b) flag)) :
    ∃ ordered ∈ bucketOrders template (f a) (f b),
      ordered.map (relabel f) = observedOrder rows a b ∧
      projectionKey ordered (f a) (f b) = projectionKey (observedOrder rows a b) a b := by
  let img : List Nat := rows.map (relabel g)
  have matchOne (flag : Nat) :
      ((bucketRows img (f a) (f b) flag).map (relabel f)) = bucketRows rows a b flag := by
    unfold img
    rw [map_bucket _ _ _ _ (lab.fBound _ ha) (lab.fBound _ hb) g]
    rw [lab.gf _ ha,lab.gf _ hb,List.map_map]
    rw [← List.map_id (bucketRows rows a b flag)]
    simp only [List.map_id]
    have eq : (bucketRows rows a b flag).map (relabel f ∘ relabel g) =
        (bucketRows rows a b flag).map id := List.map_congr_left (fun r hr =>
      relabel_inverse f g r (hL r (List.mem_filter.mp hr).1) lab.fBound lab.gf)
    simpa using eq
  have chosen (flag : Nat) (hh : flag ∈ [1,2,3]) : bucketRows img (f a) (f b) flag ∈
      unrestrictedPerms (bucketRows template (f a) (f b) flag) :=
    unrestrictedPerms_complete _ _ (hp flag hh) (List.filter_sublist.nodup hn)
  have hin : observedOrder img (f a) (f b) ∈ bucketOrders template (f a) (f b) := by
    apply List.mem_flatMap.mpr
    refine ⟨_,chosen 1 (by simp),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨_,chosen 2 (by simp),?_⟩
    exact List.mem_map.mpr ⟨_,chosen 3 (by simp),rfl⟩
  have eq : (observedOrder img (f a) (f b)).map (relabel f) = observedOrder rows a b := by
    simp only [observedOrder,List.map_append,matchOne]
  have ky := projectionKey_relabel (observedOrder img (f a) (f b)) a b ha hb f g lab
  rw [eq] at ky
  exact ⟨_,hin,eq,ky.symm⟩

end Covering
#print axioms Covering.permitted_projection
