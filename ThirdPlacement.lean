import ProjectionCode
import KeyIndex

namespace Covering

def unmarked (rows : List Nat) (a b : Nat) :=
  rows.filter (fun row => !(row.testBit a || row.testBit b))

structure Plan where
  anchorA : Nat
  anchorB : Nat
  ordered : List Nat
  extra : List Nat

def planEntries : List (List Nat × Plan) :=
  linkReps.flatMap fun rows => (coordinates.drop 1).flatMap fun a =>
    ((coordinates.drop 1).filter (fun b => b != a)).flatMap fun b =>
      (bucketOrders rows a b).map (fun ord => (projectionKey ord a b, ⟨a,b,ord,unmarked rows a b⟩))

def thirdPlanIndex := keyIndex planEntries

def thirdPlans (rows : List Nat) (a b : Nat) :=
  thirdPlanIndex.getD (projectionKey (observedOrder rows a b) a b) []

def marked3 (a b v aa bb j k : Nat) : Bool :=
  if j = a then k == aa
  else if j = b then k == bb
  else if j = v then k == 0
  else true

def placePlan (rows : List Nat) (a b v : Nat) (plan : Plan) : List (List Nat) :=
  let ordered := observedOrder rows a b
  (placements (fun j k => marked3 a b v plan.anchorA plan.anchorB j k &&
       obsSignature plan.ordered k == obsSignature ordered j) coordinates coordinates).map
       (fun ls => plan.extra.map (relabel (labelAt ls)))

def allThirdExtras (rows : List Nat) (a b v : Nat) : List (List Nat) :=
  (thirdPlans rows a b).flatMap (placePlan rows a b v)

theorem third_plan_complete
    (rows template : List Nat) (a b v : Nat) (ha : a < 14) (hb : b < 14)
    (f g : Nat → Nat) (lab : LabelPair f g) (fv : f v = 0)
    (ht : template ∈ linkReps) (hn : template.Nodup)
    (fa : f a ∈ coordinates.drop 1) (fb : f b ∈ coordinates.drop 1) (fab : f b ≠ f a)
    (hL : ∀ r ∈ rows, r < 16384)
    (hp : ∀ flag ∈ [1,2,3], (bucketRows (rows.map (relabel g)) (f a) (f b) flag).Perm
                      (bucketRows template (f a) (f b) flag)) :
    (unmarked template (f a) (f b)).map (relabel f) ∈ allThirdExtras rows a b v := by
  obtain ⟨ord,ho,pr,keyEq⟩ := exact_projection_plan rows template a b ha hb f g lab ht hn fa fb fab hL hp
  let plan : Plan := ⟨f a,f b,ord,unmarked template (f a) (f b)⟩
  have entry : (projectionKey (observedOrder rows a b) a b, plan) ∈ planEntries := by
    apply List.mem_flatMap.mpr
    refine ⟨template,ht,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨f a,fa,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨f b,List.mem_filter.mpr ⟨fb,by simp [fab]⟩,?_⟩
    exact List.mem_map.mpr ⟨ord,ho,by simp [keyEq,plan]⟩
  apply List.mem_flatMap.mpr
  refine ⟨plan,keyIndex_complete _ _ _ entry,?_⟩
  apply List.mem_map.mpr
  refine ⟨coordinates.map f,?_ ,?_⟩
  · apply placements_complete
    · apply map_compatible
      intro j hj
      have hj' : j < 14 := List.mem_range.mp hj
      have k := signature_relabel_equal ord f j hj'
      rw [pr] at k
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,beq_iff_eq.mpr k.symm⟩
      unfold marked3
      split
      · rename_i eq; subst j; simp [plan]
      · split
        · rename_i eq; subst j; simp [plan]
        · split
          · rename_i eq; subst j; simp [fv]
          · rfl
    · exact lab.fPerm.symm.nodup List.nodup_range
    · exact lab.fPerm.subset
  · apply List.map_congr_left
    intro b _
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 14
    · simp [relabel_test,hj,labelAt_map f j hj]
    · simp [relabel_test,hj]

end Covering
#print axioms Covering.third_plan_complete
