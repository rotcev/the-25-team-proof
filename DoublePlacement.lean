import ProjectionMatch
import AnchorChoices

namespace Covering

def chooseCoords (choices : List Nat) :=
  coordinates.filter (fun j => choices.contains (2^j))

def inCol (l : List Nat) (i : Nat) : List Nat := l.filter (fun b => b.testBit i)
def outCol (l : List Nat) (i : Nat) : List Nat := l.filter (fun b => !b.testBit i)

def keepAnchors (p k j v : Nat) : Bool :=
  if j = 0 then v == k else if j = p then v == 0 else true

def secondExtra (root : List Nat) (p : Nat) (template : List Nat) (k : Nat) : List (List Nat) :=
  let shared := inCol root p
  let pattern := inCol template k
  if pattern.length != shared.length then [] else
    let future := outCol template k
    (labelMatch pattern shared (keepAnchors p k)).map (fun labels =>
      future.map (relabel (labelAt labels)))

def rawTwoAnchors (root : List Nat) (p : Nat) : List (List Nat) :=
  linkReps.flatMap (fun template =>
    (coordinates.drop 1).flatMap (fun k =>
      (secondExtra root p template k).map (fun v => root ++ v)))

theorem doublePlacement_complete (root : List Nat) (p : Nat) (template : List Nat)
    (k : Nat) (ht : template ∈ linkReps) (hk : k ∈ coordinates.drop 1)
    (f g : Nat → Nat) (labels : LabelPair f g)
    (hnd : (inCol root p).Nodup)
    (hperm : ((inCol template k).map (relabel f)).Perm (inCol root p))
    (haf : ∀ j < 14, keepAnchors p k j (f j) = true) :
    (root ++ (outCol template k).map (relabel f)) ∈ rawTwoAnchors root p := by
  apply List.mem_flatMap.mpr
  refine ⟨template,ht,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨k,hk,?_⟩
  apply List.mem_map.mpr
  refine ⟨(outCol template k).map (relabel f), ?_, rfl⟩
  have hLen := hperm.length_eq
  simp only [List.length_map] at hLen
  unfold secondExtra
  simp only [hLen, bne_self_eq_false, Bool.false_eq_true, if_false]
  exact labelMatch_reproduces _ _ _ _ _ _ labels hnd hperm haf

end Covering
#print axioms Covering.doublePlacement_complete
