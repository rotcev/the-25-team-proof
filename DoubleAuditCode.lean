import DoublePlacement
import ProjectionCode
import IncidenceBudget
import DoubleData
import LooseIso
import Std.Data.HashMap.Lemmas

namespace Covering

def decimalRows (chunks : List String) : List (List Nat) :=
  chunks.flatMap (fun s => (s.splitOn "\n").map (fun l =>
    (l.splitOn " ").filterMap String.toNat?))

structure DoubleRep where
  marker : Nat
  fixed : List Nat
  candidates : List Nat
deriving Inhabited

def parsedDoubleReps : Array DoubleRep :=
  ((decimalRows doubleRefPacked).map (fun row =>
    ⟨row[0]?.getD 0, row.drop 2 |>.take (row[1]?.getD 0), row.drop (2+(row[1]?.getD 0))⟩)).toArray

structure DoubleCert where
  idx : Nat
  f : List Nat
  g : List Nat

def parsedDoubleCerts : Std.HashMap (List Nat) DoubleCert :=
  Std.HashMap.ofList ((decimalRows doubleCertPacked).map (fun row =>
    (row.take 2 ++ (row.drop 3).take 6, ⟨row[2]?.getD 0, row.drop 9 |>.take 14, row.drop 23⟩)))

def reqForTwo (fixed : List Nat) (a b : Nat) (pt : Nat) : Nat :=
  let v := pt.log2
  if v = a || v = b || mayBeTight (inCol fixed v) a b then 10 else 11

def anchorOK (old new : Nat) (f : List Nat) : Bool :=
  (labelList f 0 == 0 && labelList f new == old) ||
  (labelList f 0 == old && labelList f new == 0)

def compressOne (i p : Nat) (fixed : List Nat) : Bool :=
  match parsedDoubleCerts[(i :: p :: natSort (fixed.drop 10))]? with
  | none => false
  | some ct =>
    match parsedDoubleReps[ct.idx]? with
    | none => false
    | some rep =>
      anchorOK p rep.marker ct.f && looseCheck fixed rep.fixed ct.f ct.g

def pruneOrCompress (i p : Nat) (fixed : List Nat) : Bool :=
  if deficits fixed (reqForTwo fixed 0 p) > 6 * (24-fixed.length) then true
  else compressOne i p fixed

def checkRootIndex (i : Nat) : Bool :=
  match choiceTable[i]? with
  | none => false
  | some (root, choices) =>
    (chooseCoords choices).all (fun p =>
      (rawTwoAnchors root p).all (pruneOrCompress i p))

end Covering
