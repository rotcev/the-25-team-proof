import DoubleAuditCode
import ThirdPlacement
import TerminalData

namespace Covering

def terminalKeys := Std.HashSet.ofList (decimalRows terminalPacked)

def keyTerminal (a b v : Nat) (fixed : List Nat) :=
  (2^a ||| 2^b ||| 2^v) :: natSort fixed

def checkThirdCandidates (rep : DoubleRep) : Bool :=
  let F := rep.fixed
  let b := rep.marker
  let candidates := rep.candidates
  let req := reqForTwo F 0 b
  let cap := 6 * (24 - F.length)
  decide candidates.Nodup &&
  cap < deficits F req + candidates.length &&
  candidates.all (fun v =>
    v < 14 && v != 0 && v != b &&
    req (2^v) == 10 && degree F (2^v) ≤ req (2^v) &&
    (allThirdExtras (inCol F v) 0 b v).all (fun new =>
      terminalKeys.contains (keyTerminal 0 b v (F ++ new))))

def checkThirdIndex (i : Nat) : Bool :=
  match parsedDoubleReps[i]? with
  | none => false
  | some rep => checkThirdCandidates rep

end Covering
