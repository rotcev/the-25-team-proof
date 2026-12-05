import ThirdAuditCode

namespace Covering

def checkTerminalsChunkIndex (i : Nat) : Bool :=
  match terminalPacked[i]? with
  | none => false
  | some s => (decimalRows [s]).all (fun row =>
    match row with
    | [] => false
    | a :: fixed => tailCheck a fixed)

end Covering
