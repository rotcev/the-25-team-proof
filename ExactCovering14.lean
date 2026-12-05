import AllAudits
import CoreConclusion

namespace Covering

theorem no_cover_le_24 (xs : List Nat) (hl : Legal xs) (hc : Covers xs) (hlen : xs.length ≤ 24) :
    False :=
  no_cover_le_24_from assembledDbl assembledTrp assembledEnd xs hl hc hlen

theorem covering_number_14_6_3 :
    (∃ blocks : List Nat, blocks.length = 25 ∧ Legal blocks ∧ Covers blocks) ∧
    (∀ blocks : List Nat, Legal blocks → Covers blocks → 25 ≤ blocks.length) :=
  covering_number_14_6_3_from assembledDbl assembledTrp assembledEnd

end Covering
#print axioms Covering.covering_number_14_6_3
