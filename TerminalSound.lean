import ThirdAuditCode
import FullSeed
import IncidenceBudget

namespace Covering

def checkTerminalRow (row : List Nat) : Bool :=
  match row with
  | [] => false
  | a :: fixed => tailCheck a fixed

def checkTerminalChunk (s : String) : Bool := (decimalRows [s]).all checkTerminalRow

theorem terminal_hash_sound (h : terminalPacked.all checkTerminalChunk = true)
    (a b v : Nat) (fixed : List Nat)
    (chk : terminalKeys.contains (keyTerminal a b v fixed) = true) :
    tailCheck (2^a ||| 2^b ||| 2^v) (natSort fixed) = true := by
  unfold terminalKeys at chk
  rw [Std.HashSet.contains_ofList] at chk
  have inside := List.contains_iff_mem.mp chk
  unfold decimalRows at inside
  obtain ⟨s,hs,hentry⟩ := List.mem_flatMap.mp inside
  have hS := List.all_eq_true.mp h s hs
  have hh := List.all_eq_true.mp hS (keyTerminal a b v fixed) (by
    unfold decimalRows
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact hentry)
  exact hh

theorem boolean_not_trip (r a b v : Nat) (h : (!(r.testBit a || r.testBit b || r.testBit v)) = true) :
    r &&& (2^a ||| 2^b ||| 2^v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.zero_testBit]
  have h₁ : r.testBit a = false ∧ r.testBit b = false ∧ r.testBit v = false := by
    cases hA : r.testBit a <;> cases hB : r.testBit b <;> cases hV : r.testBit v <;> simp_all
  by_cases ha : a = j <;> by_cases hb : b = j <;> by_cases hv : v = j <;> simp_all

theorem terminal_no_cover (ys fixed : List Nat) (a b v : Nat)
    (legal : Legal ys) (hc : Covers ys) (hn : ys.Nodup) (hlen : ys.length ≤ 24)
    (ht : tailCheck (2^a ||| 2^b ||| 2^v) (natSort fixed) = true)
    (target : fixed.Perm (ys.filter (fun r => r.testBit a || r.testBit b || r.testBit v))) :
    False := by
  let rest := ys.filter (fun r => !(r.testBit a || r.testBit b || r.testBit v))
  have backbone := ((List.mergeSort_perm fixed natOrder).trans target).append_right rest
  have p : (natSort fixed ++ rest).Perm ys := backbone.trans (List.filter_append_perm _ _)
  have lengths := p.length_eq
  simp only [List.length_append] at lengths
  have np : rest.Nodup := List.filter_sublist.nodup hn
  apply tailCheck_sound _ _ rest ht (by omega) np
  · intro r hr
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hr
    exact List.mem_filter.mpr ⟨legal_team legal h₁,beq_iff_eq.mpr (boolean_not_trip r a b v h₂)⟩
  · exact covers_perm _ _ p.symm hc
  · intro q hq
    have h := min_degree ys q hq legal hc
    have e := p.countP_eq (fun b => contains b q)
    change 10 ≤ (natSort fixed ++ rest).countP (fun b => contains b q)
    rwa [e]

end Covering
