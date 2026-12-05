import Covering
namespace Covering

def nearWitness : List Nat := [6624, 10424, 6236, 854, 4454, 12429, 9072, 2203, 8757, 5009, 13381, 8906, 3748, 15936, 6307, 3651, 4654, 13362, 3864, 1237, 10503, 13704, 1385, 1422]

theorem nearWitness_length : nearWitness.length = 24 := by decide

theorem nearWitness_legal : Legal nearWitness := by
  have h : nearWitness.all (fun b => b < 16384 && weight b == 6) = true := by native_decide
  intro b hb
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using List.all_eq_true.mp h b hb

theorem nearWitness_distinct : nearWitness.Nodup := by decide

theorem missedTriple : 521 ∈ triples := by
  have h : triples.contains 521 = true := by native_decide
  exact List.contains_iff_mem.mp h

/-- In the 1-based display labels, the missing trio is {1,4,10}. -/
theorem nearWitness_misses_one : ∀ t ∈ triples,
    (∃ b ∈ nearWitness, contains b t = true) ↔ t ≠ 521 := by
  have h : triples.all (fun t => (nearWitness.any (fun b => contains b t)) == (t != 521)) = true := by
    native_decide
  intro t ht
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h t ht)
  rw [← List.any_eq_true,eq]
  simp

end Covering
#print axioms Covering.nearWitness_misses_one
