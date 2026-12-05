import LinkReps
import TightBudget
namespace Covering
def anchorChoices : List (List Nat) := [[32, 128, 256, 512, 1024], [16, 32, 64, 128, 1024], [64, 1024, 2048, 4096, 8192], [16, 32, 256, 512, 1024], [32, 64, 512, 1024, 8192], [8, 64, 512, 1024, 8192], [8, 16, 64, 1024, 8192], [8, 16, 32, 1024, 2048], [8, 16, 32, 4096, 8192], [8, 256, 512, 1024, 2048], [32, 64, 128, 256, 512], [32, 64, 128, 256, 512], [8, 64, 128, 256, 512], [32, 64, 128, 256, 512], [8, 16, 32, 64, 256], [8, 64, 128, 256, 512], [32, 256, 512, 1024, 2048], [8, 256, 512, 1024, 2048], [8, 16, 64, 1024, 2048], [8, 16, 64, 128, 512], [8, 16, 32, 256, 512], [8, 16, 32, 64, 128], [512, 1024, 2048, 4096, 8192], [512, 1024, 2048, 4096, 8192], [256, 1024, 2048, 4096, 8192], [32, 64, 128, 512, 2048], [8, 64, 128, 512, 2048], [8, 16, 32, 64, 128], [8, 16, 32, 64, 256], [64, 128, 512, 1024, 2048]]

def choiceTable := linkReps.zip anchorChoices

theorem five_verified :
    choiceTable.all (fun (candidate, choices) =>
      choices.length == 5 &&
      choices.all (fun p => points.contains p && p != 1 && degree candidate (p ||| 1) == 4) &&
      decide choices.Nodup) = true := by native_decide

theorem choose_second_anchor (ys rep : List Nat) (hL : Legal ys) (hC : Covers ys)
    (hlen : ys.length ≤ 24) (hre : rep ∈ linkReps)
    (hr : (ys.filter (fun b => b.testBit 0)).Perm rep) :
    ∃ choices, (rep,choices) ∈ choiceTable ∧
      ∃ p ∈ choices, p ∈ points ∧ p ≠ 1 ∧ degree ys p = 10 ∧ degree rep (p ||| 1) = 4 := by
  have eq : choiceTable.map Prod.fst = linkReps := by
    have len : linkReps.length = anchorChoices.length := by decide
    simp [choiceTable,List.map_fst_zip,len]
  rw [← eq] at hre
  obtain ⟨⟨r,cs⟩, B, w⟩ := List.mem_map.mp hre
  change r = rep at w
  subst r
  have t := List.all_eq_true.mp five_verified _ B
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at t
  obtain ⟨⟨len, good⟩, nd⟩ := t
  have H (p : Nat) (hp : p ∈ cs) := List.all_eq_true.mp good p hp
  obtain ⟨p,hp,low⟩ := any_five_have_tight ys cs hlen hL hC nd (by omega)
    (fun v hv => List.contains_iff_mem.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (H v hv)).1).1)
  have h := H p hp
  simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, beq_iff_eq] at h
  exact ⟨cs,B,p,hp,h.1.1,h.1.2,low,h.2⟩

end Covering
#print axioms Covering.choose_second_anchor
