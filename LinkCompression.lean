import LinkIso
import LinkPerm1
import LinkPerm2
import LinkData0
import LinkData1
import LinkData2

namespace Covering

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem comp1 : checkCompress 1 linkData1 linkPerm1 = true := by native_decide
theorem comp2 : checkCompress 2 linkData2 linkPerm2 = true := by native_decide

theorem three_normal_catalogue (mode : Nat) (modeBound : mode ≤ 2) (sol : List Nat)
    (hn : sol.Nodup) (hl : sol.length = 5)
    (hp : ∀ b ∈ sol, b ∈ linkPool)
    (hm : ∀ p ∈ linkNeed mode, ∃ b ∈ sol, contains b p = true) :
    ∃ target ∈ linkReps, ∃ f g, Iso (rawLink mode sol) target f g := by
  have aux (rows : List (List Nat)) (certs : List (Nat × List Nat × List Nat))
      (h₁ : linkCheck mode rows = true) (h₂ : checkCompress mode rows certs = true) :
      ∃ target ∈ linkReps, ∃ f g, Iso (rawLink mode sol) target f g := by
    obtain ⟨row, hm, hp⟩ := linkCheck_sound mode rows sol h₁ hn hl hp hm
    obtain ⟨target, ht, f, g, hi⟩ := checkCompress_sound mode rows certs h₂ row hm
    have same : (rawLink mode sol).Perm (rawLink mode row) :=
      (hp.symm.map (fun x => x ||| 1)).append_left _
    exact ⟨target, ht, f, g, {hi with teamsPerm := (same.map _).trans hi.teamsPerm}⟩
  have hm0 : mode = 0 ∨ mode = 1 ∨ mode = 2 := by omega
  rcases hm0 with rfl | rfl | rfl
  · obtain ⟨row, ho, pp⟩ := linkCheck_sound 0 linkData0 sol linkData0_checked hn hl hp hm
    simp [linkData0] at ho
  · exact aux _ _ linkData1_checked comp1
  · exact aux _ _ linkData2_checked comp2

end Covering
#print axioms Covering.three_normal_catalogue
