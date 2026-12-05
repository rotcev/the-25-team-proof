import ThirdSound
import AuditTasks

namespace Covering

theorem checked_terminals_from (audit : (List.range 23).all checkTerminalsChunkIndex = true) : terminalPacked.all checkTerminalChunk = true := by
  apply List.all_eq_true.mpr
  intro text ht
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ht
  have hi' : i < 23 := by
    have n : terminalPacked.length = 23 := by native_decide
    omega
  have h := List.all_eq_true.mp audit i (List.mem_range.mpr hi')
  have s : terminalPacked[i]? = some text := by rw [List.getElem?_eq_getElem hi,eq]
  unfold checkTerminalsChunkIndex at h
  rw [s] at h
  exact h

theorem no_cover_le_24_distinct_from
    (auditD : (List.range 30).all checkRootIndex = true)
    (auditT : (List.range 1784).all checkThirdIndex = true)
    (auditE : (List.range 23).all checkTerminalsChunkIndex = true) (xs : List Nat) (hl : Legal xs) (hc : Covers xs)
    (hn : xs.Nodup) (hlen : xs.length ≤ 24) : False := by
  obtain ⟨ys,root,hr,hyL,hyC,hyN,hylen,hydeg,hyroot⟩ :=
    root_in_catalogue xs hl hc hn hlen
  have len30 : choiceTable.length = 30 := by native_decide
  obtain ⟨cs,ht,p,hp,hpp,hp0,hpd,hpair⟩ :=
    choose_second_anchor ys root hyL hyC (by omega) hr hyroot
  obtain ⟨i,hib,he⟩ := List.mem_iff_getElem.mp ht
  have hib' : i < 30 := by omega
  have hi := List.all_eq_true.mp auditD i (List.mem_range.mpr hib')
  have ite : choiceTable[i]? = some (root,cs) := by rw [List.getElem?_eq_getElem hib, he]
  unfold checkRootIndex at hi
  rw [ite] at hi
  obtain ⟨pIdx,hpIdx,eq⟩ := List.mem_map.mp hpp
  subst p
  have hpBound : pIdx < 14 := List.mem_range.mp hpIdx
  have nz : pIdx ≠ 0 := by intro e; apply hp0; subst pIdx; decide
  have ch : pIdx ∈ chooseCoords cs :=
    List.mem_filter.mpr ⟨hpIdx, List.contains_iff_mem.mpr hp⟩
  obtain ⟨F,hF,hf⟩ := roots_second_family ys root pIdx hpBound nz hyL hyC hyN (by omega) hpd hyroot
  have hi' := List.all_eq_true.mp (List.all_eq_true.mp hi pIdx ch) F hF
  have notPruned := double_deficits ys F 0 pIdx (by decide) hpBound nz hyL hyC hyN (by omega) hf
  unfold pruneOrCompress at hi'
  rw [if_neg (Nat.not_lt_of_ge notPruned)] at hi'
  obtain ⟨idx,rep,f,g,hrep,lab,anch,shape⟩ := compressOne_sound i pIdx F hi'
  let zs := ys.map (relabel f)
  have rzL : Legal zs := relabel_legal f g lab ys hyL
  have rzC : Covers zs := reindexed_covers f g lab ys hyC
  have rzN : zs.Nodup := relabel_nodup f g lab ys hyL hyN
  have rzlen : zs.length ≤ 24 := by simp only [zs,List.length_map]; omega
  have idxlt : idx < 1784 := by
    have n : parsedDoubleReps.size = 1784 := by native_decide
    obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp hrep
    omega
  have hb := ref_anchor_bounds idx rep hrep
  have finalShape := shape.symm.trans (reindex_double ys F pIdx rep.marker hb.2 f g lab anch hf)
  have tr := List.all_eq_true.mp auditT idx (List.mem_range.mpr idxlt)
  unfold checkThirdIndex at tr
  rw [hrep] at tr
  exact third_ref_no_cover rep hb tr (checked_terminals_from auditE) zs rzL rzC rzN rzlen finalShape

def distinctBlocks : List Nat → List Nat
  | [] => []
  | b :: rest =>
    let keep := distinctBlocks rest
    if keep.contains b then keep else b :: keep

theorem distinctBlocks_facts (xs : List Nat) :
    (distinctBlocks xs).Nodup ∧ (distinctBlocks xs).length ≤ xs.length ∧
    ∀ x, x ∈ distinctBlocks xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinctBlocks]
  | cons b bs ih =>
    obtain ⟨nd,len,mem⟩ := ih
    by_cases hb : b ∈ distinctBlocks bs
    · have hbs := (mem b).mp hb
      have ht : (distinctBlocks bs).contains b := List.contains_iff_mem.mpr hb
      simp only [distinctBlocks,ht,if_true]
      refine ⟨nd, by simp; omega, ?_⟩
      intro x
      rw [mem]
      simp only [List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => by simpa [e] using hbs) id⟩
    · have nt : (distinctBlocks bs).contains b = false := by simpa using hb
      simp only [distinctBlocks,nt,Bool.false_eq_true,if_false]
      refine ⟨List.nodup_cons.mpr ⟨hb,nd⟩, by simp; omega, ?_⟩
      intro x
      simp only [List.mem_cons,mem]
theorem no_cover_le_24_from
    (auditD : (List.range 30).all checkRootIndex = true)
    (auditT : (List.range 1784).all checkThirdIndex = true)
    (auditE : (List.range 23).all checkTerminalsChunkIndex = true) (xs : List Nat) (hl : Legal xs) (hc : Covers xs) (hlen : xs.length ≤ 24) :
    False := by
  let ys := distinctBlocks xs
  have eqMem (b : Nat) : b ∈ ys ↔ b ∈ xs := (distinctBlocks_facts xs).2.2 b
  have yL : Legal ys := fun b hb => hl b ((eqMem b).mp hb)
  have yC : Covers ys := by
    intro t ht
    obtain ⟨b,hb,hc⟩ := hc t ht
    exact ⟨b,(eqMem b).mpr hb,hc⟩
  have yN : ys.Nodup := (distinctBlocks_facts xs).1
  have yLen : ys.length ≤ xs.length := (distinctBlocks_facts xs).2.1
  exact no_cover_le_24_distinct_from auditD auditT auditE ys yL yC yN (by omega)

theorem covering_number_14_6_3_from
    (auditD : (List.range 30).all checkRootIndex = true)
    (auditT : (List.range 1784).all checkThirdIndex = true)
    (auditE : (List.range 23).all checkTerminalsChunkIndex = true) :
    (∃ blocks : List Nat, blocks.length = 25 ∧ Legal blocks ∧ Covers blocks) ∧
    (∀ blocks : List Nat, Legal blocks → Covers blocks → 25 ≤ blocks.length) := by
  refine ⟨twenty_five_suffice, ?_⟩
  intro blocks hl hc
  by_cases h : 25 ≤ blocks.length
  · exact h
  · exact (no_cover_le_24_from auditD auditT auditE blocks hl hc (by omega)).elim

end Covering
#print axioms Covering.covering_number_14_6_3_from
