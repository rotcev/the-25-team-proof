import ProjectionBridge
import TwoAnchorBridge
import ThirdAuditCode

namespace Covering

theorem req_is_lower (ys fixed : List Nat) (a b : Nat)
    (ha : a < 14) (hb : b < 14) (ab : b ≠ a)
    (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup) (hlen : ys.length ≤ 24)
    (hf : fixed.Perm (ys.filter (fun w => w.testBit a || w.testBit b))) :
    ∀ q ∈ points, reqForTwo fixed a b q ≤ degree ys q := by
  intro q hq
  have min := min_degree ys q hq hL hC
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have bound : j < 14 := List.mem_range.mp hj
  have lg : (2^j).log2 = j := by
    apply Nat.log2_two_pow
  unfold reqForTwo
  rw [lg]
  by_cases eqA : j = a
  · simpa [eqA] using min
  by_cases eqB : j = b
  · simpa [eqB] using min
  by_cases m : mayBeTight (inCol fixed j) a b = true
  · simpa [eqA,eqB,m] using min
  have hne : degree ys (2^j) ≠ 10 := fun e =>
    m (proj_allowed_for_tight ys fixed a b j ha hb bound (Ne.symm eqA) (Ne.symm eqB)
      ab hL hC hN hlen hf e)
  simp [eqA,eqB,m]
  omega

theorem double_deficits (ys F : List Nat) (a b : Nat)
    (ha : a < 14) (hb : b < 14) (ab : b ≠ a)
    (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup) (hlen : ys.length ≤ 24)
    (hf : F.Perm (ys.filter (fun w => w.testBit a || w.testBit b))) :
    deficits F (reqForTwo F a b) ≤ 6*(24-F.length) := by
  let rest := unmarked ys a b
  have perm : (F ++ rest).Perm ys :=
    (hf.append_right rest).trans (List.filter_append_perm _ _)
  have ln := perm.length_eq
  simp only [List.length_append] at ln
  have legalRest : Legal rest := fun r hr => hL r (List.mem_filter.mp hr).1
  have lo := req_is_lower ys F a b ha hb ab hL hC hN hlen hf
  have lo' : ∀ q ∈ points, reqForTwo F a b q ≤ degree (F ++ rest) q := by
    intro q hq
    have e := perm.countP_eq (fun r => contains r q)
    have t := lo q hq
    unfold degree at t ⊢
    rwa [e]
  have cap := bound_remaining_incidence F rest _ legalRest lo'
  omega

theorem compressOne_sound (i p : Nat) (F : List Nat) (h : compressOne i p F = true) :
    ∃ (idx : Nat) (rep : DoubleRep) (f g : Nat → Nat), parsedDoubleReps[idx]? = some rep ∧ LabelPair f g ∧
      ((f 0 = 0 ∧ f rep.marker = p) ∨ (f 0 = p ∧ f rep.marker = 0)) ∧
      (F.map (relabel f)).Perm rep.fixed := by
  cases hc : parsedDoubleCerts[(i :: p :: natSort (F.drop 10))]? with
  | none => simp [compressOne,hc] at h
  | some ct =>
    cases hr : parsedDoubleReps[ct.idx]? with
    | none => simp [compressOne,hc,hr] at h
    | some rep =>
      simp only [compressOne,hc,hr] at h
      obtain ⟨hh,hi⟩ := Bool.and_eq_true_iff.mp h
      have q := looseCheck_sound _ _ ct.f ct.g hi
      have hl : LabelPair (labelList ct.f) (labelList ct.g) :=
        ⟨q.fPerm,q.gPerm,q.fBound,q.gBound,q.gf,q.fg⟩
      simp only [anchorOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hh
      exact ⟨ct.idx,rep,_,_,hr,hl,hh,q.teamsPerm⟩

theorem reindex_double (ys fixed : List Nat) (p b : Nat) (hb : b < 14)
    (f g : Nat → Nat) (lab : LabelPair f g)
    (anch : (f 0 = 0 ∧ f b = p) ∨ (f 0 = p ∧ f b = 0))
    (hf : fixed.Perm (ys.filter (fun r => r.testBit 0 || r.testBit p))) :
    (fixed.map (relabel f)).Perm ((ys.map (relabel f)).filter (fun w => w.testBit 0 || w.testBit b)) := by
  have m : ((ys.map (relabel f)).filter (fun w => w.testBit 0 || w.testBit b)) =
      (ys.filter (fun r => r.testBit 0 || r.testBit p)).map (relabel f) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro r hr
    rcases anch with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · simp only [Function.comp_def,relabel_test,hb,h0,h1,decide_true, Bool.true_and]
      simp only [show 0 < 14 from by decide,decide_true,Bool.true_and]
    · simp only [Function.comp_def,relabel_test,hb,h0,h1,decide_true, Bool.true_and]
      simp only [show 0 < 14 from by decide,decide_true,Bool.true_and,Bool.or_comm]
  rw [m]
  exact hf.map _

end Covering
