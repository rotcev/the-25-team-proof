import ThirdBridge
import TerminalSound
import DoubleSound

namespace Covering

theorem validDoubleAnchors : parsedDoubleReps.all (fun rep => 0 < rep.marker && rep.marker < 14) = true := by
  native_decide

theorem ref_anchor_bounds (i : Nat) (rep : DoubleRep) (h : parsedDoubleReps[i]? = some rep) :
    0 < rep.marker ∧ rep.marker < 14 := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp h
  have v := Array.all_eq_true.mp validDoubleAnchors i lt
  rw [eq] at v
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using v

theorem pow_coords_member (v : Nat) (hv : v < 14) : 2^v ∈ points :=
  List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩

theorem points_of_coords_nodup (vs : List Nat) (h : vs.Nodup) :
    (vs.map (fun v => 2^v)).Nodup := by
  apply List.pairwise_map.mpr
  apply h.imp
  intro a b hne eq
  rcases Nat.lt_or_gt_of_ne hne with h'|h'
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h')) eq
  · exact (Nat.ne_of_gt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h')) eq

theorem third_ref_no_cover (rep : DoubleRep) (hmark : 0 < rep.marker ∧ rep.marker < 14)
    (hcheck : checkThirdCandidates rep = true)
    (terminal : terminalPacked.all checkTerminalChunk = true)
    (ys : List Nat) (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup)
    (hlen : ys.length ≤ 24)
    (hfixed : rep.fixed.Perm (ys.filter (fun r => r.testBit 0 || r.testBit rep.marker))) :
    False := by
  let F := rep.fixed
  let b := rep.marker
  let rest := unmarked ys 0 b
  let req := reqForTwo F 0 b
  let eligible := rep.candidates.map (fun v => 2^v)
  simp only [checkThirdCandidates,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨nd, hdef⟩, hall⟩ := hcheck
  have perm : (F ++ rest).Perm ys :=
    (hfixed.append_right rest).trans (List.filter_append_perm _ _)
  have lrest : rest.length + F.length ≤ 24 := by
    have v := perm.length_eq
    simp only [List.length_append] at v
    omega
  have hLegalRest : Legal rest := fun w hw => hL w (List.mem_filter.mp hw).1
  have reqLower (q : Nat) (hq : q ∈ points) : req q ≤ degree (F ++ rest) q := by
    have d := req_is_lower ys F 0 b (by decide) hmark.2 (Nat.ne_of_gt hmark.1) hL hC hN hlen hfixed q hq
    have eq := perm.countP_eq (fun w => contains w q)
    unfold degree at ⊢ d
    rwa [eq]
  have selected (v : Nat) (hv : v ∈ rep.candidates) :=
    List.all_eq_true.mp hall v hv
  have eval (v : Nat) (hv : v ∈ rep.candidates) :
      v < 14 ∧ v ≠ 0 ∧ v ≠ b ∧ req (2^v) = 10 ∧ degree F (2^v) ≤ req (2^v) ∧
      (allThirdExtras (inCol F v) 0 b v).all (fun new => terminalKeys.contains (keyTerminal 0 b v (F ++ new))) = true := by
    have d := selected v hv
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at d
    exact ⟨d.1.1.1.1.1,d.1.1.1.1.2,d.1.1.1.2,d.1.1.2,d.1.2,d.2⟩
  have hE (p : Nat) (hp : p ∈ eligible) : p ∈ points := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact pow_coords_member v (eval v hv).1
  have hD (p : Nat) (hp : p ∈ eligible) : degree F p ≤ req p := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (eval v hv).2.2.2.2.1
  have hElen : eligible.length = rep.candidates.length := by simp [eligible]
  have budget : 6 * rest.length < deficits F req + eligible.length := by
    change 6*(24 - F.length) < deficits F req + rep.candidates.length at hdef
    omega
  obtain ⟨q,hq,hqeq⟩ := slack_forces_tight F rest eligible req hLegalRest reqLower hE
    (points_of_coords_nodup _ nd) hD budget
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  obtain ⟨vBound,v0,vb,dreq,_,verify⟩ := eval v hv
  have vd : degree ys (2^v) = 10 := by
    have e := perm.countP_eq (fun w => contains w (2^v))
    change degree (F ++ rest) (2^v) = degree ys (2^v) at e
    exact e.symm.trans (hqeq.trans dreq)
  obtain ⟨next,hnx,pr⟩ := third_actual ys F 0 b v (by decide) hmark.2 vBound
    (Ne.symm v0) (Ne.symm vb) (Nat.ne_of_gt hmark.1) hL hC hN hlen hfixed vd
  have key := List.all_eq_true.mp verify next hnx
  exact terminal_no_cover ys (F ++ next) 0 b v hL hC hN hlen
    (terminal_hash_sound terminal 0 b v (F ++ next) key) pr

end Covering
