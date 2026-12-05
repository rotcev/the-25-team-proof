import CompleteSeed
import LinkCompression

namespace Covering

theorem tight_link_catalogue (xs : List Nat) (p : Nat) (hp : p ∈ points) (dp : degree xs p = 10)
    (hL : Legal xs) (hC : Covers xs) (hN : xs.Nodup) (hlen : xs.length ≤ 24) :
    ∃ candidate ∈ linkReps, ∃ f g : Nat → Nat, LabelPair f g ∧ relabel f p = 1 ∧
      ((xs.filter (fun b => contains b p)).map (relabel f)).Perm candidate := by
  obtain ⟨u,v,uv,p0,mode,hm,hl,hc,hn,hLen,d1,d3,d5,hsub⟩ := root_five_seed_at xs p hp dp hL hC hN hlen
  let zs := xs.map (relabel u)
  obtain ⟨cvr,nl,nd,admissible,preRoot⟩ := rooted_five_split zs mode hm hl hc hn d1 d3 d5 hsub
  obtain ⟨candidate,hca,f,g,iso⟩ := three_normal_catalogue mode hm _ nd nl admissible
    (normalized_link_requirements _ _ _ cvr (fun b hb => (by simpa using (List.mem_filter.mp hb).2)))
  have fg : LabelPair f g := ⟨iso.fPerm,iso.gPerm,iso.fBound,iso.gBound,iso.gf,iso.fg⟩
  have link := (preRoot.map (relabel f)).trans iso.teamsPerm
  have pBound : p < 16384 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (List.mem_range.mp hi)
  have initial := relabel_through u v uv xs hL p pBound
  rw [p0] at initial
  simp only [flag_one] at initial
  have link' := link
  rw [initial, List.map_map] at link'
  have labels : LabelPair (u ∘ f) (g ∘ v) := labelPair_comp u v f g uv fg
  have hpz : relabel (u ∘ f) p = 1 := by
    rw [← relabel_comp u f p fg.fBound, p0]
    have g0 := fg.gf 0 (by decide)
    rw [iso.f0] at g0
    have h := relabel_point f g fg 0 (by decide)
    rw [g0] at h
    exact h
  refine ⟨candidate,hca,u ∘ f,g ∘ v,labels,hpz,?_⟩
  exact (by simpa only [Function.comp_def,relabel_comp u f _ fg.fBound] using link')

theorem root_in_catalogue (xs : List Nat) (hL : Legal xs) (hC : Covers xs)
    (hN : xs.Nodup) (hlen : xs.length ≤ 24) :
    ∃ ys : List Nat, ∃ candidate ∈ linkReps,
      Legal ys ∧ Covers ys ∧ ys.Nodup ∧ ys.length = 24 ∧
      degree ys 1 = 10 ∧ (ys.filter (fun b => b.testBit 0)).Perm candidate := by
  obtain ⟨p,hp,dp⟩ := tight_exists_unconditional xs hlen hL hC
  obtain ⟨cand,hc,f,g,lab,p0,lk⟩ := tight_link_catalogue xs p hp dp hL hC hN hlen
  let ys := xs.map (relabel f)
  have ly := relabel_legal f g lab xs hL
  have cy := reindexed_covers f g lab xs hC
  have ny := relabel_nodup f g lab xs hL hN
  have ylower := twenty_four_required ys ly cy
  have yupper : ys.length ≤ 24 := by simpa [ys] using hlen
  have pp : p < 16384 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (List.mem_range.mp hi)
  have passthrough := relabel_through f g lab xs hL p pp
  have dd := relabel_degree f g lab xs hL p pp
  rw [p0] at dd passthrough
  simp only [flag_one] at passthrough
  exact ⟨ys,cand,hc,ly,cy,ny,by omega,dd.trans dp,(List.Perm.of_eq passthrough).trans lk⟩

end Covering
#print axioms Covering.tight_link_catalogue
