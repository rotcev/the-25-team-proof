import ProjectionCode
import OneAnchor
import DoublePlacement

namespace Covering

theorem mark_required (r a b flag : Nat) (hm : flag ∈ [1,2,3])
    (h : bucket r a b flag = true) : (r.testBit a || r.testBit b) = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := beq_iff_eq.mp ha
  have h₂ := beq_iff_eq.mp hb
  rw [h₁,h₂]
  rcases hm with rfl | rfl | rfl <;> decide

theorem proj_bucket_filter (ys fixed : List Nat) (a b v flag : Nat)
    (hf : fixed.Perm (ys.filter (fun w => w.testBit a || w.testBit b)))
    (hm : flag ∈ [1,2,3]) :
    (bucketRows (inCol fixed v) a b flag).Perm (bucketRows (inCol ys v) a b flag) := by
  have h := (hf.filter (fun r => r.testBit v)).filter (fun r => bucket r a b flag)
  change (bucketRows (inCol fixed v) a b flag).Perm
    (bucketRows (inCol (ys.filter (fun w => w.testBit a || w.testBit b)) v) a b flag) at h
  have eq : bucketRows (inCol (ys.filter (fun w => w.testBit a || w.testBit b)) v) a b flag =
      bucketRows (inCol ys v) a b flag := by
    unfold bucketRows inCol
    simp only [List.filter_filter]
    apply List.filter_congr
    intro w hw
    cases bk : bucket w a b flag
    · simp [bk]
    · simp [bk,mark_required w a b flag hm bk]
  rwa [eq] at h

theorem coords_nonzero_mem (n : Nat) (hb : n < 14) (hn : n ≠ 0) : n ∈ coordinates.drop 1 := by
  have eq : coordinates.drop 1 = (List.range 13).map (fun x => x + 1) := by decide
  rw [eq]
  exact List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),by omega⟩

theorem witness_tight_projection (ys fixed : List Nat) (a b v : Nat)
    (ha : a < 14) (hb : b < 14) (hv : v < 14)
    (av : a ≠ v) (bv : b ≠ v) (ab : b ≠ a)
    (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup) (hlen : ys.length ≤ 24)
    (hf : fixed.Perm (ys.filter (fun w => w.testBit a || w.testBit b)))
    (hd : degree ys (2^v) = 10) :
    ∃ rep ∈ linkReps, ∃ f g : Nat → Nat, LabelPair f g ∧ relabel f (2^v) = 1 ∧
      ((inCol ys v).map (relabel f)).Perm rep ∧ rep.Nodup ∧ g v = 0 ∧
      g a ∈ coordinates.drop 1 ∧ g b ∈ coordinates.drop 1 ∧ g b ≠ g a ∧
      (∀ flag ∈ [1,2,3], (bucketRows ((inCol fixed v).map (relabel f)) (g a) (g b) flag).Perm
                      (bucketRows rep (g a) (g b) flag)) := by
  have vp : 2^v ∈ points := List.mem_map.mpr ⟨_,List.mem_range.mpr hv,rfl⟩
  obtain ⟨rep,hr,f,g,lab,look,link⟩ := tight_link_catalogue ys (2^v) vp hd hL hC hN hlen
  have nt : rep.Nodup := by
    have prop : linkReps.all (fun r => decide r.Nodup) = true := by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp prop rep hr)
  have gv : g v = 0 := by
    have eq := (relabel_point f g lab v hv).symm.trans look
    by_cases h : g v = 0
    · exact h
    · have pos : 2^0 < 2^(g v) := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (by omega)
      omega
  have nz (j : Nat) (hj : j < 14) (ne : j ≠ v) : g j ≠ 0 := by
    intro eq
    have h₁ := lab.fg j hj
    have h₂ := lab.fg v hv
    rw [eq] at h₁
    rw [gv] at h₂
    exact ne (h₁.symm.trans h₂)
  have gne : g b ≠ g a := by
    intro e
    have h := congrArg f e
    rw [lab.fg b hb,lab.fg a ha] at h
    exact ab h
  have eq : (ys.filter (fun b => contains b (2^v))) = inCol ys v := by
    apply List.filter_congr
    intro b hb
    exact Bool.eq_iff_iff.mpr (testBit_contains_pt _ _)
  rw [eq] at link
  refine ⟨rep,hr,f,g,lab,look,link,nt,gv,
      coords_nonzero_mem _ (lab.gBound _ ha) (nz a ha av),
      coords_nonzero_mem _ (lab.gBound _ hb) (nz b hb bv),gne,?_⟩
  intro flag hflag
  have t := (proj_bucket_filter ys fixed a b v flag hf hflag).map (relabel f)
  have fga := lab.fg a ha
  have fgb := lab.fg b hb
  have r (rows : List Nat) :
      bucketRows (rows.map (relabel f)) (g a) (g b) flag =
        (bucketRows rows a b flag).map (relabel f) := by
    rw [map_bucket rows _ _ _ (lab.gBound _ ha) (lab.gBound _ hb) f,fga,fgb]
  rw [r]
  rw [← r (inCol ys v)] at t
  exact t.trans (link.filter _)

theorem proj_allowed_for_tight (ys fixed : List Nat) (a b v : Nat)
    (ha : a < 14) (hb : b < 14) (hv : v < 14)
    (av : a ≠ v) (bv : b ≠ v) (ab : b ≠ a)
    (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup) (hlen : ys.length ≤ 24)
    (hf : fixed.Perm (ys.filter (fun w => w.testBit a || w.testBit b)))
    (hd : degree ys (2^v) = 10) :
    mayBeTight (inCol fixed v) a b = true := by
  obtain ⟨rep,hr,f,g,lab,_,_,nt,_,ma,mb,ne,hp⟩ :=
    witness_tight_projection ys fixed a b v ha hb hv av bv ab hL hC hN hlen hf hd
  apply permitted_projection (inCol fixed v) rep a b ha hb g f
      ⟨lab.gPerm,lab.fPerm,lab.gBound,lab.fBound,lab.fg,lab.gf⟩ hr nt ma mb ne _ hp
  intro d hx
  have mem := hf.subset (List.mem_filter.mp hx).1
  exact (hL _ (List.mem_filter.mp mem).1).1

end Covering
#print axioms Covering.proj_allowed_for_tight
