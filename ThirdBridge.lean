import ProjectionBridge
import TwoAnchorBridge
import ThirdPlacement

namespace Covering

theorem unmarked_relabel (rows : List Nat) (a b : Nat) (ha : a < 14) (hb : b < 14)
    (f : Nat → Nat) :
    unmarked (rows.map (relabel f)) a b = (unmarked rows (f a) (f b)).map (relabel f) := by
  unfold unmarked
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r hr
  simp [Function.comp_def,relabel_test,ha,hb]

theorem third_actual (ys fixed : List Nat) (a b v : Nat)
    (ha : a < 14) (hb : b < 14) (hv : v < 14)
    (av : a ≠ v) (bv : b ≠ v) (ab : b ≠ a)
    (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup) (hlen : ys.length ≤ 24)
    (hf : fixed.Perm (ys.filter (fun w => w.testBit a || w.testBit b)))
    (hd : degree ys (2^v) = 10) :
    ∃ rows ∈ allThirdExtras (inCol fixed v) a b v,
      (fixed ++ rows).Perm (ys.filter (fun w => w.testBit a || w.testBit b || w.testBit v)) := by
  obtain ⟨rep,hr,f,g,lab,_,link,nt,g0,ma,mb,ne,hp⟩ :=
    witness_tight_projection ys fixed a b v ha hb hv av bv ab hL hC hN hlen hf hd
  let future := (unmarked rep (g a) (g b)).map (relabel g)
  have hvp : ∀ d ∈ inCol fixed v, d < 16384 := by
    intro d hx
    have mem := hf.subset (List.mem_filter.mp hx).1
    exact (hL _ (List.mem_filter.mp mem).1).1
  have cases := third_plan_complete (inCol fixed v) rep a b v ha hb g f
    ⟨lab.gPerm,lab.fPerm,lab.gBound,lab.fBound,lab.fg,lab.gf⟩ g0 hr nt ma mb ne hvp hp
  refine ⟨future,cases,?_⟩
  have rev := dearch _ _ _ _ lab (in_col_legal _ _ hL) link
  have fr := rev.filter (fun w => !(w.testBit a || w.testBit b))
  change (unmarked (rep.map (relabel g)) a b).Perm (unmarked (inCol ys v) a b) at fr
  rw [unmarked_relabel _ _ _ ha hb g] at fr
  have hh := hf.append fr
  have eq : unmarked (inCol ys v) a b = inCol (unmarked ys a b) v := by
    simp only [unmarked,inCol,List.filter_filter,Bool.and_comm]
  rw [eq] at hh
  have full := (List.filter_append_perm (fun w => w.testBit a || w.testBit b) ys).filter
    (fun w => w.testBit a || w.testBit b || w.testBit v)
  rw [List.filter_append] at full
  have e₁ : ((ys.filter (fun w => w.testBit a || w.testBit b)).filter
      (fun w => w.testBit a || w.testBit b || w.testBit v)) =
      ys.filter (fun w => w.testBit a || w.testBit b) := by
    apply List.filter_eq_self.mpr
    intro w hw
    simp [(List.mem_filter.mp hw).2]
  have e₂ : ((unmarked ys a b).filter
      (fun w => w.testBit a || w.testBit b || w.testBit v)) = inCol (unmarked ys a b) v := by
    apply List.filter_congr
    intro w hw
    have h : (w.testBit a || w.testBit b) = false := by simpa using (List.mem_filter.mp hw).2
    rw [h]; rfl
  change (((ys.filter (fun w => w.testBit a || w.testBit b)).filter (fun w => w.testBit a || w.testBit b || w.testBit v)) ++ ((unmarked ys a b).filter (fun w => w.testBit a || w.testBit b || w.testBit v))).Perm _ at full
  rw [e₁,e₂] at full
  exact hh.trans full
end Covering
