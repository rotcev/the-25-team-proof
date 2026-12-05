import DoublePlacement
import OneAnchor

namespace Covering

theorem dearch (source rep : List Nat) (f g : Nat → Nat) (lab : LabelPair f g)
    (hL : Legal source) (h : (source.map (relabel f)).Perm rep) :
    (rep.map (relabel g)).Perm source := by
  have hg := h.symm.map (relabel g)
  rw [List.map_map] at hg
  have hi : source.map (relabel g ∘ relabel f) = source := by
    rw [← List.map_id source]
    simp only [List.map_id]
    have p : source.map (relabel g ∘ relabel f) = source.map id := List.map_congr_left
      (fun b hb => relabel_inverse g f b (hL b hb).1 lab.gBound lab.fg)
    simpa using p
  exact (hi ▸ hg)

theorem map_in_col (rows : List Nat) (g : Nat → Nat) (i : Nat) (hi : i < 14) :
    inCol (rows.map (relabel g)) i = (inCol rows (g i)).map (relabel g) := by
  unfold inCol
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b hb
  simp [Function.comp_def,relabel_test,hi]

theorem map_out_col (rows : List Nat) (g : Nat → Nat) (i : Nat) (hi : i < 14) :
    outCol (rows.map (relabel g)) i = (outCol rows (g i)).map (relabel g) := by
  unfold outCol
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b hb
  simp [Function.comp_def,relabel_test,hi]

theorem inCol_comm (rows : List Nat) (i j : Nat) :
    inCol (inCol rows i) j = inCol (inCol rows j) i := by
  simp only [inCol,List.filter_filter,Bool.and_comm]

theorem in_col_legal (rows : List Nat) (j : Nat) (h : Legal rows) : Legal (inCol rows j) :=
  fun b hb => h b (List.mem_filter.mp hb).1

theorem roots_second_family (ys root : List Nat) (p : Nat) (hp : p < 14) (hp0 : p ≠ 0)
    (hL : Legal ys) (hC : Covers ys) (hN : ys.Nodup) (hlen : ys.length ≤ 24)
    (hd : degree ys (2^p) = 10) (hRoot : (inCol ys 0).Perm root) :
    ∃ fixed ∈ rawTwoAnchors root p,
      fixed.Perm (ys.filter (fun b => b.testBit 0 || b.testBit p)) := by
  have pKey : 2^p ∈ points := List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩
  obtain ⟨rep,hrep,f,g,lab,p0,link⟩ := tight_link_catalogue ys (2^p) pKey hd hL hC hN hlen
  have pf : 2^(g p) = 1 := (relabel_point f g lab p hp).symm.trans p0
  have gp : g p = 0 := by
    by_cases h : g p = 0
    · exact h
    · have pos : 2^0 < 2^(g p) := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (by omega)
      omega
  have g0n : g 0 ≠ 0 := by
    intro e
    have e₁ := lab.fg 0 (by decide)
    have e₂ := lab.fg p hp
    rw [e] at e₁
    rw [gp] at e₂
    exact hp0 (e₂.symm.trans e₁)
  have g0b := lab.gBound 0 (by decide)
  have g0m : g 0 ∈ coordinates.drop 1 := by
    have e : coordinates.drop 1 = (List.range 13).map (fun x => x + 1) := by decide
    rw [e]
    exact List.mem_map.mpr ⟨g 0 - 1,List.mem_range.mpr (by omega),by omega⟩
  have e : ys.filter (fun b => contains b (2^p)) = inCol ys p := by
    apply List.filter_congr
    intro b hb
    exact Bool.eq_iff_iff.mpr (testBit_contains_pt _ _)
  rw [e] at link
  have rev := dearch _ _ _ _ lab (in_col_legal _ _ hL) link
  have repl : ((inCol rep (g 0)).map (relabel g)).Perm (inCol root p) := by
    have filt := rev.filter (fun b => b.testBit 0)
    change (inCol (rep.map (relabel g)) 0).Perm (inCol (inCol ys p) 0) at filt
    rw [map_in_col rep g 0 (by decide), inCol_comm ys p 0] at filt
    exact filt.trans (hRoot.filter _)
  have nh : (inCol root p).Nodup :=
    List.filter_sublist.nodup (hRoot.nodup (List.filter_sublist.nodup hN))
  have allow : ∀ j < 14, keepAnchors p (g 0) j (g j) = true := by
    intro j hj
    by_cases z : j=0
    · simp [keepAnchors,z]
    · by_cases w : j=p <;> simp [keepAnchors,z,w,gp,hp0]
  let fixed := root ++ (outCol rep (g 0)).map (relabel g)
  have belongs : fixed ∈ rawTwoAnchors root p :=
    doublePlacement_complete root p rep (g 0) hrep g0m g f
      ⟨lab.gPerm,lab.fPerm,lab.gBound,lab.fBound,lab.fg,lab.gf⟩ nh repl allow
  refine ⟨fixed,belongs,?_⟩
  have extra := rev.filter (fun b => !b.testBit 0)
  change (outCol (rep.map (relabel g)) 0).Perm (outCol (inCol ys p) 0) at extra
  rw [map_out_col rep g 0 (by decide)] at extra
  have r := hRoot.symm.append extra
  have tail_eq : outCol (inCol ys p) 0 = inCol (outCol ys 0) p := by
    simp only [inCol,outCol,List.filter_filter,Bool.and_comm]
  rw [tail_eq] at r
  have hFull := (List.filter_append_perm (fun b => b.testBit 0) ys).filter
    (fun b => b.testBit 0 || b.testBit p)
  rw [List.filter_append] at hFull
  have headEq : (inCol ys 0).filter (fun b => b.testBit 0 || b.testBit p) = inCol ys 0 := by
    apply List.filter_eq_self.mpr
    intro b hb
    simp [(List.mem_filter.mp hb).2]
  have tailEq : (outCol ys 0).filter (fun b => b.testBit 0 || b.testBit p) = inCol (outCol ys 0) p := by
    apply List.filter_congr
    intro b hb
    have hbit : b.testBit 0 = false := by simpa using (List.mem_filter.mp hb).2
    simp [hbit]
  change (((inCol ys 0).filter (fun b => b.testBit 0 || b.testBit p)) ++ ((outCol ys 0).filter (fun b => b.testBit 0 || b.testBit p))).Perm _ at hFull
  rw [headEq,tailEq] at hFull
  exact r.trans hFull

end Covering
#print axioms Covering.roots_second_family
