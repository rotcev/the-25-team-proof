import Segments

namespace Covering

theorem pair_label_form (p : Nat) (hp : p ∈ pairs) (i : Nat) (hi : i < 14)
    (h : contains p (2^i) = true) :
    ∃ j < 14, j ≠ i ∧ p = (2^i ||| 2^j) := by
  have hcheck := List.all_eq_true.mp
    (List.all_eq_true.mp pairLabelCheck i (List.mem_range.mpr hi)) p hp
  simp [h] at hcheck
  obtain ⟨j,hj,h₁,h₂⟩ := hcheck
  exact ⟨j,List.mem_range.mp hj,h₁,h₂⟩

theorem root_shape_at (xs : List Nat) (p : Nat) (hp : p ∈ points) (hpd : degree xs p = 10)
    (hL : Legal xs) (hC : Covers xs) (hn : xs.Nodup) (hlen : xs.length ≤ 24) :
    ∃ f g : Nat → Nat, LabelPair f g ∧ relabel f p = 1 ∧
      let ys := xs.map (relabel f)
      ∃ j ∈ bitLabels.drop 2, Legal ys ∧ Covers ys ∧ ys.Nodup ∧
      ys.length ≤ 24 ∧ degree ys 1 = 10 ∧
      ys.filter (fun b => contains b 3) = fixedLinkBase ∧
      degree ys (1 ||| 2^j) = 3 := by
  obtain ⟨q,hq,r,hr,hqr,hqd,hrd⟩ := has_two_partners xs p hp hL hC hpd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hib : i < 14 := List.mem_range.mp hi
  obtain ⟨j,hj,hji,eq⟩ := pair_label_form q (List.mem_filter.mp hq).1 i hib (List.mem_filter.mp hq).2
  obtain ⟨k,hk,hki,er⟩ := pair_label_form r (List.mem_filter.mp hr).1 i hib (List.mem_filter.mp hr).2
  have hkj : k ≠ j := by intro e; exact hqr (eq.trans (e ▸ er).symm)
  have hdeg : degree xs ((2^i) ||| (2^j)) = 3 := by rwa [eq] at hqd
  obtain ⟨f,g,hpair,hfi,hfj,hbase⟩ := first_pair_normalization xs hL hC i j hib hj hji hdeg
  let ys := xs.map (relabel f)
  have g0 : g i = 0 := by simpa [hfi] using hpair.gf 0 (by decide)
  have g1 : g j = 1 := by simpa [hfj] using hpair.gf 1 (by decide)
  have gk0 : g k ≠ 0 := by
    intro e
    have z := hpair.fg k hk
    rw [e, hfi] at z
    exact hki z.symm
  have gk1 : g k ≠ 1 := by
    intro e
    have z := hpair.fg k hk
    rw [e, hfj] at z
    exact hkj z.symm
  have gkb := hpair.gBound k hk
  have gkm : g k ∈ bitLabels.drop 2 := by
    have q : (List.range 14).drop 2 = (List.range 12).map (fun i => i + 2) := by decide
    unfold bitLabels
    rw [q]
    exact List.mem_map.mpr ⟨g k - 2, List.mem_range.mpr (by omega), by omega⟩
  have pMap : relabel f (2^i) = 1 := by
    rw [relabel_point f g hpair i hib, g0]
  refine ⟨f,g,hpair,pMap,g k,gkm,relabel_legal f g hpair xs hL,reindexed_covers f g hpair xs hC,
    relabel_nodup f g hpair xs hL hn, by simpa [ys] using hlen, ?_,hbase,?_⟩
  · have c : 2^i < 16384 := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hib
    have q := relabel_degree f g hpair xs hL (2^i) c
    rw [relabel_point f g hpair i hib, g0, hpd] at q
    exact q
  · have c : (2^i ||| 2^k) < 16384 :=
      Nat.or_lt_two_pow (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hib)
       (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hk)
    have q := relabel_degree f g hpair xs hL (2^i ||| 2^k) c
    rw [relabel_or, relabel_point f g hpair i hib, relabel_point f g hpair k hk, g0, ← er] at q
    exact q.trans hrd

theorem root_shape (xs : List Nat) (hL : Legal xs) (hC : Covers xs)
    (hn : xs.Nodup) (hlen : xs.length ≤ 24) :
    ∃ ys : List Nat, ∃ j ∈ bitLabels.drop 2, Legal ys ∧ Covers ys ∧ ys.Nodup ∧
      ys.length ≤ 24 ∧ degree ys 1 = 10 ∧
      ys.filter (fun b => contains b 3) = fixedLinkBase ∧
      degree ys (1 ||| 2^j) = 3 := by
  obtain ⟨p,hp,hpd⟩ := tight_exists_unconditional xs hlen hL hC
  obtain ⟨f,g,lab,point,out⟩ := root_shape_at xs p hp hpd hL hC hn hlen
  exact ⟨_,out⟩

end Covering
#print axioms Covering.root_shape
