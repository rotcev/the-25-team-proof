import ExtractSecond
import RootShape
import TightBudget

namespace Covering

theorem legal_perm (xs ys : List Nat) (pr : xs.Perm ys) (h : Legal xs) : Legal ys :=
  fun b hb => h b (pr.symm.subset hb)

theorem covers_perm (xs ys : List Nat) (pr : xs.Perm ys) (h : Covers xs) : Covers ys := by
  intro t ht
  obtain ⟨b,hb,hh⟩ := h t ht
  exact ⟨b,pr.subset hb,hh⟩

theorem split_by_subfamily (xs forced : List Nat) (hN : xs.Nodup)
    (hF : forced.Nodup) (sub : ∀ b ∈ forced, b ∈ xs) :
    (forced ++ xs.filter (fun b => !forced.contains b)).Perm xs := by
  have split := List.filter_append_perm (fun b => forced.contains b) xs
  let shared := xs.filter (fun b => forced.contains b)
  have hSh (b : Nat) (hb : b ∈ shared) : b ∈ forced :=
    List.contains_iff_mem.mp (List.mem_filter.mp hb).2
  have hF' (b : Nat) (hb : b ∈ forced) : b ∈ shared :=
    List.mem_filter.mpr ⟨sub b hb,List.contains_iff_mem.mpr hb⟩
  have hShN : shared.Nodup := List.filter_sublist.nodup hN
  have h₁ := card_subset_nodup shared forced hShN hSh
  have h₂ := card_subset_nodup forced shared hF hF'
  have p := complete_list_perm shared forced hShN (by omega) hSh
  exact (p.append_right _).trans split

theorem second_ordered (ys : List Nat) (j : Nat) (hj : j ∈ bitLabels.drop 2)
    (hN : ys.Nodup) (h : ys.filter (fun b => contains b 3) = fixedLinkBase)
    (hd : degree ys (secondKey j) = 3) :
    ∃ a b, a < b ∧ (twoAdditional ys j).Perm [a,b] := by
  have len := second_two ys j hj h hd
  have nd : (twoAdditional ys j).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup hN)
  cases he : twoAdditional ys j with
  | nil => rw [he] at len; simp at len
  | cons a rest =>
    cases rest with
    | nil => rw [he] at len; simp at len
    | cons b rest =>
      have restEmpty : rest = [] := by
        rw [he] at len
        change rest.length + 1 + 1 = 2 at len
        exact List.length_eq_zero_iff.mp (by omega)
      subst rest
      rw [he] at nd
      have ab : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      rcases Nat.lt_or_gt_of_ne ab with lt | gt
      · exact ⟨a,b,lt,.refl _⟩
      · exact ⟨b,a,gt,.swap _ _ _⟩

def seedRest (xs : List Nat) (mode : Nat) :=
  xs.filter (fun b => !(fixedLink mode).contains b)

theorem root_five_seed_at (xs : List Nat) (p : Nat) (hp : p ∈ points) (dp : degree xs p = 10)
    (hL : Legal xs) (hC : Covers xs) (hN : xs.Nodup) (hlen : xs.length ≤ 24) :
    ∃ f g : Nat → Nat, LabelPair f g ∧ relabel f p = 1 ∧
      let ys := xs.map (relabel f)
      ∃ mode ≤ 2, Legal ys ∧ Covers ys ∧ ys.Nodup ∧
      ys.length ≤ 24 ∧ degree ys 1 = 10 ∧ degree ys 3 = 3 ∧ degree ys 5 = 3 ∧
      ∀ b ∈ fixedLink mode, b ∈ ys := by
  obtain ⟨u,v,oldLab,pAtZero,j,hj,hLz,hCz,hNz,hlenz,hdz,hbase,hjd⟩ := root_shape_at xs p hp dp hL hC hN hlen
  let zs := xs.map (relabel u)
  obtain ⟨a,b,lt,hTwo⟩ := second_ordered zs j hj hNz hbase hjd
  have admissible (w : Nat) (hw : w ∈ [a,b]) : w ∈ candidatesSecond j := by
    have hm := hTwo.symm.subset hw
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hm
    obtain ⟨h₃, h₄⟩ := List.mem_filter.mp h₁
    exact List.mem_filter.mpr ⟨legal_team hLz h₃, Bool.and_eq_true_iff.mpr ⟨h₄,h₂⟩⟩
  obtain ⟨mode,mm,f,g,hf0,hf1,hf2,iso⟩ := second_iso j a b hj
    (admissible a (by simp)) (admissible b (by simp)) lt
    (secondPairUnion zs j a b hj hLz hCz hbase hTwo)
  have labels : LabelPair f g := ⟨iso.fPerm,iso.gPerm,iso.fBound,iso.gBound,iso.gf,iso.fg⟩
  have g0 := labels.gf 0 (by decide)
  rw [hf0] at g0
  let ys := zs.map (relabel f)
  have d : degree ys 1 = 10 := by
    have x := relabel_degree f g labels zs hLz (2^0) (by decide)
    rw [relabel_point f g labels 0 (by decide), g0] at x
    exact x.trans hdz
  have g1 := labels.gf 1 (by decide)
  rw [hf1] at g1
  have gj := labels.gf 2 (by decide)
  rw [hf2] at gj
  have hjlt : j < 14 := List.mem_range.mp (List.mem_of_mem_drop hj)
  have mapped3 : relabel f 3 = 3 := by
    change relabel f ((2^0) ||| (2^1)) = 3
    rw [relabel_or, relabel_point f g labels 0 (by decide), relabel_point f g labels 1 (by decide), g0,g1]
    rfl
  have mapped5 : relabel f (secondKey j) = 5 := by
    change relabel f ((2^0) ||| (2^j)) = 5
    rw [relabel_or, relabel_point f g labels 0 (by decide), relabel_point f g labels j hjlt, g0,gj]
    rfl
  have d3 : degree ys 3 = 3 := by
    have d := relabel_degree f g labels zs hLz 3 (by decide)
    rw [mapped3] at d
    change degree ys 3 = _
    rw [d]
    exact List.countP_eq_length_filter.trans (by rw [hbase]; decide)
  have d5 : degree ys 5 = 3 := by
    have bound : secondKey j < 16384 :=
      Nat.or_lt_two_pow (by decide) (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) hjlt)
    have d := relabel_degree f g labels zs hLz (secondKey j) bound
    rw [mapped5] at d
    exact d.trans hjd
  have ysmap : ys = xs.map (relabel (u ∘ f)) := by
    unfold ys zs
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    exact relabel_comp u f x labels.fBound
  have pointMap : relabel (u ∘ f) p = 1 := by
    rw [← relabel_comp u f _ labels.fBound, pAtZero]
    have q := relabel_point f g labels 0 (by decide)
    rw [g0] at q
    exact q
  refine ⟨u ∘ f,g ∘ v,labelPair_comp u v f g oldLab labels,pointMap,?_⟩
  have outcome : ∃ mode ≤ 2, Legal ys ∧ Covers ys ∧ ys.Nodup ∧
      ys.length ≤ 24 ∧ degree ys 1 = 10 ∧ degree ys 3 = 3 ∧ degree ys 5 = 3 ∧
      ∀ b ∈ fixedLink mode, b ∈ ys := by
    refine ⟨mode,mm,relabel_legal f g labels zs hLz,reindexed_covers f g labels zs hCz,
      relabel_nodup f g labels zs hLz hNz,by simpa [ys,zs] using hlen,d,d3,d5,?_⟩
    intro b hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (iso.teamsPerm.symm.subset hb)
    apply List.mem_map.mpr
    refine ⟨w,?_,rfl⟩
    rcases List.mem_append.mp hw with hh | hh
    · rw [← hbase] at hh
      exact (List.mem_filter.mp hh).1
    · exact (List.mem_filter.mp (List.mem_filter.mp (hTwo.symm.subset hh)).1).1
  simpa only [ysmap] using outcome

theorem root_five_seed (xs : List Nat) (hL : Legal xs) (hC : Covers xs)
    (hN : xs.Nodup) (hlen : xs.length ≤ 24) :
    ∃ ys : List Nat, ∃ mode ≤ 2, Legal ys ∧ Covers ys ∧ ys.Nodup ∧
      ys.length ≤ 24 ∧ degree ys 1 = 10 ∧ degree ys 3 = 3 ∧ degree ys 5 = 3 ∧
      ∀ b ∈ fixedLink mode, b ∈ ys := by
  obtain ⟨p,hp,dp⟩ := tight_exists_unconditional xs hlen hL hC
  obtain ⟨f,g,lp,p0,res⟩ := root_five_seed_at xs p hp dp hL hC hN hlen
  exact ⟨_,res⟩

end Covering
#print axioms Covering.root_five_seed
