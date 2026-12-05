import Counting

namespace Covering

def dualWeights (b : Nat) : Nat := ((List.range 9).filter b.testBit).length
def dualTriples : List Nat := (List.range 512).filter (fun b => dualWeights b == 3)
def meetsOnce (a b : Nat) : Bool := dualWeights (a &&& b) == 1

def noExtension (picked : List Nat) : Bool :=
  (List.range 512).all (fun outsider => !(picked.all (meetsOnce outsider)))

def dualSearch (pool picked : List Nat) (slots : Nat) : Bool :=
  match slots with
  | 0 => noExtension picked
  | n+1 =>
    pool.all (fun t =>
        dualSearch (pool.filter (fun s => t < s && meetsOnce t s)) (t :: picked) n)

theorem dualSearch_sound (pool picked rest : List Nat) (slots outsider : Nat)
    (h : dualSearch pool picked slots = true)
    (hs : rest.Pairwise (fun a b => a < b ∧ meetsOnce a b = true))
    (hl : rest.length = slots)
    (hsu : ∀ p ∈ rest, p ∈ pool) (hnp : pool.Nodup)
    (ho : outsider < 512)
    (hMeet : ∀ b ∈ rest ++ picked, meetsOnce outsider b = true) : False := by
  induction slots generalizing pool picked rest with
  | zero =>
    have hk : rest = [] := List.length_eq_zero_iff.mp hl
    subst rest
    have blocked := List.all_eq_true.mp h outsider (List.mem_range.mpr ho)
    have yes : picked.all (meetsOnce outsider) = true := List.all_eq_true.mpr
      (fun b hb => hMeet b (by simpa using hb))
    rw [yes] at blocked
    exact Bool.noConfusion blocked
  | succ n ih =>
    rw [dualSearch] at h
    cases rest with
    | nil => simp at hl
    | cons t ts =>
      have hm := List.all_eq_true.mp h t (hsu t (by simp))
      have hp := List.pairwise_cons.mp hs
      refine ih _ _ _ hm hp.2 (by simpa using hl) ?_ (List.filter_sublist.nodup hnp) ?_
      · intro p hp'
        obtain ⟨lt, once⟩ := hp.1 p hp'
        exact List.mem_filter.mpr ⟨hsu p (List.mem_cons_of_mem _ hp'), by simp [lt, once]⟩
      · intro p hp
        rcases List.mem_append.mp hp with hv | hv
        · exact hMeet p (List.mem_append_left _ (List.mem_cons_of_mem _ hv))
        · rcases List.mem_cons.mp hv with hv | hv
          · exact hMeet p (List.mem_append_left _ (by simp [hv]))
          · exact hMeet p (List.mem_append_right _ hv)

theorem dualChecked : dualSearch dualTriples [] 7 = true := by native_decide

theorem no_seven_dual (rest : List Nat) (outsider : Nat)
    (hs : rest.Pairwise (fun a b => a < b ∧ meetsOnce a b = true))
    (hl : rest.length = 7)
    (hsu : ∀ p ∈ rest, p ∈ dualTriples) (ho : outsider < 512)
    (hm : ∀ b ∈ rest, meetsOnce outsider b = true) : False := by
  exact dualSearch_sound _ _ _ _ _ dualChecked hs hl hsu
    (List.filter_sublist.nodup List.nodup_range) ho (by simpa using hm)

end Covering
#print axioms Covering.no_seven_dual
