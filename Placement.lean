import Covering

namespace Covering

def compatible (ok : Nat → Nat → Bool) : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => ok x y = true ∧ compatible ok xs ys
  | _, _ => False

/-- Enumerate injective assignments to the source labels, in source order.
    The allowed predicate can compare point-incidence signatures, without an
    external graph isomorphism tool in the trusted path. -/
def placements (ok : Nat → Nat → Bool) : List Nat → List Nat → List (List Nat)
  | [], _ => [[]]
  | x :: xs, pool =>
    (pool.filter (ok x)).flatMap fun y =>
      (placements ok xs (pool.erase y)).map (List.cons y)

theorem placements_complete (ok : Nat → Nat → Bool) (source pool target : List Nat)
    (h : compatible ok source target) (hn : target.Nodup)
    (hp : ∀ y ∈ target, y ∈ pool) :
    target ∈ placements ok source pool := by
  induction source generalizing pool target with
  | nil =>
    cases target with
    | nil => simp [placements]
    | cons => contradiction
  | cons x xs ih =>
    cases target with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨h₁, h₂⟩ := h
      have hy := hp y (by simp)
      have hnod := List.nodup_cons.mp hn
      have hym : ∀ z ∈ ys, z ∈ pool.erase y := by
        intro z hz
        have hn : z ≠ y := by intro e; exact hnod.1 (e ▸ hz)
        exact (List.mem_erase_of_ne hn).mpr (hp z (List.mem_cons_of_mem _ hz))
      simp only [placements, List.mem_flatMap, List.mem_filter, List.mem_map]
      exact ⟨y, ⟨hy,h₁⟩, ys, ih _ _ h₂ hnod.2 hym, rfl⟩

def unrestrictedPerms (pool : List Nat) : List (List Nat) :=
  placements (fun _ _ => true) pool pool

theorem unrestrictedPerms_complete (pool target : List Nat) (hp : target.Perm pool)
    (hn : pool.Nodup) :
    target ∈ unrestrictedPerms pool := by
  apply placements_complete
  · have hl := hp.length_eq
    clear hp hn
    induction target generalizing pool with
    | nil =>
      cases pool <;> simp_all [compatible]
    | cons y ys ih =>
      cases pool with
      | nil => simp at hl
      | cons x xs =>
        exact ⟨rfl, ih _ (by simpa using hl)⟩
  · exact hp.symm.nodup hn
  · exact hp.subset

end Covering
#print axioms Covering.placements_complete
