import Std.Data.HashMap.Lemmas
import Lean
namespace Covering

abbrev KeyMap (α : Type) := Std.HashMap (List Nat) (List α)

def pushKey (idx : KeyMap α) (row : List Nat × α) : KeyMap α :=
  idx.alter row.1 (fun old => some (row.2 :: old.getD []))

def keyIndex (rows : List (List Nat × α)) : KeyMap α :=
  rows.foldl pushKey ∅

theorem push_preserves (idx : KeyMap α) (row : List Nat × α) (k : List Nat) (x : α)
    (h : x ∈ idx.getD k []) :
    x ∈ (pushKey idx row).getD k [] := by
  unfold pushKey
  rw [Std.HashMap.getD_alter]
  by_cases eq : row.1 = k
  · subst k
    simp only [beq_self_eq_true,if_true,Option.getD_some]
    exact List.mem_cons_of_mem _ (by simpa only [Std.HashMap.getD_eq_getD_getElem?] using h)
  · simpa [eq] using h

theorem keyIndex_complete (rows : List (List Nat × α)) (key : List Nat) (value : α)
    (h : (key,value) ∈ rows) : value ∈ (keyIndex rows).getD key [] := by
  have tail (rest : List (List Nat × α)) (acc : KeyMap α) (h : value ∈ acc.getD key []) :
      value ∈ (rest.foldl pushKey acc).getD key [] := by
    induction rest generalizing acc with
    | nil => exact h
    | cons row rest ih => exact ih _ (push_preserves _ _ _ _ h)
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  unfold keyIndex
  rw [List.foldl_append,List.foldl_cons]
  apply tail
  unfold pushKey
  rw [Std.HashMap.getD_alter_self]
  exact List.mem_cons_self

end Covering
