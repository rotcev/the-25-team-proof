import SmallLink

namespace Covering

def checkAll (pool : List Nat) (cap : Nat) (ok : List Nat → Bool)
    (banned : Nat) (accum : List Nat) (fuel : Nat) (rules : List Rule) : Bool :=
  if tally false rules > cap * fuel || rules.any (fun r => r.left > fuel) then true
  else match fuel with
    | 0 => ok accum
    | n+1 =>
      let supp := ((pick banned rules).map (·.support)).getD pool
      (branches banned supp).all (fun (b, prior) =>
        banned.testBit b || checkAll pool cap ok (ban prior b) (b :: accum) n (advance rules b))

theorem checkAll_sound (pool : List Nat) (cap : Nat) (ok : List Nat → Bool)
    (fuel : Nat) (rules : List Rule) (sol accum : List Nat) (banned : Nat)
    (nodup : sol.Nodup) (clear : ∀ b ∈ sol, banned.testBit b = false)
    (len : sol.length = fuel) (sub : ∀ b ∈ sol, b ∈ pool)
    (hp : supports rules pool) (cp : ∀ b ∈ pool, hit false rules b ≤ cap)
    (hs : meets rules sol)
    (done : checkAll pool cap ok banned accum fuel rules = true) :
    ∃ canon : List Nat, canon.Perm (sol ++ accum) ∧ ok canon = true := by
  have prune (rules : List Rule) (sol : List Nat) (fuel : Nat)
      (len : sol.length = fuel) (sub : ∀ b ∈ sol, b ∈ pool)
      (cp : ∀ b ∈ pool, hit false rules b ≤ cap) (hs : meets rules sol) :
      (¬ tally false rules > cap * fuel) ∧ rules.any (fun r => r.left > fuel) = false := by
    have p := tally_bound false cap sol rules hs (fun b hb => cp b (sub b hb))
    rw [len] at p
    refine ⟨Nat.not_lt_of_ge p, ?_⟩
    cases h : rules.any (fun r => r.left > fuel) with
    | false => rfl
    | true =>
      obtain ⟨r, hr, hv⟩ := List.any_eq_true.mp h
      have h₁ := hs r hr
      have h₂ := List.countP_le_length (p := fun b => contains b r.key) (l := sol)
      simp at hv
      omega
  induction fuel generalizing rules sol accum banned with
  | zero =>
    have h₁ := prune rules sol 0 len sub cp hs
    rw [checkAll] at done
    simp only [decide_eq_false h₁.1, h₁.2, Bool.false_or, Bool.false_eq_true, if_false] at done
    cases sol with
    | nil => exact ⟨accum, List.Perm.refl _, done⟩
    | cons => simp at len
  | succ n ih =>
    have h₁ := prune rules sol (n+1) len sub cp hs
    rw [checkAll] at done
    simp only [decide_eq_false h₁.1, h₁.2, Bool.false_or, Bool.false_eq_true, if_false] at done
    let supp := ((pick banned rules).map (·.support)).getD pool
    have ov : ∃ b ∈ supp, b ∈ sol := by
      cases h : pick banned rules with
      | none =>
        cases sol with
        | nil => simp at len
        | cons b bs =>
          exact ⟨b, by simpa [supp, h] using sub b (by simp), by simp⟩
      | some r =>
        obtain ⟨hc, hm⟩ := pick_valid _ _ _ h
        have hr := hs r hc
        obtain ⟨b, hb, yes⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le hm hr)
        exact ⟨b, by simpa [supp, h] using hp r hc b (sub b hb) yes, hb⟩
    obtain ⟨⟨b, prior⟩, inSupp, hb, priorClear⟩ := exists_branch supp banned sol ov clear
    have done' := List.all_eq_true.mp done _ inSupp
    simp only [Prod.fst, Prod.snd, clear b hb, Bool.false_or] at done'
    obtain ⟨xs, ys, he⟩ := List.mem_iff_append.mp hb
    subst sol
    have perm : (xs ++ b :: ys).Perm (b :: (xs ++ ys)) := List.perm_middle
    have hs' : meets rules (b :: (xs ++ ys)) := by
      intro r hr
      rw [← perm.countP_eq]
      exact hs r hr
    have lb : (xs ++ ys).length = n := by simp at len ⊢; omega
    have nn := List.nodup_cons.mp (perm.nodup_iff.mp nodup)
    have subs : ∀ c ∈ xs ++ ys, c ∈ xs ++ b :: ys := by
      intro c hc
      exact List.mem_append.mpr ((List.mem_append.mp hc).elim Or.inl (fun hh => Or.inr (List.mem_cons_of_mem _ hh)))
    obtain ⟨canon, hcanon, valid⟩ := ih (advance rules b) (xs ++ ys) (b :: accum)
      (ban prior b) nn.2 (by
        intro c hc
        rw [ban_test, priorClear c (subs c hc)]
        simp only [Bool.false_or, decide_eq_false_iff_not]
        intro e
        exact nn.1 (e ▸ hc))
      lb (fun c hc => sub c (subs c hc)) (advance_support _ _ _ hp)
      (by intro c hc; rw [advance_hit]; exact cp c hc)
      (advance_meets _ _ _ hs') done'
    refine ⟨canon, hcanon.trans ?_, valid⟩
    have pp := List.perm_middle (a := b) (l₁ := xs ++ ys) (l₂ := accum)
    exact (by simpa only [List.append_assoc, List.cons_append] using pp.trans (perm.append_right accum).symm)

end Covering
#print axioms Covering.checkAll_sound
