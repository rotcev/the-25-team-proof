import Lean
namespace Covering

def contains (b t : Nat) : Bool := b &&& t == t

def weight (n : Nat) : Nat :=
  ((List.range 14).filter (fun i => n.testBit i)).length

def masks (k : Nat) : List Nat :=
  (List.range 16384).filter (fun n => weight n == k)

def triples := masks 3
def teams := masks 6

def Legal (blocks : List Nat) : Prop :=
  ∀ b ∈ blocks, b < 16384 ∧ weight b = 6

def Covers (blocks : List Nat) : Prop :=
  ∀ t ∈ triples, ∃ b ∈ blocks, contains b t = true

def witnessCheck (blocks : List Nat) : Bool :=
  blocks.all (fun b => b < 16384 && weight b == 6) &&
  triples.all (fun t => blocks.any (fun b => contains b t))

theorem witnessCheck_sound (blocks : List Nat) (h : witnessCheck blocks = true) :
    Legal blocks ∧ Covers blocks := by
  simp only [witnessCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  exact h

def witness : List Nat := [63, 207, 783, 3087, 12303, 1365, 2645, 12437, 12389, 1445, 2725, 14597, 13829, 4338, 9010, 11314, 9154, 11458, 7938, 9560, 6552, 5784, 6504, 5736, 10920]

theorem twenty_five_suffice :
    ∃ blocks : List Nat, blocks.length = 25 ∧ Legal blocks ∧ Covers blocks := by
  refine ⟨witness, by decide, witnessCheck_sound _ ?_⟩
  native_decide

theorem triples_count : triples.length = 364 := by native_decide

end Covering
#print axioms Covering.twenty_five_suffice

namespace Covering

structure Rule where
  key : Nat
  left : Nat
  support : List Nat
  degree : Bool

def meets (rules : List Rule) (sol : List Nat) : Prop :=
  ∀ r ∈ rules, r.left ≤ sol.countP (fun b => contains b r.key)

def supports (rules : List Rule) (pool : List Nat) : Prop :=
  ∀ r ∈ rules, ∀ b ∈ pool, contains b r.key = true → b ∈ r.support

def tally (kind : Bool) (rules : List Rule) : Nat :=
  (rules.map (fun r => if r.degree == kind then r.left else 0)).sum

def hit (kind : Bool) (rules : List Rule) (b : Nat) : Nat :=
  rules.countP (fun r => r.degree == kind && contains b r.key)

def focus (p : Nat) (rules : List Rule) : List Rule :=
  rules.filter (fun r => !r.degree && contains r.key p)

def needs (p : Nat) (rules : List Rule) : Nat :=
  let d := rules.find? (fun r => r.degree && r.key == p)
  let t := tally false (focus p rules)
  max (d.map (·.left) |>.getD 0) ((t+9)/10)

def advance (rules : List Rule) (b : Nat) : List Rule :=
  rules.map (fun r => {r with left := r.left - (if contains b r.key then 1 else 0)})

def ban (n b : Nat) : Nat := n ||| (2^b)

theorem ban_test (n b c : Nat) : (ban n b).testBit c = (n.testBit c || decide (b = c)) := by
  simp [ban, Nat.testBit_two_pow]

def branches (previous : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | b :: rest => (b, previous) :: branches (ban previous b) rest

theorem exists_branch (support : List Nat) (previous : Nat) (sol : List Nat)
    (overlap : ∃ b ∈ support, b ∈ sol)
    (h : ∀ b ∈ sol, previous.testBit b = false) :
    ∃ choice ∈ branches previous support, choice.1 ∈ sol ∧
      ∀ c ∈ sol, choice.2.testBit c = false := by
  induction support generalizing previous with
  | nil => simp at overlap
  | cons b rest ih =>
    by_cases hb : b ∈ sol
    · exact ⟨(b, previous), by simp [branches], hb, h⟩
    · obtain ⟨c, hc, hc'⟩ := overlap
      have hm : c ∈ rest := by
        rcases List.mem_cons.mp hc with e|hm
        · exact False.elim (hb (e ▸ hc'))
        · exact hm
      obtain ⟨a, ha, ha', na⟩ := ih (ban previous b) ⟨c, hm, hc'⟩ (by
        intro c hc
        rw [ban_test, h c hc]
        simp only [Bool.false_or, decide_eq_false_iff_not]
        intro e
        exact hb (e ▸ hc))
      exact ⟨a, by simp [branches, ha], ha', na⟩

def pick (banned : Nat) (rules : List Rule) : Option Rule :=
  (rules.filter (fun r => r.left > 0)).foldl (fun acc r =>
    match acc with
    | none => some r
    | some s => if (r.support.countP (fun b => !banned.testBit b)) <
                    (s.support.countP (fun b => !banned.testBit b)) then some r else some s) none

theorem pick_valid (banned : Nat) (rules : List Rule) (r : Rule)
    (h : pick banned rules = some r) : r ∈ rules ∧ r.left > 0 := by
  have aux (xs : List Rule) (acc : Option Rule) :
    (xs.foldl (fun acc r => match acc with
    | none => some r
    | some s => if (r.support.countP (fun b => !banned.testBit b)) <
                    (s.support.countP (fun b => !banned.testBit b)) then some r else some s) acc) = some r →
      r ∈ xs ∨ acc = some r := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      intro hx
      simp only [List.foldl_cons] at hx
      rcases ih _ hx with h₁|h₂
      · exact Or.inl (by simp [h₁])
      · cases acc with
        | none =>
          simp at h₂
          exact Or.inl (by simp [h₂])
        | some t =>
          simp only at h₂
          split at h₂
          · exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj h₂).symm))
          · exact Or.inr h₂
  rcases aux _ none h with hp | hh
  · simpa using List.mem_filter.mp hp
  · contradiction

def search (pts : List Nat) (banned : Nat) (fuel : Nat) (rules : List Rule) : Bool :=
  if tally true rules > 6 * fuel || tally false rules > 20 * fuel ||
     rules.any (fun r => r.left > fuel) || (pts.map (fun p => needs p rules)).sum > 6 * fuel then false
  else match pick banned rules with
    | none => true
    | some r => match fuel with
      | 0 => false
      | n+1 => (branches banned r.support).any (fun (b, prior) => !(banned.testBit b) && search pts (ban prior b) n (advance rules b))

theorem tally_step (kind : Bool) (rules : List Rule) (b : Nat) :
    tally kind rules ≤ tally kind (advance rules b) + hit kind rules b := by
  induction rules with
  | nil => simp [tally, advance, hit]
  | cons r rs ih =>
    by_cases h₁ : r.degree = kind <;> cases h₂ : contains b r.key <;>
      simp [tally, advance, hit, h₁, h₂, List.countP_cons] at ih ⊢ <;> omega

theorem advance_hit (kind : Bool) (rules : List Rule) (b c : Nat) :
    hit kind (advance rules b) c = hit kind rules c := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    simp [hit, advance, List.countP_cons] at ih ⊢
    omega

theorem advance_support (rules : List Rule) (pool : List Nat) (b : Nat)
    (h : supports rules pool) : supports (advance rules b) pool := by
  intro r hr c hc hh
  obtain ⟨r', h', rfl⟩ := List.mem_map.mp hr
  exact h r' h' c hc hh

theorem advance_meets (rules : List Rule) (sol : List Nat) (b : Nat)
    (h : meets rules (b :: sol)) : meets (advance rules b) sol := by
  intro r hr
  obtain ⟨r', h', rfl⟩ := List.mem_map.mp hr
  have hp := h r' h'
  simp only [List.countP_cons] at hp
  change r'.left - (if contains b r'.key then 1 else 0) ≤ sol.countP (fun c => contains c r'.key)
  omega

theorem tally_bound (kind : Bool) (cap : Nat) (sol : List Nat) (rules : List Rule)
    (h : meets rules sol) (u : ∀ b ∈ sol, hit kind rules b ≤ cap) :
    tally kind rules ≤ cap * sol.length := by
  induction sol generalizing rules with
  | nil =>
    have hz : ∀ r ∈ rules, r.left = 0 := by
      intro r hr
      have := h r hr
      simpa using this
    simp only [tally, List.length_nil, Nat.mul_zero]
    have z (rs : List Rule) (hh : ∀ r ∈ rs, r.left = 0) :
        (rs.map (fun r => if r.degree == kind then r.left else 0)).sum = 0 := by
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, hh r (by simp), ite_self, Nat.zero_add]
        exact ih (fun s hs => hh s (by simp [hs]))
    rw [z rules hz]
    exact Nat.le_refl 0
  | cons b bs ih =>
    have t := tally_step kind rules b
    have p := ih _ (advance_meets _ _ _ h) (by
      intro c hc
      rw [advance_hit]
      exact u c (by simp [hc]))
    have v := u b (by simp)
    simp only [List.length_cons, Nat.mul_succ]
    omega

theorem contains_trans {b t p : Nat} (h : contains b t = true)
    (hp : contains t p = true) : contains b p = true := by
  simp only [contains, beq_iff_eq] at h hp ⊢
  calc b &&& p = b &&& (t &&& p) := by rw [hp]
    _ = _ := by rw [← Nat.and_assoc, h, hp]

theorem needs_bound (p : Nat) (rules : List Rule) (sol : List Nat)
    (h : meets rules sol)
    (c : ∀ b ∈ sol, hit false (focus p rules) b ≤ 10) :
    needs p rules ≤ sol.countP (fun b => contains b p) := by
  have hf : meets (focus p rules) (sol.filter (fun b => contains b p)) := by
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := List.mem_filter.mp hr
    have hp : contains r.key p = true := (Bool.and_eq_true_iff.mp hr₂).2
    rw [List.countP_filter]
    have eq : (fun b => contains b r.key && contains b p) = (fun b => contains b r.key) := by
      funext b
      cases h : contains b r.key
      · simp [h]
      · simp [h, contains_trans h hp]
    rw [eq]
    exact h r hr₁
  have hb := tally_bound false 10 (sol.filter (fun b => contains b p)) (focus p rules)
    hf (fun b hb => c b (List.mem_filter.mp hb).1)
  rw [← List.countP_eq_length_filter] at hb
  have hi : (tally false (focus p rules) + 9)/10 ≤ sol.countP (fun b => contains b p) := by omega
  unfold needs
  apply Nat.max_le.mpr
  refine ⟨?_, hi⟩
  cases hn : rules.find? (fun r => r.degree && r.key == p) with
  | none => simp
  | some r =>
    have hm := List.mem_of_find?_eq_some hn
    have hk := List.find?_some hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    have hh := h r hm
    simpa [hk.2] using hh

theorem summed_bounds (pts sol : List Nat) (rules : List Rule)
    (h : meets rules sol)
    (c : ∀ p ∈ pts, ∀ b ∈ sol, hit false (focus p rules) b ≤ 10)
    (hc : ∀ b ∈ sol, pts.countP (contains b) ≤ 6) :
    (pts.map (fun p => needs p rules)).sum ≤ 6 * sol.length := by
  have aux (pts : List Nat) (cf : ∀ p ∈ pts, ∀ b ∈ sol, hit false (focus p rules) b ≤ 10) :
    (pts.map (fun p => needs p rules)).sum ≤ (pts.map (fun p => sol.countP (fun b => contains b p))).sum := by
    induction pts with
    | nil => simp
    | cons p pts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (needs_bound p rules sol h (cf p (by simp)))
        (ih (fun p hp => cf p (by simp [hp])))
  have sumEq (sol : List Nat) :
      (pts.map (fun p => sol.countP (fun b => contains b p))).sum =
      (sol.map (fun b => pts.countP (contains b))).sum := by
    induction sol with
    | nil =>
      clear h c hc
      induction pts <;> simp_all
    | cons b bs ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      clear ih hc c h
      induction pts with
      | nil => simp
      | cons p pts ih =>
        simp only [List.map_cons, List.sum_cons] at ⊢
        rw [List.countP_cons (a := b), List.countP_cons (a := p)]
        omega
  have final (sol : List Nat) (hf : ∀ b ∈ sol, pts.countP (contains b) ≤ 6) :
      (sol.map (fun b => pts.countP (contains b))).sum ≤ 6 * sol.length := by
    induction sol with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have ht := ih (fun x hx => hf x (by simp [hx]))
      have hh := hf b (by simp)
      omega
  exact Nat.le_trans (aux pts c) (sumEq sol ▸ final sol hc)

theorem focus_adv (p : Nat) (rules : List Rule) (b c : Nat) :
    hit false (focus p (advance rules b)) c = hit false (focus p rules) c := by
  simp [focus, advance, hit, List.countP_filter, List.countP_map, Function.comp_def]

theorem search_complete (pts : List Nat) (fuel : Nat) (rules : List Rule) (pool sol : List Nat) (banned : Nat)
    (nodup : sol.Nodup) (clear : ∀ b ∈ sol, banned.testBit b = false) (len : sol.length ≤ fuel)
    (sub : ∀ b ∈ sol, b ∈ pool) (hp : supports rules pool)
    (cp : ∀ b ∈ pool, hit true rules b ≤ 6 ∧ hit false rules b ≤ 20)
    (ptsCap : ∀ b ∈ pool, pts.countP (contains b) ≤ 6)
    (focusCap : ∀ p ∈ pts, ∀ b ∈ pool, hit false (focus p rules) b ≤ 10)
    (hs : meets rules sol) : search pts banned fuel rules = true := by
  have prune (fuel : Nat) (rules : List Rule) (sol : List Nat)
      (len : sol.length ≤ fuel)
      (sub : ∀ b ∈ sol, b ∈ pool)
      (cp : ∀ b ∈ pool, hit true rules b ≤ 6 ∧ hit false rules b ≤ 20)
      (hs : meets rules sol) :
      (¬ tally true rules > 6 * fuel) ∧ (¬ tally false rules > 20 * fuel) ∧
      rules.any (fun r => r.left > fuel) = false := by
    have p₁ := tally_bound true 6 sol rules hs (fun b hb => (cp b (sub b hb)).1)
    have p₂ := tally_bound false 20 sol rules hs (fun b hb => (cp b (sub b hb)).2)
    have h₁ : ¬tally true rules > 6 * fuel := by omega
    have h₂ : ¬tally false rules > 20 * fuel := by omega
    have h₃ : rules.any (fun r => r.left > fuel) = false := by
      cases h : rules.any (fun r => r.left > fuel) with
      | false => rfl
      | true =>
        obtain ⟨r, hr, hv⟩ := List.any_eq_true.mp h
        have h := hs r hr
        have hl := List.countP_le_length (p := fun b => contains b r.key) (l := sol)
        simp at hv
        omega
    exact ⟨h₁, h₂, h₃⟩
  induction fuel generalizing rules sol banned with
  | zero =>
    have h₄ : ¬ (pts.map (fun p => needs p rules)).sum > 6 * 0 := by
      have := summed_bounds pts sol rules hs (fun p hp b hb => focusCap p hp b (sub b hb)) (fun b hb => ptsCap b (sub b hb))
      omega
    obtain ⟨h₁, h₂, h₃⟩ := prune 0 rules sol len sub cp hs
    rw [search]
    simp only [decide_eq_false h₁, decide_eq_false h₂, h₃, decide_eq_false h₄, Bool.false_or, Bool.false_eq_true, if_false]
    cases h : pick banned rules with
    | none => simp [h]
    | some r =>
      obtain ⟨hc, hm⟩ := pick_valid _ _ _ h
      have hr := hs r hc
      have hl := List.countP_le_length (p := fun b => contains b r.key) (l := sol)
      simp at hm
      omega
  | succ n ih =>
    have h₄ : ¬ (pts.map (fun p => needs p rules)).sum > 6 * (n+1) := by
      have := summed_bounds pts sol rules hs (fun p hp b hb => focusCap p hp b (sub b hb)) (fun b hb => ptsCap b (sub b hb))
      omega
    obtain ⟨h₁, h₂, h₃⟩ := prune (n+1) rules sol len sub cp hs
    rw [search]
    simp only [decide_eq_false h₁, decide_eq_false h₂, h₃, decide_eq_false h₄, Bool.false_or, Bool.false_eq_true, if_false]
    cases h : pick banned rules with
    | none => simp [h]
    | some r =>
      obtain ⟨hc, hm⟩ := pick_valid _ _ _ h
      have hr := hs r hc
      simp at hm
      have ex : sol.any (fun b => contains b r.key) = true := by
        apply List.any_eq_true.mpr
        apply List.countP_pos_iff.mp
        omega
      have ov : ∃ b ∈ r.support, b ∈ sol := by
        obtain ⟨b, hb, yes⟩ := List.any_eq_true.mp ex
        exact ⟨b, hp r hc b (sub b hb) yes, hb⟩
      obtain ⟨⟨b, previous⟩, inSupp, hb, priorClear⟩ := exists_branch _ _ _ ov clear
      obtain ⟨xs, ys, rfl⟩ := List.mem_iff_append.mp hb
      have perm : (xs ++ b :: ys).Perm (b :: (xs ++ ys)) := List.perm_middle
      have hs' : meets rules (b :: (xs ++ ys)) := by
        intro s hsr
        rw [← perm.countP_eq]
        exact hs s hsr
      have lb : (xs ++ ys).length ≤ n := by simpa using Nat.le_of_succ_le_succ (show _ + 1 ≤ n + 1 by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using len)
      have nn := List.nodup_cons.mp (perm.nodup_iff.mp nodup)
      have subs : ∀ c ∈ xs ++ ys, c ∈ xs ++ b :: ys := by
        intro c hcc
        exact List.mem_append.mpr ((List.mem_append.mp hcc).elim Or.inl (fun hh => Or.inr (List.mem_cons_of_mem _ hh)))
      have nx := ih (advance rules b) (xs ++ ys) (ban previous b) nn.2
        (by intro c hcc
            rw [ban_test, priorClear c (subs c hcc)]
            simp only [Bool.false_or, decide_eq_false_iff_not]
            intro e
            exact nn.1 (e ▸ hcc))
        lb (fun c hcc => sub c (subs c hcc))
        (advance_support _ _ _ hp)
        (by intro c hcc; simp only [advance_hit]; exact cp c hcc)
        (by intro p hp b hb; rw [focus_adv]; exact focusCap p hp b hb)
        (advance_meets _ _ _ hs')
      simp only [h, List.any_eq_true]
      exact ⟨(b, previous), inSupp, by simp [clear b hb, nx]⟩

end Covering

namespace Covering

def degree (b : List Nat) (p : Nat) : Nat :=
  b.countP (fun m => contains m p)

def points := (List.range 14).map (fun i => 2^i)

def teamPool (anchor : Nat) := teams.filter (fun b => b &&& anchor == 0)

def tripleRules (pool fixed : List Nat) : List Rule :=
  (triples.filter (fun t => !(fixed.any (fun b => contains b t)))).map
    (fun t => ⟨t, 1, pool.filter (fun b => contains b t), false⟩)

def pointRules (pool fixed : List Nat) : List Rule :=
  (points.filter (fun p => degree fixed p < 10)).map
    (fun p => ⟨p, 10 - degree fixed p, pool.filter (fun b => contains b p), true⟩)

def tailRules (anchor : Nat) (fixed : List Nat) : List Rule :=
  tripleRules (teamPool anchor) fixed ++ pointRules (teamPool anchor) fixed

theorem tail_support (anchor : Nat) (fixed : List Nat) :
    supports (tailRules anchor fixed) (teamPool anchor) := by
  intro r hr b hb hh
  rcases List.mem_append.mp hr with hl | hl
  · unfold tripleRules at hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    simp only at hh ⊢
    apply List.mem_filter.mpr
    exact ⟨hb, hh⟩
  · unfold pointRules at hl
    obtain ⟨p, ht, rfl⟩ := List.mem_map.mp hl
    simp only at hh ⊢
    apply List.mem_filter.mpr
    exact ⟨hb, hh⟩

def fullHit (kind : Bool) (b : Nat) : Nat :=
  (if kind then points else triples).countP (contains b)

theorem hit_tail (kind : Bool) (anchor : Nat) (fixed : List Nat) (b : Nat) :
    hit kind (tailRules anchor fixed) b ≤ fullHit kind b := by
  have aux (l : List Nat) (q : Nat → Bool) :
      (List.filter q l).countP (contains b) ≤ l.countP (contains b) := by
    rw [List.countP_filter]
    induction l with
    | nil => simp
    | cons a l ih =>
      cases he : contains b a <;> cases hf : q a <;> simp [List.countP_cons, he, hf] <;> omega
  cases kind <;> simp [hit, tailRules, tripleRules, pointRules, fullHit,
    List.countP_append, List.countP_map, Function.comp_def, aux]

theorem full_capacity :
    teams.all (fun b => fullHit true b ≤ 6 && fullHit false b ≤ 20) = true := by
  native_decide

theorem tail_meets (anchor : Nat) (fixed extra : List Nat)
    (hc : Covers (fixed ++ extra))
    (hd : ∀ p ∈ points, 10 ≤ degree (fixed ++ extra) p) :
    meets (tailRules anchor fixed) extra := by
  intro r hr
  rcases List.mem_append.mp hr with hl | hl
  · unfold tripleRules at hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    obtain ⟨htri, hf⟩ := List.mem_filter.mp ht
    obtain ⟨b, hb, hbt⟩ := hc t htri
    change 0 < extra.countP (fun b => contains b t)
    apply List.countP_pos_iff.mpr
    rcases List.mem_append.mp hb with hb | hb
    · have this : fixed.any (fun z => contains z t) = true := List.any_eq_true.mpr ⟨b, hb, hbt⟩
      simp [this] at hf
    · exact ⟨b, hb, hbt⟩
  · unfold pointRules at hl
    obtain ⟨p, ht, rfl⟩ := List.mem_map.mp hl
    have h := hd p (List.mem_filter.mp ht).1
    simp only [degree, List.countP_append] at h
    change 10 - degree fixed p ≤ degree extra p
    unfold degree
    omega

theorem vertex_cap :
    teams.all (fun b => points.all (fun p =>
      triples.countP (fun t => contains t p && contains b t) ≤ 10)) = true := by
  native_decide

theorem tail_focus_cap (anchor p : Nat) (fixed : List Nat) (hp : p ∈ points)
    (b : Nat) (hb : b ∈ teamPool anchor) :
    hit false (focus p (tailRules anchor fixed)) b ≤ 10 := by
  have hcap := List.all_eq_true.mp (List.all_eq_true.mp vertex_cap b (List.mem_filter.mp hb).1) p hp
  simp only [decide_eq_true_eq] at hcap
  have aux (l : List Nat) (q : Nat → Bool) :
      (List.filter q l).countP (fun t => contains t p && contains b t) ≤
      l.countP (fun t => contains t p && contains b t) := by
    rw [List.countP_filter]
    induction l with
    | nil => simp
    | cons a l ih =>
      cases he : contains a p && contains b a <;> cases hf : q a <;> simp [List.countP_cons, he, hf] <;> omega
  have exactEq (xs ys : List Rule)
      (hx : ∀ r ∈ xs, r.degree = false)
      (hy : ∀ r ∈ ys, r.degree = true) :
    hit false (focus p (xs ++ ys)) b =
      xs.countP (fun r => contains r.key p && contains b r.key) := by
    simp only [hit, focus, List.countP_filter, List.countP_append]
    have xEq : xs.countP (fun r => (r.degree == false && contains b r.key) &&
        (!r.degree && contains r.key p)) =
        xs.countP (fun r => contains r.key p && contains b r.key) := by
      apply List.countP_congr
      intro r hr
      simp [hx r hr, Bool.and_comm]
    have yEq : ys.countP (fun r => (r.degree == false && contains b r.key) &&
        (!r.degree && contains r.key p)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro r hr
      simp [hy r hr]
    rw [xEq, yEq, Nat.add_zero]
  apply Nat.le_trans _ hcap
  unfold tailRules
  rw [exactEq _ _ (by intro r hr; unfold tripleRules at hr; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rfl)
                     (by intro r hr; unfold pointRules at hr; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rfl)]
  unfold tripleRules
  rw [List.countP_map]
  exact aux triples (fun t => !(fixed.any (fun z => contains z t)))

def tailCheck (anchor : Nat) (fixed : List Nat) : Bool :=
  fixed.length > 24 || !(search points 0 (24 - fixed.length) (tailRules anchor fixed))

theorem tailCheck_sound (anchor : Nat) (fixed extra : List Nat)
    (h : tailCheck anchor fixed = true)
    (hl : fixed.length + extra.length ≤ 24)
    (hn : extra.Nodup)
    (hp : ∀ b ∈ extra, b ∈ teamPool anchor)
    (hc : Covers (fixed ++ extra))
    (hd : ∀ p ∈ points, 10 ≤ degree (fixed ++ extra) p) : False := by
  have hlen : extra.length ≤ 24 - fixed.length := by omega
  have yes := search_complete points _ _ _ _ 0 hn (by simp) hlen hp (tail_support _ _) (by
    intro b hb
    have hcap := List.all_eq_true.mp full_capacity b (List.mem_filter.mp hb).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    exact ⟨Nat.le_trans (hit_tail _ _ _ _) hcap.1, Nat.le_trans (hit_tail _ _ _ _) hcap.2⟩)
    (fun b hb => (show fullHit true b ≤ 6 from (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp full_capacity b (List.mem_filter.mp hb).1)).1 |> of_decide_eq_true))
    (fun p hp b hb => tail_focus_cap anchor p fixed hp b hb)
    (tail_meets _ _ _ hc hd)
  simp [tailCheck, show ¬fixed.length > 24 by omega, yes] at h

end Covering
#print axioms Covering.search_complete
#print axioms Covering.tailCheck_sound

namespace Covering

theorem batch_sound (batch : List (Nat × List Nat))
    (h : batch.all (fun c => tailCheck c.1 c.2) = true)
    (anchor : Nat) (fixed extra : List Nat) (hc : (anchor, fixed) ∈ batch)
    (hl : fixed.length + extra.length ≤ 24)
    (hn : extra.Nodup)
    (hp : ∀ b ∈ extra, b ∈ teamPool anchor)
    (ht : Covers (fixed ++ extra))
    (hd : ∀ p ∈ points, 10 ≤ degree (fixed ++ extra) p) : False := by
  exact tailCheck_sound anchor fixed extra (List.all_eq_true.mp h _ hc) hl hn hp ht hd

end Covering
