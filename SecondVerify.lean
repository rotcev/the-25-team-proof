import SecondData

namespace Covering

def candidatesSecond (j : Nat) :=
  teams.filter (fun b => contains b (1 ||| (2^j)) && !b.testBit 1)

def hasFullUnion (j a b : Nat) : Bool :=
  ((fixedLinkBase.filter (fun w => w.testBit j)).foldl (· ||| ·) (a ||| b)) == 16383

def secondVerify : Bool :=
  (bitLabels.drop 2).all (fun j =>
    let valid := candidatesSecond j
    valid.all (fun a => valid.all (fun b =>
      if a < b && hasFullUnion j a b then
        secondData.any (fun (j', a', b', mode, f, g) =>
          j == j' && a == a' && b == b' && mode ≤ 2 &&
          labelList f 1 == 1 && labelList f 2 == j &&
          isoCheck (fixedLinkBase ++ [a,b]) (fixedLink mode) f g)
      else true)))

theorem secondChecked : secondVerify = true := by native_decide

theorem second_iso (j a b : Nat) (hj : j ∈ bitLabels.drop 2)
    (ha : a ∈ candidatesSecond j) (hb : b ∈ candidatesSecond j) (hlt : a < b)
    (hf : hasFullUnion j a b = true) :
    ∃ mode ≤ 2, ∃ f g, f 0 = 0 ∧ f 1 = 1 ∧ f 2 = j ∧
      Iso (fixedLinkBase ++ [a,b]) (fixedLink mode) f g := by
  have runtime := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp secondChecked j hj) a ha) b hb
  simp [hlt,hf] at runtime
  obtain ⟨i,aa,bb,mode,f,g, _, hh⟩ := runtime
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,hmode⟩,h₁⟩,h₂⟩,hiso⟩ := hh
  have s := isoCheck_sound _ _ f g hiso
  exact ⟨mode,hmode,_,_,s.f0,h₁,h₂,s⟩

end Covering
#print axioms Covering.second_iso
