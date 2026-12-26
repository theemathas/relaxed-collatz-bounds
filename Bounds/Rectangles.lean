import Bounds.Chain

namespace Bounds

structure Rectangle where
  rows : Array Witness
  intervals : List (ℚ × List ℕ)

def rectTest (k u : ℕ) (leaf : Rectangle) : Bool :=
  leaf.rows.all (Witness.valid k u) &&
    slabs (leaf.rows.map Witness.region) 1 leaf.intervals

def replaceOK (xs : List (ℕ × Rectangle)) : Bool :=
  (tree rectTest 16 2 3 xs).isSome

theorem rectTest_sound {k u : ℕ} {leaf : Rectangle}
    (hc : rectTest k u leaf = true)
    {t d : ℚ} (ht : 1 ≤ t) (ht' : t ≤ 2) (hd : 1 ≤ d) (hd' : d ≤ 8) :
    Choice k u t d := by
  obtain ⟨hrows,hslabs⟩ := Bool.and_eq_true_iff.mp hc
  refine slabs_sound ?_ hslabs ht ht' hd hd'
  intro r hr
  obtain ⟨w,hw,rfl⟩ := Array.mem_map.mp hr
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hw
  exact Witness.sound (Array.all_eq_true.mp hrows i hi)

/-- The pointwise criterion holds throughout the rectangle at every
residue congruent to three modulo four. -/
def ChoiceRule : Prop :=
  ∀ x : ℕ, x%4 = 3 → ∀ t d : ℚ, 1 ≤ t → t ≤ 2 → 1 ≤ d → d ≤ 8 →
    ∃ k, Choice k (x%2^k) t d

theorem choices_of_check {xs : List (ℕ × Rectangle)} (hc : replaceOK xs = true) :
    ChoiceRule := by
  intro x hx4 t d ht ht' hd hd'
  unfold replaceOK at hc
  obtain ⟨ys,hy⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨k,a,ha⟩ := tree_sound hy (show x%2^2 = 3 from hx4)
  exact ⟨k,rectTest_sound ha ht ht' hd hd'⟩

theorem ChoiceRule.replace (rule : ChoiceRule) : ReplaceRule := by
  intro x i h w d hx hx4 hi ht ht' hd hd' he
  obtain ⟨_,ch⟩ := rule x hx4 _ d ht ht' hd hd'
  exact Choice.sound hx hi ht hd' he ch

theorem replace_of_check {xs : List (ℕ × Rectangle)} (hc : replaceOK xs = true) :
    ReplaceRule := (choices_of_check hc).replace

open RelaxedCollatz.Certificate (numbers)

def parseWitness (s : String) : Option Witness :=
  match numbers s with
  | [a,b,m,p,q,c,l,h,i,j,e,v] => some ⟨a,b,m,⟨p,q,c⟩,l,h,i,j,e,v⟩
  | _ => none

def parseInterval (s : String) : Option (ℚ × List ℕ) :=
  match numbers s with
  | t::is => some (t/65536,is)
  | [] => none

/-- One line per residue. Witness indices are zero-based. Any parser
result must still pass the full Boolean check. -/
def parseRects (s : String) : List (ℕ × Rectangle) :=
  (s.splitOn "\n").filterMap fun line => do
    let [depth,rows,intervals] := line.splitOn "|" | none
    let k ← depth.toNat?
    let ws := (rows.splitOn ";").filterMap parseWitness
    let ss := (intervals.splitOn ";").filterMap parseInterval
    return (k,⟨ws.toArray,ss⟩)

end Bounds
