import Bounds.ScaleInput
import Bounds.LadderTaoRes

/-! A prescribed word with integral endpoint gives an actual orbit.
Two words with the same number of ups and odd endpoints cannot
describe different stopping times from a common input. -/
namespace Bounds.Resample
open Finset Tao Prefix

def quick (x : ℕ) := if x%2 = 0 then x/2 else (3*x+1)/2

def history (x : ℕ) : ℕ → Word
  | 0 => ∅
  | b+1 => if quick^[b] x % 2 = 0 then history x b else insert b (history x b)

variable {x y b r z N a : ℕ} {w : Word}

theorem history_mono (x : ℕ) : Monotone (history x) := by
  apply monotone_nat_of_le_succ
  intro b
  rw [history]
  split
  · exact le_rfl
  · exact subset_insert ..

theorem rewind (hw : w ∈ words b r)
    (he : 2^b*y = 3^r*x + value w) :
    quick^[b] x = y ∧ history x b = w ∧ ordinary^[b+r] x = y := by
  induction b generalizing r w y with
  | zero =>
    obtain ⟨h,h',_⟩ := mem_words.mp hw
    have : w = ∅ := by simpa using h
    subst w
    simp at h'
    subst r
    simp [value] at he
    exact ⟨he.symm,rfl,he.symm⟩
  | succ b ih =>
    cases r with
    | zero => simp at hw
    | succ r =>
    rw [words_succ,mem_union,mem_image] at hw
    rcases hw with h|⟨v,h,rfl⟩
    · rw [pow_succ,mul_assoc] at he
      obtain ⟨hq,hh,ho⟩ := ih h he
      rw [history,hq,Function.iterate_succ_apply',hq,Nat.succ_add,Function.iterate_succ_apply',ho]
      simp [hh,quick,ordinary]
    rw [value_succ (mem_words.mp h).1,pow_succ,pow_succ] at he
    have hd : 2^b ∣ 3*(3^r*x + value v) := by
      have hz : 2^b ∣ 3*(3^r*x + value v)+2^b := by
        rw [show 3*(3^r*x + value v)+2^b = 2^b*(2*y) by linarith only [he]]
        exact dvd_mul_right ..
      exact (Nat.dvd_add_right (dvd_refl _)).mp (by rw [add_comm]; exact hz)
    obtain ⟨z,hz⟩ := ((show Nat.Coprime 2 3 by decide).pow_left b).dvd_of_dvd_mul_left hd
    have hp : 3*z+1 = 2*y := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^b by positivity)
      linarith only [he,congrArg (fun u => 3*u) hz]
    obtain ⟨hq,hh,ho⟩ := ih h hz.symm
    have hn : z%2 ≠ 0 := by omega
    rw [history,hq,Function.iterate_succ_apply',hq,Nat.succ_add,Nat.add_succ,
      Function.iterate_succ_apply',Function.iterate_succ_apply',ho]
    simp [hn,hh,quick,ordinary,hp]

theorem value_bound (hw : w ∈ words b r) : value w < 2^b*3^r := by
  induction b generalizing w r with
  | zero =>
    have : w = ∅ := by simpa using (mem_words.mp hw).1
    subst w
    simp [value]
  | succ b ih =>
    cases r with
    | zero => simp at hw
    | succ r =>
    rw [words_succ,mem_union,mem_image] at hw
    rcases hw with h|⟨v,h,rfl⟩
    · rw [pow_succ]
      linarith only [ih h]
    rw [value_succ (mem_words.mp h).1,pow_succ,pow_succ]
    have ht : 2^b ≤ 2^b*3^r := Nat.le_mul_of_pos_right _ (by positivity)
    linarith only [ht,ih h]

theorem stop_le {v : Word} (hw : w ∈ words b r) (hv : v ∈ words a r)
    (he : 2^b*y = 3^r*x + value w) (hf : 2^a*z = 3^r*x + value v)
    (hy : y%2 = 1) : a ≤ b := by
  by_contra! h
  obtain ⟨hq,hh,_⟩ := rewind hw he
  have hi := history_mono x (show b+1 ≤ a by omega)
  rw [history,hq,if_neg (by omega),hh,(rewind hv hf).2.1] at hi
  have := card_le_card hi
  rw [card_insert_of_notMem (absent hw),(mem_words.mp hw).2.1,(mem_words.mp hv).2.1] at this
  omega

end Bounds.Resample
