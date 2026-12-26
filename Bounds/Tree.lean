import Bounds.Rules

/-! Validate a dyadic covering in depth-first order. Each leaf supplies
its depth and its data. Internal nodes are implicit. -/

namespace Bounds

def tree {α : Type} (test : ℕ → ℕ → α → Bool) :
    ℕ → ℕ → ℕ → List (ℕ × α) → Option (List (ℕ × α))
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | n+1, k, u, (b,a)::xs =>
    if b = k then
      if test k u a then some xs else none
    else
      (tree test n (k+1) u ((b,a)::xs)).bind fun ys =>
        tree test n (k+1) (u+2^k) ys

theorem mod_lift {x u k : ℕ} (h : x % 2^k = u) :
    x % 2^(k+1) = u ∨ x % 2^(k+1) = u+2^k := by
  let r := x % 2^(k+1)
  have ht : r % 2^k = u :=
    (Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ k))).trans h
  have hd : r/2^k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have he := Nat.mod_add_div r (2^k)
  rw [ht] at he
  change r = u ∨ r = u+2^k
  rcases (show ∀ d : ℕ, d < 2 → d = 0 ∨ d = 1 by omega) _ hd with h0 | h1
  · rw [h0,Nat.mul_zero,Nat.add_zero] at he
    exact .inl he.symm
  · rw [h1,Nat.mul_one] at he
    exact .inr he.symm

theorem tree_sound {α : Type} {test : ℕ → ℕ → α → Bool}
    {x n k u : ℕ} {xs ys : List (ℕ × α)}
    (h : tree test n k u xs = some ys) (hx : x % 2^k = u) :
    ∃ b a, test b (x % 2^b) a = true := by
  induction n generalizing k u xs ys with
  | zero => simp [tree] at h
  | succ n ih =>
    cases xs with
    | nil => simp [tree] at h
    | cons hd xs =>
      rcases hd with ⟨b,a⟩
      rw [tree] at h
      split at h
      · split at h
        next ht => exact ⟨k,a,hx.symm ▸ ht⟩
        · contradiction
      · cases he : tree test n (k+1) u ((b,a)::xs) with
        | none => simp [he] at h
        | some zs =>
          rw [he] at h
          rcases mod_lift hx with hl|hr
          · exact ih he hl
          · exact ih (xs:=zs) h hr

end Bounds
