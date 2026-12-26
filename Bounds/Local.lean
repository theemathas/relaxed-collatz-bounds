import Bounds.Front
import Bounds.Tree

/-! Soundness of the local-alternative certificate. A path is a binary
integer read from the low end, 1 for U and 0 for D, with a final sentinel.
The decoding fuel is only a performance limit. Whatever path gets decoded
must itself pass the checks. -/

namespace Bounds
open RelaxedCollatz

structure PathCode where
  a : ℕ
  b : ℕ
  c : ℕ

def PathCode.up (p : PathCode) : PathCode := ⟨p.a+1,p.b,3^p.a+p.c⟩
def PathCode.down (p : PathCode) : PathCode := ⟨p.a,p.b+1,2*p.c⟩
def PathCode.empty : PathCode := ⟨0,0,0⟩

def decode : ℕ → ℕ → PathCode
  | 0, _ => .empty
  | n+1, w =>
    if w ≤ 1 then .empty
    else
      let p := decode n (w/2)
      if w%2 = 1 then p.up else p.down

def PathCode.Sound (p : PathCode) : Prop :=
  ∀ x y : ℕ, 3^p.a*x + p.c = 2^p.b*y → Runs x p.a p.b y

theorem PathCode.empty_sound : empty.Sound := by
  intro x y h
  simp [empty] at h
  subst y
  exact .nil x

theorem PathCode.up_sound {p : PathCode} (h : p.Sound) : p.up.Sound := by
  intro x y e
  apply Runs.up
  apply h
  simp only [up,pow_succ] at e
  rw [← e]
  ring

theorem PathCode.down_sound {p : PathCode} (h : p.Sound) : p.down.Sound := by
  intro x y e
  simp only [down,pow_succ'] at e
  have hx : x%2 = 0 := by
    rw [Nat.mul_assoc] at e
    have hm : (3^p.a*x)%2 = 0 := by omega
    rw [Nat.mul_mod,three_pow_odd,Nat.one_mul,Nat.mod_mod] at hm
    exact hm
  have hu : 2*(x/2) = x := by omega
  have ep : 3^p.a*(x/2) + p.c = 2^p.b*y := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [Nat.mul_add,Nat.mul_left_comm,hu,← Nat.mul_assoc 2 (2^p.b)]
    exact e
  have r := Runs.down (h _ _ ep)
  rwa [hu] at r

theorem decode_sound (n w : ℕ) : (decode n w).Sound := by
  induction n generalizing w with
  | zero => exact PathCode.empty_sound
  | succ n ih =>
    rw [decode]
    split
    · exact PathCode.empty_sound
    · dsimp only
      split
      · exact PathCode.up_sound (ih _)
      · exact PathCode.down_sound (ih _)

def PathCode.test (p : PathCode) (k u : ℕ) : Bool :=
  p.a + p.b ≤ 200 && p.b == k &&
    1001*3^p.a ≤ 1000*2^p.b && p.c + 3*3^p.a ≤ 3*2^p.b &&
    (3^p.a*u+p.c) % 2^p.b == 0

theorem mod_divides {x k u P Q : ℕ}
    (hx : x % 2^k = u) (h : (P*u+Q) % 2^k = 0) :
    2^k ∣ P*x+Q := by
  apply Nat.dvd_of_mod_eq_zero
  have he : x ≡ u [MOD 2^k] := hx ▸ (Nat.mod_modEq x (2^k)).symm
  exact Eq.trans ((he.mul_left P).add_right Q) h

theorem PathCode.test_sound {p : PathCode} {k x : ℕ}
    (hp : p.Sound) (hc : p.test k (x%2^k) = true) : Short x := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hb,rfl⟩,hr⟩,h⟩,hm⟩ := hc
  obtain ⟨y,he⟩ := mod_divides rfl hm
  have hr' : (1001:ℚ)*3^p.a ≤ 1000*2^p.b := by exact_mod_cast hr
  have h' : (p.c:ℚ) + 3*3^p.a ≤ 3*2^p.b := by exact_mod_cast h
  have he' : (3:ℚ)^p.a*x + p.c = 2^p.b*y := by exact_mod_cast he
  refine ⟨p.a,p.b,y,hp _ _ he,hb,?_,?_,?_⟩
  · rw [ratio,le_div_iff₀ (by positivity)]
    linarith
  · unfold ratio
    field_simp
    linarith [Nat.cast_nonneg (α:=ℚ) p.c]
  · unfold ratio
    field_simp
    linarith

/-- Initial shadow witness and prefix. The upper ratio cap from the
draft is unnecessary since a large ratio makes the next loop cheaper. -/
def shadowTest (k u i J a b : ℕ) (f : Front) : Bool :=
  let e := (J:ℚ)/3^i
  let r := ratio a b
  26 ≤ k && i+(k-26) ≤ 200 && 1 ≤ e && e ≤ 5/2 && 1 ≤ ratio i (k-26) &&
  (3^i*u+J)%2^k == 0 && i+1 ≤ a && b ≤ k &&
  12 ≤ a && 2 ≤ b && a+b ≤ 300 && 151/1000 ≤ r &&
  f.check k u 2 2 r (e-r) (e-r)

theorem shifted_integer {x i J k a b : ℕ}
    (hd : 2^k ∣ 3^i*x+J) (ha : i+1 ≤ a) (hb : b ≤ k) :
    ∃ w : ℕ, w%3 = 0 ∧ (x:ℚ) + (J:ℚ)/3^i = ratio a b * w := by
  obtain ⟨t,ht⟩ := hd
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨3^(1+v)*2^u*t,Nat.mod_eq_zero_of_dvd ?_,?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) _
  · have ht' : (3:ℚ)^i*x+J = 2^(b+u)*t := by exact_mod_cast ht
    rw [pow_add] at ht'
    unfold ratio
    push_cast
    simp only [pow_add]
    field_simp
    linarith

theorem shadowTest_sound {x k i J a b : ℕ} {f : Front}
    (hc : shadowTest k (x%2^k) i J a b f = true) :
    Shadow x i (k-26) (J/3^i) ∧ (50000 ≤ x → Ready x 300 (J/3^i)) := by
  simp only [shadowTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk,hc⟩,hl⟩,hh⟩,hr⟩,hm⟩,ha⟩,hb⟩,ha'⟩,hb'⟩,hn⟩,hs⟩,hf⟩ := hc
  have hd := mod_divides (x:=x) rfl hm
  constructor
  · obtain ⟨t,ht⟩ := hd
    refine ⟨hc,hl,hh,hr,t,?_⟩
    have ht' : (3:ℚ)^i*x+J = 2^k*t := by exact_mod_cast ht
    unfold ratio
    field_simp
    rw [← pow_add,Nat.sub_add_cancel hk]
    linarith
  · intro hx
    obtain ⟨w,hw,he⟩ := shifted_integer hd ha hb
    have hfront := Front.check_sound hf le_rfl le_rfl le_rfl
    obtain ⟨y,p,hy⟩ := Accept.shift (x:=x) (A:=2) (B:=2) (m:=1)
      (a:=a) (b:=b) (k:=k) (by omega) hb' (by omega) rfl (by decide) hw he
        (by simpa using hfront)
    refine ⟨a,b,y,p,hn,ha',hs,?_⟩
    rwa [← hy,Nat.cast_add,Nat.cast_one] at he

def leafTest (k u : ℕ) : List ℕ → Bool
  | [a,w] =>
    let p := decode 200 w
    p.a == a && p.test k u
  | [i,J,a,b,p,q,c] => shadowTest k u i J a b ⟨p,q,c⟩
  | _ => false

theorem leafTest_sound {k x : ℕ} {data : List ℕ}
    (h : leafTest k (x%2^k) data = true) :
    Short x ∨ ∃ j h e, Shadow x j h e ∧ (50000 ≤ x → Ready x 300 e) := by
  unfold leafTest at h
  split at h
  next a w =>
    exact .inl (PathCode.test_sound (decode_sound 200 w) (Bool.and_eq_true_iff.mp h).2)
  next i J a b p q c =>
    exact .inr ⟨_,_,_,shadowTest_sound h⟩
  · contradiction

def localOK (xs : List (ℕ × List ℕ)) : Bool :=
  (tree leafTest 116 0 0 xs).isSome

theorem local_of_check {xs : List (ℕ × List ℕ)} (h : localOK xs = true) : LocalRule := by
  intro x
  unfold localOK at h
  obtain ⟨ys,hy⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨k,a,ht⟩ := tree_sound hy (show x % 2^0 = 0 by exact Nat.mod_one _)
  exact leafTest_sound ht

/-- Lookup and parsing are outside the trusted calculation. The soundness
proof above applies to every list, including malformed input. -/
def parseLocal (s : String) : List (ℕ × List ℕ) :=
  (s.splitOn "\n").filterMap fun line =>
    match Certificate.numbers line with
    | k::xs => some (k,xs)
    | [] => none

end Bounds
