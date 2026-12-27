import RPay
namespace Audit42
open R42 R42.L
noncomputable section
set_option maxHeartbeats 5000000

-- Coordinates after translation and rescaling by 10^8. Move only site 19 down by one.
def X1 (i : Nat) := 10^8 * dig X i
def Y1 (i : Nat) := 10^8 * dig Y i - (if i = 19 then 1 else 0)
def P (i : V) : Pt := (X1 i,Y1 i)
def pos1 (a b c : Nat) := X1 b * Y1 c + X1 c * Y1 a + X1 a * Y1 b
def sq (a b : Nat) := gap (X1 a) (X1 b)^2 + gap (Y1 a) (Y1 b)^2
def A (i : Nat) : Nat :=
  if i = 0 then 89103890613270328772399857331664126546 else
  if i = 19 then 297704830016561755379419893423818466534 else
  if i = 9 then 323421643434500991684484774494795987474 else
  if i = 21 then 402796485920872246891159718859935453335 else 0
def upper : Nat := 278679919495128387076300033500479103348
def r : ℝ := 14453731960688094917 / 10^19

set_option maxHeartbeats 80000000 in
theorem signs : (pairs fun a b => every (fun k =>
    decide ((pos X Y a b k < pos X Y a k b ↔ pos1 a b k < pos1 a k b) ∧
      (pos X Y a k b < pos X Y a b k ↔ pos1 a k b < pos1 a b k))) 42) = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
theorem lengths : (pairs fun i j => decide (
    (100 * W i j)^2 ≤ sq i j ∧ sq i j < (100 * (W i j + 1))^2 ∧
    (leg i j → (gap (A i) (A j))^2 ≤ 10^40 * sq i j))) = true := by
  decide +kernel

theorem area1 (a b c : V) :
    orient (P a) (P b) (P c) = (pos1 a b c : ℝ) - pos1 a c b := by
  unfold orient P pos1; dsimp; push_cast; ring

theorem sign {a b : V} (h : a < b) (k : V) :
    (orient (Z a) (Z b) (Z k) < 0 ↔ orient (P a) (P b) (P k) < 0) ∧
    (0 < orient (Z a) (Z b) (Z k) ↔ 0 < orient (P a) (P b) (P k)) := by
  have g := of_decide_eq_true (every_ok (pair_ok signs h) k.isLt)
  rw [area,area1,sub_neg,sub_neg,sub_pos,sub_pos]
  exact_mod_cast g

theorem cross {a b i j : V} (ab : a < b) (ij : i < j)
    (h : Strict (Z a) (Z b) (Z i) (Z j)) : Strict (P a) (P b) (P i) (P j) := by
  simp only [Strict,mul_neg_iff,(sign ab i).1,(sign ab i).2,(sign ab j).1,(sign ab j).2,
    (sign ij a).1,(sign ij a).2,(sign ij b).1,(sign ij b).2] at h
  simpa only [Strict,mul_neg_iff] using h

theorem square (a b : V) : (sq a b : ℝ) = dst (P a) (P b)^2 := by
  rw [dst_sq]; unfold sq P; dsimp; push_cast; rw [gap_sq,gap_sq]

theorem bounds {i j : V} (h : i < j) :
    0 < dst (P i) (P j) ∧ 100 * (W i j : ℝ) ≤ dst (P i) (P j) ∧
    dst (P i) (P j) < 100 * ((W i j:ℝ)+1) ∧
    (leg i j → |(A i:ℝ) - A j| ≤ 10^20 * dst (P i) (P j)) := by
  have g := of_decide_eq_true (pair_ok lengths h)
  have a : (100 * (W i j : ℝ))^2 ≤ (sq i j:ℝ) := by exact_mod_cast g.1
  have b : (sq i j:ℝ) < (100*((W i j:ℝ)+1))^2 := by exact_mod_cast g.2.1
  rw [square] at a b
  have w : 0 < (W i j:ℝ) := by
    have x := of_decide_eq_true (pair_ok size_ok h)
    exact_mod_cast x.1
  have d := dst_nn (P i) (P j)
  refine ⟨by nlinarith,by nlinarith,by nlinarith,?_⟩
  intro l
  have e : (gap (A i) (A j):ℝ)^2 ≤ 10^40 * (sq i j:ℝ) := by exact_mod_cast g.2.2 l
  rw [gap_sq,square] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← pow_mul]; exact e

theorem simple : Simple P := by
  have inj : ∀ i j : V, i < j → P i ≠ P j := by
    intro i j ij eq
    have m := (bounds ij).1
    rw [eq] at m
    simp [dst] at m
  have nz : ∀ i j k : V, i < j → i ≠ k → j ≠ k → orient (P i) (P j) (P k) ≠ 0 := by
    intro i j k ij ik jk
    rcases lt_or_gt_of_ne (simpleZ.2 i j k ij.ne ik jk) with m|m
    · exact ((sign ij k).1.mp m).ne
    exact ((sign ij k).2.mp m).ne'
  constructor
  · intro i j eq
    rcases lt_trichotomy i j with m|m|m
    · exact (inj i j m eq).elim
    · exact m
    exact (inj j i m eq.symm).elim
  intro i j k ij ik jk
  rcases lt_or_gt_of_ne ij with m|m
  · exact nz i j k m ik jk
  rw [show orient (P i) (P j) (P k) = -orient (P j) (P i) (P k) by unfold orient; ring]
  exact neg_ne_zero.mpr (nz j i k m jk ik)

theorem special :
    r * dst (P 2) (P 21) < 100 * ((C:ℝ)+4) ∧
    10^20 * (r * dst (P 2) (P 21)) < (A 21:ℝ) - A 2 := by
  have c : 10^40 * sq 2 21 < upper ^ 2 := by decide +kernel
  have e : 10^40 * (sq (2:V) (21:V):ℝ) < (upper:ℝ)^2 := by exact_mod_cast c
  rw [square] at e
  have v : 10^20 * dst (P 2) (P 21) < (upper:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,← pow_mul]; exact e
  norm_num [upper] at v
  constructor <;> norm_num [A,C,r] <;> linarith only [v]
end
end Audit42

