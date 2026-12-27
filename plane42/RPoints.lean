import RGeometry
import RGeneric
namespace R42.L
noncomputable section
set_option maxHeartbeats 2000000
abbrev V := Fin 42
def Z (i : V) : Pt := ((dig X i : ℝ)-15000000000,(dig Y i : ℝ)-15000000000)
theorem area (a b c : V) :
    orient (Z a) (Z b) (Z c) = (pos X Y a b c : ℝ) - pos X Y a c b := by
  unfold Z orient pos; dsimp; push_cast; ring
theorem side_ok (a b c : V) : side X Y a b c = true ↔ 0 < orient (Z a) (Z b) (Z c) := by
  rw [area,sub_pos]; simp [side]
theorem swap (a b c : Pt) : orient a c b = -orient a b c := by unfold orient; ring
theorem clash_ok {a b i j : V} (h : clash X Y a b i j = true) : Strict (Z a) (Z b) (Z i) (Z j) := by
  simp only [clash,Bool.and_eq_true,Bool.or_eq_true,side_ok] at h
  rw [swap (Z a) (Z b) (Z j), swap (Z a) (Z b) (Z i),swap (Z i) (Z j) (Z b),
    swap (Z i) (Z j) (Z a)] at h
  simpa only [Strict,mul_neg_iff,neg_pos] using h
theorem gap_sq (a b : ℕ) : (gap a b : ℝ)^2 = ((a:ℝ)-b)^2 := by
  unfold gap
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]; ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
theorem w_ok {i j : V} (h : i < j) :
    0 < dst (Z i) (Z j) ∧ W i j ≤ 1000000 * dst (Z i) (Z j) ∧ 1000000 * dst (Z i) (Z j) < (W i j:ℝ)+1 := by
  have k := pair_ok size_ok h
  simp only [decide_eq_true_eq] at k
  have e : (sqD X Y i j:ℝ) = (1000000 * dst (Z i) (Z j))^2 := by
    rw [mul_pow,dst_sq]; unfold sqD Z; dsimp; push_cast; rw [gap_sq,gap_sq]; ring
  have p : (0:ℝ) < W i j := by exact_mod_cast k.1
  have l : (W i j:ℝ)^2 ≤ (sqD X Y i j:ℝ) := by exact_mod_cast k.2.1
  have u : (sqD X Y i j:ℝ) < ((W i j:ℝ)+1)^2 := by exact_mod_cast k.2.2
  rw [e] at l u
  have := dst_nn (Z i) (Z j)
  refine ⟨?_,?_,?_⟩ <;> nlinarith
theorem simpleZ : Simple Z := by
  have inj : ∀ i j : V, i < j → Z i ≠ Z j := by
    intro i j h e
    have r := (w_ok h).1
    rw [e] at r
    simp [dst] at r
  have aux : ∀ i j k : V, i < j → i ≠ k → j ≠ k → orient (Z i) (Z j) (Z k) ≠ 0 := by
    intro i j k h u v
    have g := every_ok (pair_ok gen_ok h) k.isLt
    simp only [decide_eq_true_eq] at g
    have t := (g.resolve_left (mt Fin.ext u)).resolve_left (mt Fin.ext v)
    rw [area,sub_ne_zero]
    exact_mod_cast t
  constructor
  · intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (inj i j h he).elim
    · exact h
    exact (inj j i h he.symm).elim
  intro i j k h u v
  rcases lt_or_gt_of_ne h with g|g
  · exact aux i j k g u v
  rw [show orient (Z i) (Z j) (Z k) = -orient (Z j) (Z i) (Z k) by unfold orient; ring]
  exact neg_ne_zero.mpr (aux j i k g v u)

end
end R42.L
