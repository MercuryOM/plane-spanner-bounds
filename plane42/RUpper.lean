import RPay
import RWitness
namespace R42.L
noncomputable section
set_option maxHeartbeats 2000000
theorem all2_ok {f : Nat → Nat → Bool} (h : all2 f = true) (i j : V) : f i j = true :=
  every_ok (every_ok h i.isLt) j.isLt
def H : Net := fun i j => edge i j
theorem flats {i j : V} (e : H i j) :
    H j i ∧ (all2 fun a b => !edge a b || !clash X Y i j a b) = true := by
  have g := all2_ok flat_ok i j
  unfold H at *
  simpa only [e,Bool.not_true,Bool.false_or,Bool.and_eq_true] using g
theorem iffClash (a b i j : V) : clash X Y a b i j = true ↔ Strict (Z a) (Z b) (Z i) (Z j) := by
  simp only [clash,Bool.and_eq_true,Bool.or_eq_true,side_ok]
  rw [swap (Z a) (Z b) (Z j), swap (Z a) (Z b) (Z i),swap (Z i) (Z j) (Z b),
    swap (Z i) (Z j) (Z a)]
  simp only [Strict,mul_neg_iff,neg_pos]
theorem zeroH (i : V) : U i i = 0 ∧ edge i i = false := by
  have f := all2_ok hops_ok i i
  simpa using f
theorem planeH : Plane Z H := by
  apply planeOf simpleZ (fun e => (flats e).1)
  · intro i; simp [H,(zeroH i).2]
  intro i j k l e f m
  have g := all2_ok (flats e).2 k l
  unfold H at f
  simp [f,(iffClash i j k l).mpr m] at g
theorem link_ok {i j : V} (e : H i j) : 1000000 * d i j < link i j := by
  have ne : i ≠ j := by rintro rfl; exact planeH.irr i e
  unfold link; push_cast
  rcases lt_or_gt_of_ne ne with u|u
  · rw [min_eq_left (Nat.le_of_lt u),max_eq_right (Nat.le_of_lt u)]; exact (w_ok u).2.2
  rw [min_eq_right (Nat.le_of_lt u),max_eq_left (Nat.le_of_lt u),flip]; exact (w_ok u).2.2
theorem routeH (i j : V) : ∃ x, Walk Z H i j x ∧ 1000000*x ≤ U i j := by
  suffices ∀ n : Nat, ∀ a : V, U a j = n → ∃ x, Walk Z H a j x ∧ 1000000*x ≤ U a j from
    this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a hn
    by_cases z : a = j
    · subst a; exact ⟨0,.stay _,by simp⟩
    have f := all2_ok hops_ok a j
    rw [ite_eq_right (mt Fin.ext z),decide_eq_true_eq] at f
    let k : V := ⟨K a j,f.1⟩
    have e : H a k := f.2.1
    have b : link a k + U k j ≤ U a j := f.2.2
    have lt : U k j < n := by unfold link at b; omega
    obtain ⟨y,w,u⟩ := ih _ lt k rfl
    refine ⟨d a k+y,.join (.step e) w,?_⟩
    have g : (link a k:ℝ) + U k j ≤ U a j := by exact_mod_cast b
    linarith only [link_ok e,u,g]
theorem strictH {i j : V} (ij : i < j) (ne : ¬(i.val = 2 ∧ j.val = 21)) :
    ∃ x, Walk Z H i j x ∧ x < R * d i j := by
  have h := (of_decide_eq_true (pair_ok limits_ok ij)).resolve_left ne
  obtain ⟨x,w,b⟩ := routeH i j
  refine ⟨x,w,?_⟩
  have g : (U i j:ℝ) * ((D:ℝ)+1) < W i j * (C:ℝ) := by exact_mod_cast h
  have y := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ D+1 by positivity)
  have z := mul_le_mul_of_nonneg_left Rlo.le (Nat.cast_nonneg (α := ℝ) (W i j))
  have v := mul_le_mul_of_nonneg_right (w_ok ij).2.1
    (mul_nonneg Rpos.le (show (0:ℝ) ≤ D+1 by positivity))
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 1000000*(D+1) by positivity)
  unfold d
  linarith only [g,y,z,v]
theorem piH : Walk Z H 2 21 total := by
  have g := chain_ok
  simp only [Bool.and_eq_true] at g
  exact .join (.join (.join (.step g.1.1.1) (.step g.1.1.2)) (.step g.1.2)) (.step g.2)
theorem boundH : Bound Z H R := by
  have aux : ∀ i j : V, i < j → Route Z H i j (R*d i j) := by
    intro i j ij
    by_cases m : i.val = 2 ∧ j.val = 21
    · obtain ⟨rfl,rfl⟩ : i = 2 ∧ j = 21 := ⟨Fin.ext m.1,Fin.ext m.2⟩
      exact ⟨_,piH,Re.ge⟩
    obtain ⟨x,w,t⟩ := strictH ij m
    exact ⟨_,w,t.le⟩
  intro i j
  rcases lt_trichotomy i j with t|rfl|t
  · exact aux _ _ t
  · exact ⟨0,.stay _,mul_nonneg Rpos.le (dst_nn _ _)⟩
  rw [dst_comm]
  exact (aux _ _ t).rev planeH.symm
end
end R42.L

