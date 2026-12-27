import RPay
namespace R42.L
noncomputable section
set_option maxHeartbeats 2000000
def lo : ℝ := 144537319606880949147073482061546068 / 10^35
theorem sqrtInterval (x n : ℝ) (h : 0 ≤ n) (a : n^2 ≤ 10^90*x)
    (b : 10^90*x < (n+1)^2) :
    n ≤ 10^45 * Real.sqrt x ∧ 10^45 * Real.sqrt x < n+1 := by
  have hx : 0 ≤ x := by linarith [sq_nonneg n]
  have u : (10^45 * Real.sqrt x)^2 = 10^90*x := by rw [mul_pow,Real.sq_sqrt hx]; ring
  rw [← u] at a b
  have : 0 ≤ 10^45 * Real.sqrt x := by positivity
  constructor <;> nlinarith
theorem sq0 : d 2 0 = Real.sqrt 79395033224216442065 := by
  have h : len2 2 0 = 79395033224216442065 := by decide +kernel
  have g : (len2 (2:V) (0:V):ℝ) = 79395033224216442065 := by exact_mod_cast h
  rw [len_eq] at g
  rw [← g,Real.sqrt_sq (dst_nn _ _)]; rfl
theorem sq1 : d 0 19 = Real.sqrt 435143519199356616980 := by
  have h : len2 0 19 = 435143519199356616980 := by decide +kernel
  have g : (len2 (0:V) (19:V):ℝ) = 435143519199356616980 := by exact_mod_cast h
  rw [len_eq] at g
  rw [← g,Real.sqrt_sq (dst_nn _ _)]; rfl
theorem sq2 : d 19 9 = Real.sqrt 6613544923730995442 := by
  have h : len2 19 9 = 6613544923730995442 := by decide +kernel
  have g : (len2 (19:V) (9:V):ℝ) = 6613544923730995442 := by exact_mod_cast h
  rw [len_eq] at g
  rw [← g,Real.sqrt_sq (dst_nn _ _)]; rfl
theorem sq3 : d 9 21 = Real.sqrt 63003656197362473073 := by
  have h : len2 9 21 = 63003656197362473073 := by decide +kernel
  have g : (len2 (9:V) (21:V):ℝ) = 63003656197362473073 := by exact_mod_cast h
  rw [len_eq] at g
  rw [← g,Real.sqrt_sq (dst_nn _ _)]; rfl
theorem sq4 : d 2 21 = Real.sqrt 776624975298112388552 := by
  have h : len2 2 21 = 776624975298112388552 := by decide +kernel
  have g : (len2 (2:V) (21:V):ℝ) = 776624975298112388552 := by exact_mod_cast h
  rw [len_eq] at g
  rw [← g,Real.sqrt_sq (dst_nn _ _)]; rfl
theorem radicals : R = (Real.sqrt 79395033224216442065 + Real.sqrt 435143519199356616980 + Real.sqrt 6613544923730995442 + Real.sqrt 63003656197362473073) / Real.sqrt 776624975298112388552 := by
  unfold R total
  rw [sq0,sq1,sq2,sq3,sq4]
theorem digits : lo < R ∧ R < lo + 1/10^35 := by
  have h := D_bounds.1
  rw [sq4] at h
  rw [radicals,lt_div_iff₀ h,div_lt_iff₀ h]
  unfold lo
  have z0 := sqrtInterval 79395033224216442065 8910389061327032877239985733166412654662289742828870804 (by norm_num) (by norm_num) (by norm_num)
  have z1 := sqrtInterval 435143519199356616980 20860093940329142654376072889177752979624782605247588827 (by norm_num) (by norm_num) (by norm_num)
  have z2 := sqrtInterval 6613544923730995442 2571681341793923627952644789395489582395626879466696806 (by norm_num) (by norm_num) (by norm_num)
  have z3 := sqrtInterval 63003656197362473073 7937484248637125520667494436513946586142084446334193735 (by norm_num) (by norm_num) (by norm_num)
  have z4 := sqrtInterval 776624975298112388552 27867991949512838707630003350047910334705878207348469665 (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith only [z0,z1,z2,z3,z4]
end
end R42.L

