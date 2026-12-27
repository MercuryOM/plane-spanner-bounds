import RResult
import ShiftPay

namespace Audit42
open R42 R42.L
noncomputable section
set_option maxHeartbeats 2000000

def Uniform (t : ℝ) := ∀ (n : ℕ) (S : Fin n → Pt), Simple S →
  ∃ G : Graph n, Plane S G ∧ Bound S G t

theorem fromOriginal {t : ℝ} (h : Uniform t) : R ≤ t := by
  obtain ⟨G,g,b⟩ := h 42 Z simpleZ
  exact plane_lower g b

theorem larger : R < r := by
  apply digits.2.trans
  norm_num [lo,r]

theorem shifted {t : ℝ} {G : Net} (g : Plane P G) (b : Bound P G t) : r < t := by
  by_contra! le
  have hb : Bound P G r := fun i j =>
    (b i j).weaken (mul_le_mul_of_nonneg_right le (dst_nn _ _))
  exact impossible G (entail g hb)

theorem general {t : ℝ} (h : Uniform t) :
    R < 14453731960688094917 / 10^19 ∧ 14453731960688094917 / 10^19 < t := by
  obtain ⟨G,g,b⟩ := h 42 P simple
  exact ⟨larger,shifted g b⟩

theorem witness : ∃ S : Fin 42 → Pt, Simple S ∧
    ∀ (G : Graph 42) (t : ℝ), Plane S G → Bound S G t → 14453731960688094917 / 10^19 < t :=
  ⟨P,simple,fun _ _ g b => shifted g b⟩

#print axioms fromOriginal
#print axioms shifted
#print axioms general
#print axioms witness
#print Uniform
#print P
#print R42.Plane
#print R42.Walk
#print R42.Bound
#print R42.L.Legal
#check @result42
#check @exact_maximal
#check @unique_route
#check @radicals
#check @witness
#check @general
end
end Audit42
