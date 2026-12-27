import RUpper
import RRun
import RDigits
import RDag5
namespace R42.L
noncomputable section
set_option maxHeartbeats 2000000

theorem bottleneck {G : Net} (s : Legal G) (g : Other G)
    {x : ℝ} (w : Walk Z G 2 21 x) : total ≤ x :=
  le_of_not_gt (fun h => impossible G (consistent s g ⟨x,w,h⟩))

theorem lower {G : Net} (s : Legal G) {r : ℝ} (h : Bound Z G r) : R ≤ r := by
  by_contra! n
  have g : Other G := fun a b _ _ =>
    (h a b).weaken (mul_le_mul_of_nonneg_right n.le (dst_nn _ _))
  obtain ⟨x,w,u⟩ := h 2 21
  have m : r*d 2 21 < R*d 2 21 := mul_lt_mul_of_pos_right n D_bounds.1
  rw [Re] at m
  exact (bottleneck s g w).not_gt (u.trans_lt m)
theorem plane_lower {G : Net} (s : Plane Z G) {r : ℝ} (h : Bound Z G r) : R ≤ r :=
  lower (legal_of_plane s) h
theorem exact_mixed : IsLeast {r : ℝ | ∃ G : Net, Legal G ∧ Bound Z G r} R :=
  ⟨⟨H,legal_of_plane planeH,boundH⟩,fun _ ⟨_,s,h⟩ => lower s h⟩
theorem exact_plane : IsLeast {r : ℝ | ∃ G : Net, Plane Z G ∧ Bound Z G r} R :=
  ⟨⟨H,planeH,boundH⟩,fun _ ⟨_,s,h⟩ => plane_lower s h⟩
theorem exact_maximal : IsLeast {r : ℝ | Attains Z r} R :=
  ⟨complete planeH boundH,fun _ ⟨_,s,h⟩ => plane_lower s.1 h⟩

theorem appendRun {G : Net} {i j k : V} {l m : List V} {x y : ℝ}
    (a : Run G i j l x) (b : Run G j k m y) : Run G i k (l++m) (x+y) := by
  induction a with
  | nil => simpa
  | cons e _ ih => rw [add_assoc,List.cons_append]; exact .cons e (ih b)
theorem trace {G : Net} {i j x} (w : Walk Z G i j x) : ∃ l, Run G i j l x := by
  induction w with
  | stay => exact ⟨_,.nil _⟩
  | step e => exact ⟨_,by simpa only [add_zero,d] using Run.cons e (.nil _)⟩
  | join _ _ a b =>
    obtain ⟨l,v⟩ := a
    obtain ⟨m,u⟩ := b
    exact ⟨_,appendRun v u⟩
theorem unique_route {G : Net} (s : Legal G) (g : Bound Z G R) :
    Run G 2 21 [0,19,9,21] total ∧ ∀ l x, Run G 2 21 l x → x ≤ total →
      x = total ∧ l = [0,19,9,21] := by
  have u : ∀ l x, Run G 2 21 l x → x ≤ total → x = total ∧ l = [0,19,9,21] :=
    fun _ _ r t => forced s (fun a b _ _ => g a b) r t (impossible G)
  obtain ⟨x,w,h⟩ := g 2 21
  obtain ⟨l,p⟩ := trace w
  change x ≤ R * d 2 21 at h
  rw [Re] at h
  obtain ⟨rfl,rfl⟩ := u l x p h
  exact ⟨p,u⟩
theorem result42 : Simple Z ∧
    IsLeast {r : ℝ | ∃ G : Net, Plane Z G ∧ Bound Z G r} R ∧
    IsLeast {r : ℝ | ∃ G : Net, Legal G ∧ Bound Z G r} R ∧
    lo < R ∧ R < lo + 1/10^35 :=
  ⟨simpleZ,exact_plane,exact_mixed,digits⟩
#print axioms result42
#print axioms lower
#print axioms plane_lower
#print axioms exact_maximal
#print axioms unique_route
#print axioms radicals
#print axioms boundH
#print axioms strictH
end
end R42.L
