import RMixed
namespace R42.L
noncomputable section
set_option maxHeartbeats 2000000
def d (i j : V) := dst (Z i) (Z j)
def total := d 2 0 + d 0 19 + d 19 9 + d 9 21
def R := total / d 2 21
def T (i : V) : ℝ :=
  if i = 0 then d 2 0 else
  if i = 19 then d 2 0 + d 0 19 else
  if i = 9 then d 2 0 + d 0 19 + d 19 9 else
  if i = 21 then total else 0
theorem flip (i j : V) : d i j = d j i := dst_comm _ _
theorem total_bounds : (C:ℝ) ≤ 1000000 * total ∧ 1000000 * total < (C:ℝ)+4 := by
  have h : C = W (0:V) (2:V) + W (0:V) (19:V) + W (9:V) (19:V) + W (9:V) (21:V) := by decide +kernel
  rw [h]; push_cast
  unfold total
  rw [flip 2 0,flip 19 9]
  unfold d
  constructor <;> linarith only [w_ok (show (0:V) < 2 by decide),w_ok (show (0:V) < 19 by decide),
    w_ok (show (9:V) < 19 by decide),w_ok (show (9:V) < 21 by decide)]
theorem D_bounds : 0 < d 2 21 ∧ (D:ℝ) ≤ 1000000 * d 2 21 ∧ 1000000 * d 2 21 < (D:ℝ)+1 := by
  rw [show D = W 2 21 by decide +kernel]
  exact w_ok (by decide)
theorem Rpos : 0 < R := by
  have h : (0:ℝ) < C := by exact_mod_cast (show 0 < C by decide)
  exact div_pos (by linarith [total_bounds]) D_bounds.1
theorem Re : R * d 2 21 = total := div_mul_cancel₀ _ D_bounds.1.ne'
theorem Rhi : R * D < (C:ℝ) + 4 := by
  have h := mul_le_mul_of_nonneg_left D_bounds.2.1 Rpos.le
  linarith only [h, Re,total_bounds]
theorem Rlo : (C:ℝ) < R * ((D:ℝ)+1) := by
  have h := mul_lt_mul_of_pos_left D_bounds.2.2 Rpos
  linarith only [h, Re,total_bounds]
theorem ordinary {a b : V} (ab : a < b) {p : Nat} (h : enough a b p = true)
    (ne : ¬ (a.val = 2 ∧ b.val = 21)) :
    1000000 * (R * d a b) + (dig p a:ℝ) < dig p b := by
  rw [enough,ite_eq_right ne,decide_eq_true_eq] at h
  have m : ((W a b:ℝ)+1) * ((C:ℝ)+4) + (dig p a:ℝ) * D < (dig p b:ℝ) * D := by
    exact_mod_cast h
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by decide)
  have x := mul_lt_mul_of_pos_right (w_ok ab).2.2 (mul_pos Rpos dp)
  have y := mul_lt_mul_of_pos_left Rhi (show (0:ℝ) < W a b + 1 by positivity)
  apply lt_of_mul_lt_mul_right _ dp.le
  unfold d
  linarith only [x,y,m]
theorem leg_ok {i j : V} (h : leg i j) :
    T j - T i = d i j ∨ T i - T j = d i j := by
  have z : (i = 0 ∧ (j = 2 ∨ j = 19)) ∨ (i = 9 ∧ (j = 19 ∨ j = 21)) := by
    unfold leg at h
    rcases h with ⟨u,v|v⟩|⟨u,v|v⟩
    · exact .inl ⟨Fin.ext u,.inl (Fin.ext v)⟩
    · exact .inl ⟨Fin.ext u,.inr (Fin.ext v)⟩
    · exact .inr ⟨Fin.ext u,.inl (Fin.ext v)⟩
    · exact .inr ⟨Fin.ext u,.inr (Fin.ext v)⟩
  rcases z with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · right; norm_num [T]; exact flip _ _
  · left; norm_num [T]
  · right; norm_num [T]; exact flip _ _
  · left; norm_num [T,total]
def Pay (f : V → ℝ) (i j : V) (x : ℝ) :=
  f j ≤ f i + 1000000*x ∧ (f j + 4 ≤ f i + 1000000*x ∨ T j ≤ T i + x)
theorem payJoin {f : V → ℝ} {i j k : V} {x y : ℝ} (a : Pay f i j x) (b : Pay f j k y) :
    Pay f i k (x+y) := by
  refine ⟨by linarith [a.1,b.1],?_⟩
  rcases a.2 with u|u
  · left; linarith [b.1]
  rcases b.2 with v|v
  · left; linarith [a.1]
  right; linarith
theorem payStep {i j : V} (ij : i < j) (f : V → ℝ)
    (e : f i ≤ f j + price i j ∧ f j ≤ f i + price i j) :
    Pay f i j (d i j) ∧ Pay f j i (d i j) := by
  have w := of_decide_eq_true (pair_ok price_ok ij)
  have h : (W i j:ℝ) ≤ 1000000*d i j := (w_ok ij).2.1
  have p : 0 < d i j := (w_ok ij).1
  split at w
  · rename_i g
    have z : (price i j:ℝ) + 0 = W i j := by exact_mod_cast w
    rcases leg_ok g with k|k <;> constructor <;> refine ⟨by linarith, Or.inr (by linarith)⟩
  have z : (price i j:ℝ) + 4 = W i j := by exact_mod_cast w
  constructor <;> refine ⟨by linarith, Or.inl (by linarith)⟩
theorem paid {G : Net} (s : Legal G) {p q : Nat} (h : cert price p q = true)
    (bad : ¬Hit G q) {a b : V} {x : ℝ} (r : Walk Z G a b x) :
    Pay (fun k => dig p k) a b x := by
  have inc : ∀ i j : V, i < j → G i j →
      Pay (fun k => dig p k) i j (d i j) ∧ Pay (fun k => dig p k) j i (d i j) := by
    intro i j ij e
    have z := pair_ok h ij
    have u : ¬ q.testBit (idx i j) := fun t => bad ⟨i,j,ij,e,t⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
    apply payStep ij
    exact_mod_cast z.resolve_left u
  induction r with
  | stay => simp [Pay]
  | @step i j e =>
    rcases lt_trichotomy i j with t|rfl|t
    · exact (inc i j t e).1
    · exact (s.2.1 i e).elim
    rw [dst_comm]; exact (inc j i t (s.1 e)).2
  | join _ _ u v => exact payJoin u v
def Other (G : Net) := ∀ a b : V, a < b → ¬(a.val = 2 ∧ b.val = 21) →
  Route Z G a b (R * d a b)
theorem consistent {G : Net} (s : Legal G) (g : Other G) (special : ∃ x, Walk Z G 2 21 x ∧ x < total) :
    Consistent G := by
  refine ⟨?_,hard_bad s⟩
  intro a b p q ab h
  obtain ⟨e,r⟩ := Bool.and_eq_true_iff.mp h
  by_contra bad
  by_cases z : a.val = 2 ∧ b.val = 21
  · rw [enough,ite_eq_left z,decide_eq_true_eq] at e
    obtain ⟨rfl,rfl⟩ : a = 2 ∧ b = 21 := ⟨Fin.ext z.1, Fin.ext z.2⟩
    have u : (C:ℝ) + dig p (2:V).val ≤ dig p (21:V).val := by exact_mod_cast e
    obtain ⟨x,w,t⟩ := special
    rcases (paid s r bad w).2 with v|v
    · linarith only [u,v,t,total_bounds]
    rw [show T 21 = total by rfl,show T 2 = 0 by rfl] at v
    linarith
  obtain ⟨x,w,t⟩ := g a b ab z
  have v := (paid s r bad w).1
  linarith only [t,v,ordinary ab e z]
end
end R42.L

