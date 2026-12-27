import RPoints
import RLogic
namespace R42.L
noncomputable section
set_option maxHeartbeats 3000000
def det (a b c d : Pt) := (b.1-a.1)*(d.2-c.2)-(b.2-a.2)*(d.1-c.1)
def Legal (G : Net) : Prop :=
  (∀ {i j}, G i j → G j i) ∧ (∀ i, ¬ G i i) ∧
  ∀ {a b i j}, G a b → G i j → (a ≠ i ∨ b ≠ j) → (a ≠ j ∨ b ≠ i) →
  ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
    mix (Z a) (Z b) s = mix (Z i) (Z j) t →
    2500 * det (Z a) (Z b) (Z i) (Z j)^2 ≤ 81 * dst (Z a) (Z b)^2 * dst (Z i) (Z j)^2 ∨
    ∃ k : V, 400000000 * dst (mix (Z a) (Z b) s) (Z k)^2 ≤
      max (dst (Z a) (Z b)^2) (dst (Z i) (Z j)^2)
theorem legal_of_plane {G : Net} (h : Plane Z G) : Legal G :=
  ⟨h.symm,h.irr,fun e f u v s t hs ls ht lt eq =>
    (h.free e f u v ⟨s,t,hs,ls,ht,lt,eq⟩).elim⟩
theorem len_eq (i j : V) : (len2 i j : ℝ) = dst (Z i) (Z j)^2 := by
  rw [dst_sq]; unfold len2 Z; dsimp; push_cast; rw [gap_sq,gap_sq]; ring
theorem ar_eq (i j k : V) : (ar i j k : ℝ) = |orient (Z i) (Z j) (Z k)| := by
  rw [area]; unfold ar
  have := gap_sq (pos X Y i j k) (pos X Y i k j)
  have h := sq_abs ((pos X Y i j k:ℝ)-pos X Y i k j)
  exact (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp (this.trans h.symm)
theorem height (a b k : Pt) (s : ℝ) :
    orient a b k ^ 2 ≤ dst a b ^ 2 * dst (mix a b s) k ^ 2 := by
  rw [dst_sq,dst_sq]
  let z := mix a b s
  have e : orient a b k = (b.1-a.1)*(k.2-z.2)-(b.2-a.2)*(k.1-z.1) := by
    unfold z mix orient; dsimp; ring
  rw [e]
  change _ ≤ _ * ((z.1-k.1)^2+(z.2-k.2)^2)
  linarith only [sq_nonneg ((b.1-a.1)*(k.1-z.1)+(b.2-a.2)*(k.2-z.2))]
theorem short {i j : V} (ij : i < j) : dst (Z i) (Z j)^2 ≤ 1000000000000000000000 := by
  rw [← len_eq]
  exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp (pair_ok line_ok ij)).1
theorem onLine {i j : V} (ij : i < j) (s : ℝ) (k : V)
    (h : 400000000 * dst (mix (Z i) (Z j) s) (Z k)^2 ≤ 1000000000000000000000) :
    (near i j).testBit k := by
  have g := every_ok (Bool.and_eq_true_iff.mp (pair_ok line_ok ij)).2 k.isLt
  simp only [Bool.or_eq_true,decide_eq_true_eq] at g
  apply g.resolve_right
  intro no
  have r : 1000000000000000000000 * (len2 i j:ℝ) < 400000000 * (ar i j k:ℝ)^2 := by exact_mod_cast no
  rw [len_eq,ar_eq,sq_abs] at r
  linarith only [r, height (Z i) (Z j) (Z k) s, mul_le_mul_of_nonneg_left h (sq_nonneg (dst (Z i) (Z j)))]
theorem bary {x y s : ℝ} (h : x*y < 0) (e : (1-s)*x+s*y=0) :
    (|x|+|y|)^2 = (x-y)^2 ∧ (|x|+|y|)*s = |x| := by
  rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · rw [abs_of_pos a,abs_of_neg b]; constructor <;> linarith
  rw [abs_of_neg a,abs_of_pos b]; constructor <;> linarith
theorem gap_coord (z a b k u v : Nat) (s : ℝ) (e : ((u:ℝ)+v)*s = u) :
    (coordGap z a b u v k:ℝ)^2 =
    (((u:ℝ)+v)*(((dig z a:ℝ)-15000000000) + s*(((dig z b:ℝ)-15000000000) -
      ((dig z a:ℝ)-15000000000))-((dig z k:ℝ)-15000000000)))^2 := by
  unfold coordGap; rw [gap_sq]; push_cast
  congr 1
  linear_combination ((dig z a:ℝ)-dig z b) * e
theorem hard_bad {G : Net} (h : Legal G) (a b i j : V) (ab : a < b) (ij : i < j)
    (ea : G a b) (ei : G i j) (cut : hard near a b i j = true) : False := by
  simp only [hard,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cut
  have c := clash_ok cut.1.1
  obtain ⟨s,t,hs,ls,ht,lt,eq⟩ := c.meet
  have f : a ≠ i ∧ a ≠ j := by
    constructor <;> intro he <;> have m := c.1 <;> simp [← he,orient] at m
  have e : (1-s)*orient (Z i) (Z j) (Z a)+s*orient (Z i) (Z j) (Z b)=0 := by
    calc
      _ = orient (Z i) (Z j) (mix (Z a) (Z b) s) := by unfold mix orient; dsimp; ring
      _ = 0 := by rw [eq]; unfold mix orient; dsimp; ring
  have w := bary c.2 e
  rw [← ar_eq,← ar_eq,show orient (Z i) (Z j) (Z a)-orient (Z i) (Z j) (Z b) =
    det (Z a) (Z b) (Z i) (Z j) by unfold orient det; ring] at w
  rcases h.2.2 ea ei (.inl f.1) (.inl f.2) s t hs ls ht lt eq with ang|⟨k,hk⟩
  · have g : 81 * (len2 a b:ℝ) * len2 i j < 2500 * ((ar i j a:ℝ)+ar i j b)^2 := by
      exact_mod_cast cut.1.2
    rw [len_eq,len_eq,w.1] at g
    exact g.not_ge ang
  rcases cut.2 with dis|far
  · have z := hk.trans (max_le (short ab) (short ij))
    have u := onLine ab s k z
    rw [eq] at z
    have v := onLine ij t k z
    have no := congrArg (fun x : Nat => x.testBit k) dis
    simp [Nat.testBit_and,u,v] at no
  have r := of_decide_eq_true (every_ok far k.isLt)
  let u := ar i j a
  let v := ar i j b
  have g : ((u:ℝ)+v)^2 * max (len2 a b:ℝ) (len2 i j:ℝ) <
      400000000 * ((coordGap X a b u v k:ℝ)^2+(coordGap Y a b u v k:ℝ)^2) := by
    exact_mod_cast r
  rw [len_eq,len_eq,gap_coord _ _ _ _ _ _ s w.2,gap_coord _ _ _ _ _ _ s w.2,mul_pow,mul_pow,← mul_add] at g
  have no := mul_le_mul_of_nonneg_left hk (sq_nonneg ((u:ℝ)+v))
  rw [dst_sq (mix _ _ _),mul_left_comm] at no
  exact g.not_ge no
end
end R42.L

