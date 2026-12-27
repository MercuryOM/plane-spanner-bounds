import Shift
namespace Audit42
open R42 R42.L
noncomputable section
set_option maxHeartbeats 3000000

def y (p : ℕ) (i : V) : ℝ := dig p i
def a (i : V) : ℝ := A i
def Bill (p : ℕ) (i j : V) (x : ℝ) :=
  100 * (y p j - y p i) ≤ x ∧
  (100 * (y p j - y p i + 4) ≤ x ∨ a j - a i ≤ 10^20 * x)

theorem billStep {G : Net} {p q : ℕ}
    (b : cert price p q = true) (miss : ¬Hit G q)
    {i j : V} (ij : i < j) (e : G i j) :
    Bill p i j (dst (P i) (P j)) ∧ Bill p j i (dst (P i) (P j)) := by
  have u := pair_ok b ij
  have m : ¬q.testBit (idx i j) := fun h => miss ⟨i,j,ij,e,h⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at u
  have f : y p i ≤ y p j + price i j ∧ y p j ≤ y p i + price i j := by
    unfold y; exact_mod_cast u.resolve_left m
  have v := of_decide_eq_true (pair_ok price_ok ij)
  have w := (bounds ij).2.1
  split at v
  · rename_i h
    have l : (price i j:ℝ)+0 = W i j := by exact_mod_cast v
    have t : |a i - a j| ≤ 10^20 * dst (P i) (P j) := (bounds ij).2.2.2 h
    rw [abs_le] at t
    constructor <;> refine ⟨by linarith, Or.inr (by linarith)⟩
  have l : (price i j:ℝ)+4 = W i j := by exact_mod_cast v
  constructor <;> refine ⟨by linarith, Or.inl (by linarith)⟩

theorem billWalk {G : Net} (s : Plane P G) {p q : ℕ}
    (b : cert price p q = true) (miss : ¬Hit G q)
    {i j : V} {x : ℝ} (w : Walk P G i j x) : Bill p i j x := by
  induction w with
  | stay => simp [Bill]
  | @step i j e =>
    rcases lt_trichotomy i j with h|h|h
    · exact (billStep b miss h e).1
    · subst j; exact (s.irr i e).elim
    rw [dst_comm]
    exact (billStep b miss h (s.symm e)).2
  | join _ _ l u =>
    obtain ⟨l1,l2⟩ := l
    obtain ⟨u1,u2⟩ := u
    refine ⟨by linarith,?_⟩
    rcases l2 with k|k
    · left; linarith
    rcases u2 with j|j
    · left; linarith
    right; linarith

theorem entail {G : Net} (s : Plane P G) (h : Bound P G r) : Consistent G := by
  constructor
  · intro i j p q ij ok
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp ok
    by_contra m
    obtain ⟨x,w,hx⟩ := h i j
    obtain ⟨f,g⟩ := billWalk s c m w
    by_cases z : i.val = 2 ∧ j.val = 21
    · rw [enough,ite_eq_left z,decide_eq_true_eq] at b
      obtain ⟨rfl,rfl⟩ : i = 2 ∧ j = 21 := ⟨Fin.ext z.1,Fin.ext z.2⟩
      have u : (C:ℝ) + y p 2 ≤ y p 21 := by unfold y; exact_mod_cast b
      have o : 10^20 * (r * dst (P 2) (P 21)) < a 21 - a 2 := special.2
      rcases g with g|g
      · linarith only [g,u,hx,special.1]
      linarith only [g,o,hx]
    rw [enough,ite_eq_right z,decide_eq_true_eq] at b
    have u : ((W i j:ℝ)+1)*((C:ℝ)+4) + y p i * D < y p j * D := by
      unfold y; exact_mod_cast b
    have v := (bounds ij).2.2.1
    norm_num [r,C,D] at u hx
    linarith only [v,u,hx,f]
  intro i j k l ij kl e f bad
  have z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp bad).1).1
  exact freeStrict s e f (cross ij kl (clash_ok z))

end
end Audit42

