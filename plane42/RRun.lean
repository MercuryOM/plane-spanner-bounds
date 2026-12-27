import RPay
namespace R42.L
noncomputable section
set_option maxHeartbeats 2000000
inductive Run (G : Net) : V → V → List V → ℝ → Prop
  | nil (i) : Run G i i [] 0
  | cons {i j k l x} : G i j → Run G j k l x → Run G i k (j :: l) (d i j + x)
theorem Run.walk {G : Net} {a b l x} (r : Run G a b l x) : Walk Z G a b x := by
  induction r with
  | nil => exact .stay _
  | cons e _ ih => exact .join (.step e) ih
def rest (i : V) : List V :=
  if i = 2 then [0,19,9,21] else if i = 0 then [19,9,21] else
  if i = 19 then [9,21] else if i = 9 then [21] else []
theorem directed {i j : V} (u : leg i j) :
    (T i + d i j = T j ∧ rest i = j :: rest j) ∨
    (T j + d i j = T i ∧ rest j = i :: rest i) := by
  have z : (i = 0 ∧ (j = 2 ∨ j = 19)) ∨ (i = 9 ∧ (j = 19 ∨ j = 21)) := by
    unfold leg at u
    rcases u with ⟨g,v|v⟩|⟨g,v|v⟩
    · exact .inl ⟨Fin.ext g,.inl (Fin.ext v)⟩
    · exact .inl ⟨Fin.ext g,.inr (Fin.ext v)⟩
    · exact .inr ⟨Fin.ext g,.inl (Fin.ext v)⟩
    · exact .inr ⟨Fin.ext g,.inr (Fin.ext v)⟩
  rcases z with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · right; refine ⟨?_,rfl⟩; norm_num [T]; exact flip _ _
  · left; exact ⟨rfl,rfl⟩
  · right; refine ⟨?_,rfl⟩; rw [flip 9 19]; rfl
  · left; exact ⟨rfl,rfl⟩
def cost (p : Nat) (i : V) : ℝ := dig p i
theorem step_eq {G : Net} {p q : Nat} (h : cert price p q = true) (bad : ¬Hit G q)
    {i j : V} (ij : i < j) (e : G i j) :
    (cost p j + 4 ≤ cost p i + 1000000*d i j ∨
      (T j ≤ T i + d i j ∧ (T i + d i j = T j → rest i = j :: rest j))) ∧
    (cost p i + 4 ≤ cost p j + 1000000*d i j ∨
      (T i ≤ T j + d i j ∧ (T j + d i j = T i → rest j = i :: rest i))) := by
  have w := of_decide_eq_true (pair_ok price_ok ij)
  have t : 0 < d i j := (w_ok ij).1
  split at w
  · rename_i g
    rcases directed g with ⟨m,r⟩|⟨m,r⟩
    · exact ⟨.inr ⟨m.ge,fun _ => r⟩,.inr ⟨by linarith,fun a => by exfalso; linarith⟩⟩
    exact ⟨.inr ⟨by linarith,fun a => by exfalso; linarith⟩,.inr ⟨m.ge,fun _ => r⟩⟩
  have z := pair_ok h ij
  have u : ¬ q.testBit (idx i j) := fun a => bad ⟨i,j,ij,e,a⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
  have y : cost p i ≤ cost p j + price i j ∧ cost p j ≤ cost p i + price i j := by
    unfold cost; exact_mod_cast z.resolve_left u
  have v : (price i j:ℝ) + 4 = W i j := by exact_mod_cast w
  have b : (W i j:ℝ) ≤ 1000000*d i j := (w_ok ij).2.1
  constructor <;> left <;> linarith
theorem tight {G : Net} (s : Legal G) {p q : Nat} (h : cert price p q = true)
    (bad : ¬Hit G q) {a b l x} (r : Run G a b l x) (u : cost p a + 1000000*x < cost p b + 4) :
    T b ≤ T a + x ∧ (T a + x = T b → rest a = l ++ rest b) := by
  induction r with
  | nil => simp
  | @cons i j k l x e w ih =>
    have z : cost p j ≤ cost p i + 1000000*d i j := (paid s h bad (.step e)).1
    have v : cost p k ≤ cost p j + 1000000*x := (paid s h bad w.walk).1
    have m : cost p i + 1000000*d i j < cost p j + 4 := by linarith
    have y : T j ≤ T i + d i j ∧ (T i + d i j = T j → rest i = j :: rest j) := by
      rcases lt_trichotomy i j with f|rfl|f
      · exact (step_eq h bad f e).1.resolve_left m.not_ge
      · exact (s.2.1 i e).elim
      rw [flip] at m ⊢
      exact (step_eq h bad f (s.1 e)).2.resolve_left m.not_ge
    obtain ⟨b,c⟩ := ih (by linarith)
    refine ⟨by linarith [y.1],fun eq => ?_⟩
    rw [y.2 (by linarith [y.1]),c (by linarith [y.1])]
    rfl
theorem forced {G : Net} (s : Legal G) (g : Other G) {l x} (r : Run G 2 21 l x)
    (t : x ≤ total) (no : ¬Consistent G) : x = total ∧ l = [0,19,9,21] := by
  by_contra n
  apply no
  refine ⟨?_,hard_bad s⟩
  intro a b p q ab h
  obtain ⟨e,y⟩ := Bool.and_eq_true_iff.mp h
  by_contra bad
  by_cases z : a.val = 2 ∧ b.val = 21
  · rw [enough,ite_eq_left z,decide_eq_true_eq] at e
    obtain ⟨rfl,rfl⟩ : a = 2 ∧ b = 21 := ⟨Fin.ext z.1,Fin.ext z.2⟩
    have u : (C:ℝ) + cost p 2 ≤ cost p 21 := by unfold cost; exact_mod_cast e
    obtain ⟨f,w⟩ := tight s y bad r (by linarith [total_bounds])
    rw [show T 21 = total by rfl,show T 2 = 0 by rfl,zero_add] at f w
    have ex := le_antisymm t f
    have m := w ex
    rw [show rest 21 = [] by rfl,List.append_nil] at m
    exact n ⟨ex,m.symm⟩
  obtain ⟨v,w,bx⟩ := g a b ab z
  linarith only [bx,(paid s y bad w).1,ordinary ab e z]
end
end R42.L
