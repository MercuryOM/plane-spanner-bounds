import RNear
namespace R42.L
abbrev Idx := Fin 42
abbrev Net := Idx → Idx → Prop
def Hit (G : Net) (q : Nat) := ∃ i j : Idx, i < j ∧ G i j ∧ q.testBit (idx i j)
structure Consistent (G : Net) : Prop where
  leaf : ∀ (a b : Idx) (p q : Nat), a < b →
    (enough a b p && cert price p q) = true → Hit G q
  cut : ∀ (a b i j : Idx), a < b → i < j → G a b → G i j → hard near a b i j ≠ true
def Need (q : Nat) := ∀ G : Net, Consistent G → Hit G q
theorem fromCert (a b : Idx) (ab : a < b) (p : Nat) {q : Nat}
    (h : (enough a b p && cert price p q) = true) : Need q :=
  fun _ s => s.leaf a b p q ab h
theorem bits {q x r : Nat} (h : (r ||| x) ||| q = r ||| x) (i : Nat) (k : q.testBit i)
    (z : ¬r.testBit i) : x.testBit i := by
  have u := congrArg (fun t : Nat => t.testBit i) h
  simpa [Nat.testBit_or,k,z] using u.symm
theorem combine (a b : Idx) (ab : a < b) {c x y r : Nat} (cross : bans near a b c = true)
    (l : Need x) (u : Need y)
    (hx : (r ||| c) ||| x = r ||| c)
    (hy : (r ||| 2^idx a b) ||| y = r ||| 2^idx a b) : Need r := by
  intro G s
  obtain ⟨i,j,ij,e,h⟩ := l G s
  obtain ⟨k,t,kt,d,z⟩ := u G s
  by_cases p : r.testBit (idx i j)
  · exact ⟨i,j,ij,e,p⟩
  by_cases m : r.testBit (idx k t)
  · exact ⟨k,t,kt,d,m⟩
  have f := bits hx _ h p
  have w := bits hy _ z m
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at w
  unfold idx at w
  obtain ⟨rfl,rfl⟩ : a = k ∧ b = t := by constructor <;> apply Fin.ext <;> omega
  have o := pair_ok cross ij
  simp only [f,Bool.not_true,Bool.false_or] at o
  exact (s.cut a b i j ab ij d e o).elim
theorem exclude (h : Need 0) (G : Net) (s : Consistent G) : False := by
  obtain ⟨i,j,_,_,k⟩ := h G s
  simp at k
end R42.L
