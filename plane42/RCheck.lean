namespace R42
def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && every p k
theorem every_ok {p : Nat → Bool} {n : Nat} (h : every p n = true) {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.1
    exact ih h.2 lt
end R42

namespace R42.L
def dig (p i : Nat) := (p >>> (58*i)) % 288230376151711744
def idx (i j : Nat) := 42*i+j
def pairs (f : Nat → Nat → Bool) := every (fun j => every (fun i => f i j) j) 42
theorem pair_ok {f : Nat → Nat → Bool} (h : pairs f = true) {i j : Fin 42} (a : i < j) :
    f i j = true := every_ok (every_ok h j.isLt) a
def pos (x y a b c : Nat) :=
  dig x b * dig y c + dig x c * dig y a + dig x a * dig y b
def side (x y a b c : Nat) := decide (pos x y a c b < pos x y a b c)
def opp (x y a b i j : Nat) := side x y a b i != side x y a b j
def clash (x y a b i j : Nat) :=
  (side x y a b i && side x y a j b || side x y a i b && side x y a b j) &&
  (side x y i j a && side x y i b j || side x y i a j && side x y i j b)
def checked (x y a b c : Nat) := pairs fun i j => !c.testBit (idx i j) || clash x y a b i j
def gap (x y : Nat) := (x-y)+(y-x)
def sqD (x y i j : Nat) := 1000000^2 * (gap (dig x i) (dig x j) ^ 2 + gap (dig y i) (dig y j) ^ 2)
def sizes (x y : Nat) (w : Nat → Nat → Nat) := pairs fun i j =>
  decide (0 < w i j ∧ (w i j)^2 ≤ sqD x y i j ∧ sqD x y i j < (w i j+1)^2)
def generic (x y : Nat) := pairs fun i j => every (fun k =>
  decide (i = k ∨ j = k ∨ pos x y i j k ≠ pos x y i k j)) 42

def cert (price : Nat → Nat → Nat) (p q : Nat) :=
  pairs fun i j => q.testBit (idx i j) ||
    (decide (dig p i ≤ dig p j + price i j) && decide (dig p j ≤ dig p i + price i j))
end R42.L
