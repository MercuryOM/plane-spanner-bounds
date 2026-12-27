import RData
namespace R42.L
def len2 (a b : Nat) :=
  gap (dig X a) (dig X b) ^ 2 + gap (dig Y a) (dig Y b) ^ 2
def ar (a b i : Nat) := gap (pos X Y a b i) (pos X Y a i b)
def lineTest (near : Nat → Nat → Nat) := pairs fun a b =>
  decide (len2 a b ≤ 1000000000000000000000) &&
  every (fun k => (near a b).testBit k ||
    decide (1000000000000000000000 * len2 a b < 400000000 * ar a b k ^ 2)) 42
def coordGap (z a b u v k : Nat) :=
  gap (v * dig z a + u * dig z b) ((u+v) * dig z k)
def farTest (a b i j u v : Nat) :=
  every (fun k => decide ((u+v)^2 * max (len2 a b) (len2 i j) <
    400000000 * (coordGap X a b u v k ^ 2 + coordGap Y a b u v k ^ 2))) 42
def hard (near : Nat → Nat → Nat) (a b i j : Nat) :=
  clash X Y a b i j &&
  decide (81 * len2 a b * len2 i j < 2500 * (ar i j a + ar i j b)^2) &&
  (decide (near a b &&& near i j = 0) || farTest a b i j (ar i j a) (ar i j b))
def bans (near : Nat → Nat → Nat) (a b c : Nat) :=
  pairs fun i j => !c.testBit (idx i j) || hard near a b i j
end R42.L
