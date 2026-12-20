import Std

/- The integer core of the pruning rule. Adapted from the label argument
   in Delaunay-v1/Lean05/Lean/Dual.lean. There is no empty-disk assumption. -/
namespace PlaneCut
variable {V : Type} {E : V → V → Prop} {w : V → V → Int}
inductive Walk (E : V → V → Prop) (w : V → V → Int) : V → V → Int → Prop
  | nil (x : V) : Walk E w x x 0
  | cons {x u y : V} {r : Int} :
      E x u → Walk E w u y r → Walk E w x y (w x u + r)

def Label (E : V → V → Prop) (w : V → V → Int) (h : V → Int) :=
  ∀ x y, E x y → h y - h x ≤ w x y ∧ h x - h y ≤ w x y

theorem Label.bound {h : V → Int} (a : Label E w h)
    {x y : V} {r : Int} (p : Walk E w x y r) :
    h y - h x ≤ r ∧ h x - h y ≤ r := by
  induction p with
  | nil => omega
  | cons e _ ih =>
    have step := a _ _ e
    omega

def Crosses (E : V → V → Prop) (S G : V → Prop) :=
  ∀ x y, E x y → S x → ¬ S y → G y

theorem split {S G : V → Prop} (cut : Crosses E S G)
    {x y : V} {r : Int} (p : Walk E w x y r) (hx : S x) (hy : ¬ S y) :
    ∃ z a b, G z ∧ Walk E w x z a ∧ Walk E w z y b ∧ r = a+b := by
  classical
  induction p with
  | nil => contradiction
  | @cons x u y t e q ih =>
    by_cases hu : S u
    · obtain ⟨z,a,b,g,l,k,h⟩ := ih hu hy
      exact ⟨z,_,b,g,.cons e l,k,by omega⟩
    · exact ⟨u,_,t,cut x u e hx hu,.cons e (.nil u),q,by omega⟩

/-- For a central separator, distances from a gate to the two ends
    add. Different walks may use different gates. -/
theorem through {S G : V → Prop} (cut : Crosses E S G)
    (f : V → V → Int) (valid : ∀ z, G z → Label E w (f z) ∧ f z z = 0)
    {x y : V} {r H : Int} (hx : S x ∨ G x) (hy : ¬ S y)
    (test : ∀ z, G z → H ≤ f z x + f z y) (p : Walk E w x y r) : H ≤ r := by
  rcases hx with sx | gx
  · obtain ⟨z,_,_,gz,l,k,h⟩ := split cut p sx hy
    obtain ⟨v,hz⟩ := valid z gz
    have b := test z gz
    have m := v.bound l
    have n := v.bound k
    omega
  · obtain ⟨v,hz⟩ := valid x gx
    have b := test x gx
    have m := v.bound p
    omega

theorem direct (diag : ∀ i, w i i = 0) (tri : ∀ i j k, w i k ≤ w i j + w j k)
    {x y : V} {r : Int} (p : Walk E w x y r) : w x y ≤ r := by
  induction p with
  | nil x => have hz := diag x; omega
  | @cons i j k t _ _ ih =>
    have := tri i j k
    omega

/-- Assuming a trial chord cuts off U, every x-y path must leave through u
    or v before the central separator. Strict comparisons license deletion. -/
theorem prune {S G U : V → Prop} {u v x y : V} {B : Int}
    (diag : ∀ i, w i i = 0) (tri : ∀ i j k, w i k ≤ w i j + w j k)
    (outer : Crosses E S G) (inner : Crosses E U (fun z => z=u ∨ z=v))
    (hu : S u ∨ G u) (hv : S v ∨ G v)
    (hx : U x) (hy : ¬ U y) (away : ¬ S y)
    (f : V → V → Int) (valid : ∀ z, G z → Label E w (f z) ∧ f z z = 0)
    (tu : ∀ z, G z → B < w x u + (f z u + f z y))
    (tv : ∀ z, G z → B < w x v + (f z v + f z y))
    {r : Int} (p : Walk E w x y r) : B < r := by
  obtain ⟨z,a,b,hit,l,k,h⟩ := split inner p hx hy
  have h₁ := direct diag tri l
  rcases hit with rfl | rfl
  · have := through outer f valid hu away (H:=B+1-a)
        (fun i hi => by have := tu i hi; omega) k
    omega
  · have := through outer f valid hv away (H:=B+1-a)
        (fun i hi => by have := tv i hi; omega) k
    omega

#print axioms split
#print axioms through
#print axioms prune
end PlaneCut



