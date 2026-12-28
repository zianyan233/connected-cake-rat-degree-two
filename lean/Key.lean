import Std

/- Discrete cores of the cake argument. In arithmetic statements, values are
   measured in common integer units. No measure theory is assumed here. -/
namespace Cake

-- If a directed relation on a triple has two sources, they point to
-- the third point. This part has no numerical restrictions.
theorem commonSink {A : Type} (r : A → A → Prop)
    (tr : ∀ x y z, r x y → r y z → r x z)
    (irr : ∀ x, ¬ r x x) (x y z : A)
    (hx : r x y ∨ r x z) (hy : r y x ∨ r y z) :
    r x z ∧ r y z := by
  rcases hx with xy | xz <;> rcases hy with yx | yz
  · exact (irr x (tr x y x xy yx)).elim
  · exact ⟨tr x y z xy yz, yz⟩
  · exact ⟨xz, tr y x z yx xz⟩
  · exact ⟨xz, yz⟩

-- For a protected agent, every possible interval is on one side.
theorem protectedBound (u total a b : Nat)
    (side : u ≤ b ∨ u ≤ total - a)
    (ha : 2*a = total) (hb : 2*b = total) : 2*u ≤ total := by omega

-- The two cumulative readings at the known agent's extreme marks.
theorem split (a b total : Nat) (h : a ≤ b) (hb : b ≤ total) :
    2*b > total ∨ 2*(total-a) > total ∨
    (2*a = total ∧ 2*b = total) := by omega

-- The single-source fallback: when the third agent has less than a
-- third at the left, the residual two-agent race is feasible.
theorem residual (m l x y : Nat) (hl : l < m)
    (hx : x ≤ 2*m) (hy : l + y ≤ 3*m)
    (first : (x = m ∧ y ≤ m) ∨ (y = m ∧ x ≤ m)) :
    (x ≥ m ∧ 3*m-l-y ≥ m) ∨ (y ≥ m ∧ 2*m-x ≥ m) := by omega

-- Disjoint blocks in order: b is mass to the right of the first;
-- c is mass to the left of the second. Together they cover the cake.
-- One of these two sides passes even the strict test.
theorem atMostOne (n q b c : Nat) (hn : 3 ≤ n) (hq : 0 < q)
    (cover : b + c ≥ n*q) : b > q ∨ c > q := by
  have h : 3*q ≤ n*q := Nat.mul_le_mul_right q hn
  omega

theorem twoChoices (x y total : Nat) (h : x+y ≤ total) :
    2*x ≤ total ∨ 2*y ≤ total := by omega

theorem threeChoices (x y z total : Nat) (h : x+y+z ≤ total) :
    3*x ≤ total ∨ 3*y ≤ total ∨ 3*z ≤ total := by omega

-- A strict loss at some completion rules out safety; a cap at truth
-- for all completions instead rules out strict profit.
theorem noSafeProfit {U : Type} (win lose : U → Prop)
    (cases' : (∀ u, ¬ win u) ∨ (∃ u, lose u)) :
    ¬ ((∃ u, win u) ∧ (∀ u, ¬ lose u)) := by
  rintro ⟨⟨u, w⟩, safe⟩
  rcases cases' with cap | ⟨v, loss⟩
  · exact cap u w
  · exact safe v loss

end Cake
#print axioms Cake.commonSink
#print axioms Cake.protectedBound
#print axioms Cake.split
#print axioms Cake.residual
#print axioms Cake.atMostOne
#print axioms Cake.twoChoices
#print axioms Cake.threeChoices
#print axioms Cake.noSafeProfit
