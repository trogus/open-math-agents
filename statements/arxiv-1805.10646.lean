import Mathlib.Data.Set.Card
import Mathlib.Data.List.Infix

/-!
Glen, Simpson and Smyth conjecture P(3,n) = 4n-2 after Table 1 of
https://arxiv.org/html/1805.10646. An arm is read from centre to leaf.
Every simple path of positive length is a segment of some directed path
between two different leaves. The alphabet of the upper bound is arbitrary.
The attaining example in the paper uses two letters.
-/

namespace OMA.S_arxiv_1805_10646

universe u

def pathPalindromes {α : Type u} (arm : Fin 3 → List α) : Set (List α) :=
  {p | p ≠ [] ∧ p.reverse = p ∧
    ∃ i j : Fin 3, i ≠ j ∧ p <:+: (arm i).reverse ++ arm j}

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∃ arm : Fin 3 → List Bool, (∀ i, (arm i).length = n) ∧
      (pathPalindromes arm).ncard = 4*n-2) ∧
    (∀ (α : Type u) (arm : Fin 3 → List α), (∀ i, (arm i).length = n) →
      (pathPalindromes arm).ncard ≤ 4*n-2) := by
  sorry

end OMA.S_arxiv_1805_10646
