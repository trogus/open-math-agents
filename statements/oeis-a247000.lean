import Mathlib

/-! OEIS A247000, Colin Barker's conjectured generating function and recurrence.
The three definitions below are from the catalogue statement by caa1982.
The corrected recurrence starts at 15. Source: https://oeis.org/A247000.
Statement correction and proof by trogus with OpenAI Codex.
Apache-2.0, lefttosolve2/open-math-agents. -/
namespace OMA.S_oeis_a247000
open PowerSeries

def factor (n w i m : ℕ) : List Bool := (List.range m).map fun k => w.testBit ((i + k) % n)

def pals (n w : ℕ) : Finset (List Bool) :=
  ((Finset.range n ×ˢ Finset.Icc 1 n).image fun p => factor n w p.1 p.2).filter
    fun l => l = l.reverse

def a (n : ℕ) : ℕ := (Finset.range (2 ^ n)).sup fun w => (pals n w).card

theorem main :
    (∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4)) ∧
    mk (fun n => if n = 0 then 0 else (a n : ℤ)) * ((X - 1) ^ 2 * (X ^ 2 + X + 1)) =
      (X * (X ^ 13 - X ^ 12 + X ^ 11 - X ^ 10 + X ^ 9 - X ^ 8 + X ^ 7 - X ^ 6 + X ^ 3 +
        2 * X ^ 2 + X + 1) : PowerSeries ℤ) := by
  sorry
end OMA.S_oeis_a247000
