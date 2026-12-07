import Mathlib.Tactic

/-! The integer midpoint test used in the abelian-square run algorithm. -/
namespace AbelianRunIntervals

structure Interval where
  lo : ℤ
  hi : ℤ
  ordered : lo ≤ hi

def inside (a : Interval) (x : ℤ) : Prop := a.lo ≤ x ∧ x ≤ a.hi

def twiceLower (a b c : Interval) : ℤ :=
  max 0 (max (2*(b.lo-a.hi)) (max (2*(c.lo-b.hi)) (c.lo-a.hi)))

def twiceUpper (a b c : Interval) : ℤ :=
  min (2*(b.hi-a.lo)) (min (2*(c.hi-b.lo)) (c.hi-a.lo))

/-- The integer interval intersection loses no lattice points. -/
theorem run_test (a b c : Interval) (v : ℤ) :
    (0 ≤ v ∧ ∃ m : ℤ, inside a (m-v) ∧ inside b m ∧ inside c (m+v)) ↔
    twiceLower a b c ≤ 2*v ∧ 2*v ≤ twiceUpper a b c := by
  unfold inside twiceLower twiceUpper
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hv, m, hm⟩
    omega
  · intro h
    refine ⟨by omega, max (a.lo+v) (max b.lo (c.lo-v)), ?_⟩
    have ha := a.ordered
    have hb := b.ordered
    have hc := c.ordered
    omega

/-- For a horizontal segment with fixed half-grid ordinate, count the
integer coordinates strictly inside one elementary grid edge after dilation. -/
theorem open_edge_odd (a : ℤ) (m : ℕ) :
    (((2*(m:ℤ)+1)*(a+1)-1)/2 - ((2*(m:ℤ)+1)*a)/2) = m := by
  have h₁ : (2*(m:ℤ)+1)*(a+1)-1 = 2*((m:ℤ)*a+m)+a := by ring
  have h₂ : (2*(m:ℤ)+1)*a = 2*((m:ℤ)*a)+a := by ring
  rw [h₁,h₂]
  omega

theorem open_edge_even (a : ℤ) (m : ℕ) :
    ((2*(m:ℤ)*(a+1)-1)/2 - (2*(m:ℤ)*a)/2) = (m:ℤ)-1 := by
  have h₁ : 2*(m:ℤ)*(a+1)-1 = 2*((m:ℤ)*a+m)-1 := by ring
  have h₂ : 2*(m:ℤ)*a = 2*((m:ℤ)*a) := by ring
  rw [h₁,h₂]
  omega

end AbelianRunIntervals
