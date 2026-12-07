import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-! A length reduction for Leopardi's four-letter correlation conjecture.
Only positions below the stated length are read. The overlap length is
the word length minus the shift in the registered correlation definition. -/
namespace OverlapBoundary

abbrev Words (α : Type) := Bool → ℕ → α

def overlap {α} (n : ℕ) (w : Words α) (i j : Bool) (l : ℕ) : Prop :=
  ∀ t, t < l → w i (n - l + t) = w j t

def different {α} (n : ℕ) (w : Words α) : Prop :=
  ∃ t < n, w false t ≠ w true t

def sameProfile {α β} (n : ℕ) (w : Words α) (v : Words β) : Prop :=
  ∀ i j l, 0 < l → l ≤ n → (overlap n w i j l ↔ overlap n v i j l)

def fourAt (n : ℕ) : Prop :=
  ∀ (α : Type) (w : Words α), different n w →
    ∃ v : Words (Fin 4), different n v ∧ sameProfile n w v

def trim {α} (n k : ℕ) (w : Words α) (tag : Bool → α) : Words α :=
  fun i t => if t < k then w i t else if t = k then tag i
    else w i (n - k + (t - (k+1)))

theorem trim_short {α} {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ k)
    (w : Words α) (tag : Bool → α) (i j : Bool) :
    overlap (2*k+1) (trim n k w tag) i j l ↔ overlap n w i j l := by
  unfold overlap
  have eq (t : ℕ) (ht : t < l) :
      trim n k w tag i (2*k+1-l+t) = w i (n-l+t) := by
    have h₁ : ¬ 2*k+1-l+t < k := by omega
    have h₂ : 2*k+1-l+t ≠ k := by omega
    simp only [trim, if_neg h₁, if_neg h₂]
    congr 1
    omega
  have pre (t : ℕ) (ht : t < l) : trim n k w tag j t = w j t := by
    simp [trim, show t < k by omega]
  constructor <;> intro h t ht <;> simpa only [eq t ht, pre t ht] using h t ht

theorem spare (a b : Fin 4) :
    ∃ c d : Fin 4, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
  decide +revert

-- The first and last k symbols come from a shorter four-letter realization.
-- The middle begins with c followed by at least k-1 copies of d. Its final
-- symbol distinguishes the two words, even when both ends are identical.
def stretch (n k : ℕ) (v : Words (Fin 4)) (c d : Fin 4) : Words (Fin 4) :=
  fun i t => if t < k then v i t else if n-k ≤ t then v i (k+1+(t-(n-k)))
    else if t = k then c else if t+1 = n-k ∧ i = true then c else d

theorem stretch_short {n k l : ℕ} (hn : 3*k+1 ≤ n) (hl : l ≤ k)
    (v : Words (Fin 4)) (c d : Fin 4) (i j : Bool) :
    overlap n (stretch n k v c d) i j l ↔ overlap (2*k+1) v i j l := by
  unfold overlap
  have eq (t : ℕ) (ht : t < l) :
      stretch n k v c d i (n-l+t) = v i (2*k+1-l+t) := by
    simp only [stretch, if_neg (show ¬ n-l+t < k by omega),
      if_pos (show n-k ≤ n-l+t by omega)]
    congr 1
    omega
  have pre (t : ℕ) (ht : t < l) : stretch n k v c d j t = v j t := by
    simp [stretch, show t < k by omega]
  constructor <;> intro h t ht <;> simpa only [eq t ht, pre t ht] using h t ht

theorem stretch_long {n k l : ℕ} (hk : 0 < k) (hn : 3*k+1 ≤ n)
    (hl : k < l) (hp : l < n) (v : Words (Fin 4)) (c d : Fin 4)
    (hcd : c ≠ d) (hc : ∀ i, c ≠ v i 0) (hd : ∀ i, d ≠ v i 0)
    (i j : Bool) : ¬ overlap n (stretch n k v c d) i j l := by
  intro h
  by_cases mid : k ≤ n-l
  · have he := h 0 (by omega)
    simp only [Nat.add_zero, stretch, if_neg (show ¬ n-l < k by omega),
      if_neg (show ¬ n-k ≤ n-l by omega), if_pos hk] at he
    split at he
    · exact hc j he
    · split at he
      · exact hc j he
      · exact hd j he
  · have he := h k hl
    simp only [stretch, if_neg (show ¬ n-l+k < k by omega),
      if_neg (show ¬ n-k ≤ n-l+k by omega), if_neg (show n-l+k ≠ k by omega),
      if_neg (show ¬ (n-l+k+1 = n-k ∧ i = true) by omega),
      lt_irrefl, if_false, if_neg (show ¬ n-k ≤ k by omega)] at he
    exact hcd he.symm

theorem stretch_different {n k : ℕ} (hk : 0 < k) (hn : 3*k+1 ≤ n)
    (v : Words (Fin 4)) (c d : Fin 4) (hcd : c ≠ d) :
    different n (stretch n k v c d) := by
  refine ⟨n-k-1, by omega, ?_⟩
  simp [stretch, show ¬ n-k-1 < k by omega, show ¬ n-k ≤ n-k-1 by omega,
    show n-k-1 ≠ k by omega, show n-k-1+1 = n-k by omega, Ne.symm hcd]

theorem full {α} {n : ℕ} {w : Words α} (h : different n w) (i j : Bool) :
    overlap n w i j n ↔ i = j := by
  rcases h with ⟨t,ht,ne⟩
  cases i <;> cases j <;> simp [overlap]
  · exact ⟨t,ht,ne⟩
  · exact ⟨t,ht,Ne.symm ne⟩

theorem short_overlap_reduction {α} {n k : ℕ} (hk : 0 < k) (hn : 3*k+1 ≤ n)
    (w : Words α) (hw : different n w)
    (short : ∀ i j l, k < l → l < n → ¬ overlap n w i j l)
    (smaller : fourAt (2*k+1)) :
    ∃ v : Words (Fin 4), different n v ∧ sameProfile n w v := by
  have hex := hw
  obtain ⟨t,_,ne⟩ := hex
  let tag : Bool → α := fun i => w i t
  have ht : different (2*k+1) (trim n k w tag) :=
    ⟨k, by omega, by simpa [trim,tag] using ne⟩
  obtain ⟨v,_,hv⟩ := smaller α _ ht
  obtain ⟨c,d,hcd,hc₀,hc₁,hd₀,hd₁⟩ := spare (v false 0) (v true 0)
  have hc (i : Bool) : c ≠ v i 0 := by cases i <;> assumption
  have hd (i : Bool) : d ≠ v i 0 := by cases i <;> assumption
  have diff := stretch_different hk hn v c d hcd
  refine ⟨stretch n k v c d,diff,?_⟩
  intro i j l hl hln
  by_cases hi : l ≤ k
  · exact (trim_short (by omega) hi w tag i j).symm |>.trans
      ((hv i j l hl (by omega)).trans (stretch_short hn hi v c d i j).symm)
  · by_cases he : l = n
    · subst l
      exact (full hw i j).trans (full diff i j).symm
    · exact iff_of_false (short i j l (by omega) (by omega))
        (stretch_long hk hn (by omega) (by omega) v c d hcd hc hd i j)

#print axioms short_overlap_reduction
end OverlapBoundary
