import Mathlib.Tactic

/-! Equal-weight adjacent factors in binary words with paired letters. -/
namespace AbelianSliding

def mass (f : ℕ → ℤ) (k i : ℕ) : ℤ := f (i+k) - f i
def imbalance (f : ℕ → ℤ) (k i : ℕ) : ℤ := mass f k (i+k) - mass f k i

def BinaryPrefix (f : ℕ → ℤ) : Prop :=
  ∀ i, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + 1

lemma mass_bounds {f : ℕ → ℤ} (hb : BinaryPrefix f) (k i : ℕ) :
    0 ≤ mass f k i ∧ mass f k i ≤ (k : ℤ) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    have h := hb (i+k)
    simp only [mass, Nat.add_succ, Nat.add_zero, Nat.cast_succ] at *
    omega

lemma imbalance_step {f : ℕ → ℤ} (hb : BinaryPrefix f) (k i : ℕ) :
    -2 ≤ imbalance f k (i+1) - imbalance f k i ∧
    imbalance f k (i+1) - imbalance f k i ≤ 2 := by
  have h := hb i
  have h' := hb (i+k)
  have h'' := hb (i+k+k)
  simp only [imbalance, mass]
  rw [show i+1+k = i+k+1 by omega, show i+k+1+k = i+k+k+1 by omega]
  omega

lemma even_imbalance {f : ℕ → ℤ} (he : ∀ j, f (2*j) % 2 = 0) (k j : ℕ) :
    imbalance f k (2*j) % 2 = 0 := by
  have h₀ := he j
  have h₁ := he (j+k)
  rw [show 2*(j+k) = 2*j+k+k by omega] at h₁
  unfold imbalance mass
  omega

lemma sign_step {f : ℕ → ℤ} (hb : BinaryPrefix f)
    (he : ∀ j, f (2*j) % 2 = 0) {k i : ℕ}
    (h₀ : imbalance f k i ≠ 0) (h₁ : imbalance f k (i+1) ≠ 0) :
    (0 < imbalance f k i ↔ 0 < imbalance f k (i+1)) := by
  have h := imbalance_step hb k i
  rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
  · have hj' : i = 2*j := by omega
    have he' := even_imbalance he k j
    rw [← hj'] at he'
    omega
  · have hj' : i+1 = 2*(j+1) := by omega
    have he' := even_imbalance he k (j+1)
    rw [← hj'] at he'
    omega

/-- A window with no zero must have a crossing between successive starts. -/
lemma window_of_no_crossing {f : ℕ → ℤ} (hb : BinaryPrefix f) (k : ℕ)
    (cross : ∀ i < k*k, imbalance f k i ≠ 0 → imbalance f k (i+1) ≠ 0 →
      (0 < imbalance f k i ↔ 0 < imbalance f k (i+1))) :
    ∃ i ≤ k*k, mass f k (i+k) = mass f k i := by
  by_contra! h
  have hn (i : ℕ) (hi : i ≤ k*k) : imbalance f k i ≠ 0 := by
    have := h i hi
    unfold imbalance
    omega
  have hs (i : ℕ) (hi : i ≤ k*k) :
      0 < imbalance f k i ↔ 0 < imbalance f k 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (cross i (by omega) (hn i (by omega)) (hn (i+1) hi)).symm.trans (ih (by omega))
  have step (j : ℕ) (hj : j ≤ k) := hs (j*k) (Nat.mul_le_mul_right k hj)
  by_cases pos : 0 < imbalance f k 0
  · have grow (j : ℕ) (hj : j ≤ k+1) : (j : ℤ) ≤ mass f k (j*k) := by
      induction j with
      | zero => simpa using (mass_bounds hb k 0).1
      | succ j ih =>
        have hprev := ih (by omega)
        have hnext := (step j (by omega)).2 pos
        simp only [imbalance, Nat.succ_mul, Nat.cast_succ] at *
        omega
    have hlast := grow (k+1) (le_refl _)
    have hmax := (mass_bounds hb k ((k+1)*k)).2
    omega

  · have fall (j : ℕ) (hj : j ≤ k+1) : mass f k (j*k) ≤ (k : ℤ) - j := by
      induction j with
      | zero => simpa using (mass_bounds hb k 0).2
      | succ j ih =>
        have hprev := ih (by omega)
        have hnext := mt (step j (by omega)).1 pos
        have hnz := hn (j*k) (Nat.mul_le_mul_right k (by omega))
        simp only [imbalance, Nat.succ_mul, Nat.cast_succ] at *
        omega
    have hlast := fall (k+1) (le_refl _)
    have hmin := (mass_bounds hb k ((k+1)*k)).1
    omega

/-- The first k(k+2) letters contain equal-weight adjacent k-blocks. -/
theorem quadratic_window {f : ℕ → ℤ} (hb : BinaryPrefix f)
    (he : ∀ j, f (2*j) % 2 = 0) (k : ℕ) :
    ∃ i ≤ k*k, mass f k (i+k) = mass f k i :=
  window_of_no_crossing hb k (fun _ _ => sign_step hb he)

def bit (f : ℕ → ℤ) (i : ℕ) := f (i+1) - f i

/-- If a half-length k+1 is missing, the word contains x U y V x
with x ≠ y and U,V equal-weight blocks of length k. -/
theorem interrupted_square {f : ℕ → ℤ} (hb : BinaryPrefix f) (k : ℕ)
    (missing : ∀ i ≤ (k+1)*(k+1), mass f (k+1) (i+(k+1)) ≠ mass f (k+1) i) :
    ∃ i < (k+1)*(k+1), bit f i = bit f (i+(k+1)+(k+1)) ∧
      bit f i ≠ bit f (i+(k+1)) ∧ mass f k (i+1) = mass f k (i+(k+1)+1) := by
  by_contra! no
  apply (not_exists.mpr fun i h => missing i h.1 h.2)
    (window_of_no_crossing hb (k+1) ?_)
  intro i hi hn₀ hn₁
  have avoid := no i hi
  have h₀ := hb i
  have h₁ := hb (i+(k+1))
  have h₂ := hb (i+(k+1)+(k+1))
  simp only [imbalance, mass, bit] at *
  rw [show i+1+(k+1) = i+(k+1)+1 by omega,
      show i+(k+1)+1+(k+1) = i+(k+1)+(k+1)+1 by omega] at *
  have a : i+1+k = i+(k+1) := by omega
  have b : i+(k+1)+1+k = i+(k+1)+(k+1) := by omega
  rw [a,b] at avoid
  omega

/-- In a periodic stream the start can be chosen in its first period. -/
theorem periodic_window {f : ℕ → ℤ} (hb : BinaryPrefix f)
    (he : ∀ j, f (2*j) % 2 = 0) {p : ℕ} (hp : 0 < p) {c : ℤ}
    (hper : ∀ i, f (i+p) = f i + c) (k : ℕ) :
    ∃ i < p, mass f k (i+k) = mass f k i := by
  obtain ⟨j, hjbound, hj⟩ := quadratic_window hb he k
  clear hjbound
  have hm (a : ℕ) : mass f k (a+p) = mass f k a := by
    unfold mass
    rw [show a+p+k = (a+k)+p by omega, hper, hper]
    omega
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hsmall : j < p
    · exact ⟨j, hsmall, hj⟩
    · have hdec : j-p < j := by omega
      apply ih (j-p) hdec
      rw [← hm ((j-p)+k), ← hm (j-p)]
      simpa only [show j-p+p = j by omega, show j-p+k+p = j+k by omega] using hj

end AbelianSliding
