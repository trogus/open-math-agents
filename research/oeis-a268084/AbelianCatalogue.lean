import AbelianSliding
import OMAStatements.S_oeis_a268084

namespace AbelianSliding

open OMA.S_oeis_a268084

def segment (w : ℕ → Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => segment w i n ++ [w (i+n)]

@[simp] lemma seg_len (w i n) : (segment w i n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [segment, ih]

lemma seg_add (w i a b) :
    segment w i (a+b) = segment w i a ++ segment w (i+a) b := by
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    change segment w i (a+b) ++ [w (i+(a+b))] =
      segment w i a ++ (segment w (i+a) b ++ [w ((i+a)+b)])
    rw [ih, Nat.add_assoc, List.append_assoc]

def weight (w : ℕ → Bool) (i : ℕ) : ℤ := (segment w 0 i).count true

lemma weight_step (w i) : weight w (i+1) = weight w i + (if w i then 1 else 0) := by
  cases h : w i <;> simp [weight, segment, h]

lemma weight_binary (w) : BinaryPrefix (weight w) := by
  intro i
  rw [weight_step]
  split <;> omega

lemma weight_paired {w : ℕ → Bool} (pair : ∀ j, w (2*j) = w (2*j+1)) (j : ℕ) :
    weight w (2*j) % 2 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega, weight_step, weight_step, ← pair j]
    split <;> omega

lemma weight_mass (w i k) : mass (weight w) k i = ((segment w i k).count true : ℤ) := by
  simp [mass, weight, seg_add, List.count_append]

lemma weight_period {w : ℕ → Bool} {p : ℕ} (per : ∀ i, w (i+p) = w i) (i : ℕ) :
    weight w (i+p) = weight w i + weight w p := by
  induction i with
  | zero => simp [weight,segment]
  | succ i ih =>
    rw [show i+1+p = i+p+1 by omega, weight_step, ih, weight_step w i, per]
    omega

private lemma count_total (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

theorem factor_of_mass {w : ℕ → Bool} {i k n : ℕ} (hk : 0 < k) (hi : i+2*k ≤ n)
    (h : mass (weight w) k (i+k) = mass (weight w) k i) :
    segment w i (2*k) ∈ abSq (segment w 0 n) := by
  have hcnt : (segment w i k).count true = (segment w (i+k) k).count true := by
    simp only [weight_mass] at h
    exact_mod_cast h.symm
  have hp : (segment w i k).Perm (segment w (i+k) k) := by
    apply List.perm_iff_count.mpr
    intro b
    cases b with
    | true => exact hcnt
    | false =>
      have a := count_total (segment w i k)
      have b := count_total (segment w (i+k) k)
      simp only [seg_len] at a b
      omega
  constructor
  · refine ⟨segment w 0 i, segment w (i+2*k) (n-(i+2*k)), ?_⟩
    have decomp := seg_add w 0 (i+2*k) (n-(i+2*k))
    rw [show i+2*k+(n-(i+2*k))=n by omega, seg_add w 0 i (2*k)] at decomp
    simpa [List.append_assoc] using decomp.symm
  · refine ⟨k, hk, seg_len .., ?_⟩
    rw [show 2*k=k+k by omega, seg_add]
    rw [List.take_left' (seg_len w i k), List.drop_left' (seg_len w i k)]
    exact hp

private lemma finite_squares (v : List Bool) : (abSq v).Finite := by
  apply (v.sublists.toFinset.finite_toSet).subset
  intro u h
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_sublists]
  exact h.1.sublist

/-- The lower bounds use the catalogue's actual counts of factors and multisets. -/
theorem periodic_catalogue {w : ℕ → Bool} {p n : ℕ} (hp : 0 < p) (hsize : p ≤ n/2+1)
    (pair : ∀ j, w (2*j) = w (2*j+1)) (per : ∀ i, w (i+p) = w i) :
    n/4 ≤ numNonequiv (segment w 0 n) ∧ n/4 ≤ numDistinct (segment w 0 n) := by
  classical
  have get (j : Fin (n/4)) :
      ∃ u ∈ abSq (segment w 0 n), u.length = 2*(j.val+1) := by
    obtain ⟨i, hi, h⟩ := periodic_window (weight_binary w) (weight_paired pair) hp
      (weight_period per) (j.val+1)
    have hj := j.isLt
    exact ⟨_, factor_of_mass (by omega) (by omega) h, seg_len ..⟩
  choose u hu hlen using get
  let m (j : Fin (n/4)) : Multiset Bool := u j
  have hm : Set.InjOn m Set.univ := by
    intro i _ j _ e
    have hh := congrArg Multiset.card e
    change (u i).length = (u j).length at hh
    rw [hlen, hlen] at hh
    apply Fin.ext
    omega
  have finite := finite_squares (segment w 0 n)
  have lower := Set.ncard_le_ncard_of_injOn m
    (t := ((↑) : List Bool → Multiset Bool) '' abSq (segment w 0 n))
    (fun j _ => ⟨u j, hu j, rfl⟩) hm (finite.image _)
  have hm' : n/4 ≤ numNonequiv (segment w 0 n) := by
    simpa [numNonequiv] using lower
  exact ⟨hm', hm'.trans (Set.ncard_image_le finite)⟩

end AbelianSliding
