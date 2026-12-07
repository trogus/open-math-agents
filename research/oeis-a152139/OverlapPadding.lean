import OverlapBoundary
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! A logarithmic middle length is enough for the boundary reduction.
One chooses the two middles in order. Each prohibited small shift fixes the
whole middle of the word being chosen. -/
namespace OverlapBoundary
open Classical

abbrev Block (L : ℕ) := Fin L → Fin 4

theorem avoid_blocks {k L : ℕ} (hc : 3*k < 2^L)
    (c d : Fin 4) (hne : c ≠ d) (bad : Fin 3 × Fin k → Block L) :
    ∃ u : Block L, (∀ j, u j = c ∨ u j = d) ∧ ∀ s, u ≠ bad s := by
  classical
  let decode (w : Block L) (j : Fin L) : Bool := decide (w j = d)
  have ex : ∃ b : Fin L → Bool, ∀ s, decode (bad s) ≠ b := by
    by_contra! h
    have onto : Function.Surjective (fun s => decode (bad s)) := h
    have hcard := Fintype.card_le_of_surjective _ onto
    simp [Fintype.card_prod, Nat.not_le_of_lt hc] at hcard
  obtain ⟨b,hb⟩ := ex
  let u : Block L := fun j => if b j then d else c
  have inv : decode u = b := by
    funext j
    cases hj : b j <;> simp [u,decode,hj,hne]
  refine ⟨u,fun j => ?_,fun s h => hb s (h ▸ inv)⟩
  cases hj : b j <;> simp [u,hj]

def assemble {L : ℕ} (k : ℕ) (v : Words (Fin 4)) (i : Bool) (u : Block L)
    (t : ℕ) : Fin 4 :=
  if t < k then v i t else if h : t-k < L then u ⟨t-k,h⟩
  else v i (k+1+(t-(k+L)))

theorem middle {k L : ℕ} (v : Words (Fin 4)) (i) (u : Block L) (j : Fin L) :
    assemble k v i u (k+j) = u j := by simp [assemble]

theorem periodic_mod {w : ℕ → Fin 4} {s n : ℕ} (hs : 0 < s)
    (per : ∀ j, j < n-s → w (s+j) = w j) (t : ℕ) (ht : t < n) :
    w t = w (t % s) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t < s
    · rw [Nat.mod_eq_of_lt small]
    · have eq := per (t-s) (by omega)
      rw [show s+(t-s) = t by omega] at eq
      calc
        w t = w (t-s) := eq
        _ = w ((t-s)%s) := ih (t-s) (by omega) (by omega)
        _ = w (t%s) := by rw [← Nat.mod_eq_sub_mod (by omega : s ≤ t)]

theorem diagonal_forces {k L s : ℕ} (hs : 0 < s) (hsk : s < k)
    (v : Words (Fin 4)) (i : Bool) (u : Block L)
    (h : ∀ j, j < 2*k+L-s → assemble k v i u (s+j) = assemble k v i u j) :
    u = fun t : Fin L => v i ((k+(t:ℕ))%s) := by
  funext t
  rw [← middle (k:=k) v i u t, periodic_mod (n:=2*k+L) hs h (k+t) (by omega)]
  have lt : (k+(t:ℕ))%s < k := lt_trans (Nat.mod_lt _ hs) hsk
  simp [assemble,lt]

def badBlock {L k : ℕ} (v : Words (Fin 4)) (i : Bool) (other : ℕ → Fin 4)
    (p : Fin 3 × Fin k) : Block L :=
  fun t => if p.1 = 0 then v i ((k+t)%p.2.val)
    else if p.1 = 1 then other (k+t+p.2.val) else other (k+t-p.2.val)

theorem logarithmic_padding {k L : ℕ} (hk : 0 < k) (bound : 3*k < 2^L)
    (v : Words (Fin 4)) : ∃ w : Words (Fin 4), different (2*k+L) w ∧
      (∀ i j l, l ≤ k → (overlap (2*k+L) w i j l ↔ overlap (2*k+1) v i j l)) ∧
      ∀ i j l, k < l → l < 2*k+L → ¬ overlap (2*k+L) w i j l := by
  have hL : 0 < L := by
    by_contra! he
    have : L = 0 := by omega
    simp [this] at bound
    omega
  obtain ⟨c,d,hcd,hc₀,hc₁,hd₀,hd₁⟩ := spare (v false 0) (v true 0)
  obtain ⟨u,hu,un⟩ := avoid_blocks bound c d hcd (badBlock (L:=L) v false (fun _ => c))
  let x := assemble k v false u
  obtain ⟨z,hz,zn⟩ := avoid_blocks bound c d hcd (badBlock (L:=L) v true x)
  let w : Words (Fin 4) := fun i => if i then assemble k v true z else x
  have front (i : Bool) (t : ℕ) (ht : t < k) : w i t = v i t := by
    cases i <;> simp [w,x,assemble,ht]
  have back (i : Bool) (t : ℕ) (ht : k+L ≤ t) :
      w i t = v i (k+1+(t-(k+L))) := by
    cases i <;> simp [w,x,assemble,show ¬t < k by omega,show ¬ t-k < L by omega]
  have mid (i : Bool) (t : ℕ) (h₁ : k ≤ t) (h₂ : t < k+L) :
      w i t = c ∨ w i t = d := by
    have h₃ : t-k < L := by omega
    cases i
    · simpa [w,x,assemble,h₃,show ¬t<k by omega] using hu ⟨t-k,h₃⟩
    · simpa [w,x,assemble,h₃,show ¬t<k by omega] using hz ⟨t-k,h₃⟩
  have hx (t : Fin L) : w false (k+t) = u t := by simpa [w,x] using middle (k:=k) v false u t
  have hy (t : Fin L) : w true (k+t) = z t := by simpa [w] using middle (k:=k) v true z t
  refine ⟨w,?_,?_,?_⟩
  · by_contra! h
    unfold different at h
    push Not at h
    apply zn (1,⟨0,hk⟩)
    funext t
    simpa [badBlock,← hy t,w] using (h (k+t) (by omega)).symm
  · intro i j l hl
    have eq (t : ℕ) (ht : t < l) : w i (2*k+L-l+t) = v i (2*k+1-l+t) := by
      rw [back i _ (by omega)]
      congr 1
      omega
    constructor <;> intro h t ht <;>
      simpa only [eq t ht,front j t (by omega)] using h t ht
  · intro i j l hl hp ov
    let s := 2*k+L-l
    have hs : 0 < s := by dsimp [s]; omega
    have hlen : l = 2*k+L-s := by dsimp [s]; omega
    have per (t : ℕ) (ht : t < 2*k+L-s) : w i (s+t) = w j t := ov t (hlen ▸ ht)
    by_cases hsk : s < k
    · let a : Fin k := ⟨s,hsk⟩
      cases i <;> cases j
      · apply un (0,a)
        exact diagonal_forces hs hsk v false u per
      · apply zn (1,a)
        funext t
        have e := (per (k+t) (by omega)).symm
        simpa [hy t,badBlock,a,w,Nat.add_comm s] using e
      · apply zn (2,a)
        funext t
        have e := per (k+t-s) (by omega)
        rw [show s+(k+t-s)=k+t by omega,hy t] at e
        simpa [badBlock,a,w] using e
      · apply zn (0,a)
        exact diagonal_forces hs hsk v true z per
    · have hfit : s < k+L := by dsimp [s]; omega
      have e := per 0 (by omega)
      rw [Nat.add_zero,front j 0 hk] at e
      rcases mid i s (by omega) hfit with hc|hd
      · rw [hc] at e
        cases j <;> contradiction
      · rw [hd] at e
        cases j <;> contradiction

#print axioms logarithmic_padding

theorem logarithmic_reduction {α} {k L : ℕ} (hk : 0 < k) (bound : 3*k < 2^L)
    (w : Words α) (hw : different (2*k+L) w)
    (short : ∀ i j l, k < l → l < 2*k+L → ¬ overlap (2*k+L) w i j l)
    (smaller : fourAt (2*k+1)) :
    ∃ z : Words (Fin 4), different (2*k+L) z ∧ sameProfile (2*k+L) w z := by
  have hex := hw
  obtain ⟨t,_,ne⟩ := hex
  let tag : Bool → α := fun i => w i t
  have ht : different (2*k+1) (trim (2*k+L) k w tag) :=
    ⟨k, by omega, by simpa [trim,tag] using ne⟩
  obtain ⟨v,_,hv⟩ := smaller α _ ht
  obtain ⟨z,hz,hshort,hlong⟩ := logarithmic_padding hk bound v
  refine ⟨z,hz,?_⟩
  intro i j l hl hln
  by_cases hi : l ≤ k
  · exact (trim_short (by omega) hi w tag i j).symm |>.trans
      ((hv i j l hl (by omega)).trans (hshort i j l hi).symm)
  · by_cases he : l = 2*k+L
    · subst l
      exact (full hw i j).trans (full hz i j).symm
    · exact iff_of_false (short i j l (by omega) (by omega))
        (hlong i j l (by omega) (by omega))

#print axioms logarithmic_reduction

-- It suffices to handle profiles that contain a long proper match for
-- every admissible cut. This uses the reduction by strong induction.
theorem all_of_long_overlap_cases
    (dense : ∀ n (α : Type) (w : Words α), different n w →
      (∀ k L, 0 < k → n = 2*k+L → 3*k < 2^L →
        ∃ i j l, k < l ∧ l < n ∧ overlap n w i j l) →
      ∃ z : Words (Fin 4), different n z ∧ sameProfile n w z) :
    ∀ n, fourAt n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α w diff
    by_cases long : ∀ k L, 0 < k → n = 2*k+L → 3*k < 2^L →
        ∃ i j l, k < l ∧ l < n ∧ overlap n w i j l
    · exact dense n α w diff long
    · push Not at long
      obtain ⟨k,L,hk,rfl,bound,short⟩ := long
      have enough : 1 < L := by
        by_contra! no
        have he : L = 0 ∨ L = 1 := by omega
        rcases he with rfl|rfl <;> simp at bound <;> omega
      exact logarithmic_reduction hk bound w diff short (ih _ (by omega))

#print axioms all_of_long_overlap_cases
end OverlapBoundary
