import OMAStatements.S_arxiv_1805_10646
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
/- SPDX-License-Identifier: Apache-2.0
Adapted from the binary statement by pyaf and the binary proof by DrSubspace with Codex.
Original: https://github.com/lefttosolve2/open-math-agents/pull/17874
Arbitrary-alphabet result and formalization by trogus with Codex, 7 December 2026. -/

import Mathlib.Data.Set.Card
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Three-arm palindrome counts over arbitrary alphabets

The binary statement was contributed by pyaf and its Lean proof by DrSubspace
with Codex (Apache-2.0, lefttosolve2/open-math-agents PR 17874).
This file adapts the word lemmas and the binary attaining construction from
that proof. The unrestricted extension was developed for trogus with Codex.
-/

namespace Starlike
variable {α : Type*} [DecidableEq α]

def leafPaths (x y z : List α) : List (List α) :=
  [x.reverse ++ y, x.reverse ++ z, y.reverse ++ z]

def palindromes (x y z : List α) : Set (List α) :=
  {p | p ≠ [] ∧ p.reverse = p ∧ ∃ w ∈ leafPaths x y z, p <:+: w}

private abbrev zeros (n : ℕ) := List.replicate n false
private abbrev ones (n : ℕ) := List.replicate n true
private def block (a b c : ℕ) := zeros a ++ (ones b ++ zeros c)

/-- Every factor of a three-run word is a (possibly truncated) three-run word. -/
private lemma factor_block {w : List Bool} {a b c : ℕ} (hb : 0 < b)
    (h : w <:+: block a b c) :
    ∃ i j l, w = block i j l ∧ i ≤ a ∧ j ≤ b ∧ l ≤ c ∧
      (0 < i → 0 < l → j = b) ∧ (j = 0 → i = 0 ∨ l = 0) := by
  obtain ⟨pre, post, he⟩ := h
  have he' : ((block a b c).drop pre.length).take w.length = w := by
    rw [← he, List.append_assoc, List.drop_append_length, List.take_append_length]
  simp only [block, List.drop_append, List.take_append, List.drop_replicate,
    List.take_replicate, List.length_replicate] at he'
  exact ⟨_, _, _, he'.symm, by omega, by omega, by omega, by omega, by omega⟩

private lemma first_one (a b c : ℕ) : (block a (b+1) c).idxOf true = a := by
  induction a with
  | zero => simp [block, List.replicate_succ]
  | succ a ih =>
    change (false :: block a (b+1) c).idxOf true = a+1
    simp [ih]

private lemma symmetric_flanks {i j l : ℕ} (hj : 0 < j)
    (h : (block i j l).reverse = block i j l) : i = l := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hh : block l (b+1) i = block i (b+1) l := by
    simpa [block, List.append_assoc] using h
  have := congrArg (List.idxOf true) hh
  simpa [first_one] using this.symm

private abbrev Index (t : ℕ) := (Fin (t+2) ⊕ Fin (t+2)) ⊕ (Fin (t+1) ⊕ Fin (t+1))

private def encode {t : ℕ} : Index t → List Bool
  | .inl (.inl i) => zeros (i.val+1)
  | .inl (.inr i) => block i 1 i
  | .inr (.inl i) => block i 2 i
  | .inr (.inr i) => block i 3 i

private lemma encode_inj (t : ℕ) : Function.Injective (@encode t) := by
  rintro ((i|i)|(i|i)) ((h|h)|(h|h)) eqn <;>
    have h₁ := congrArg (List.count true) eqn <;>
    have h₂ := congrArg List.length eqn <;>
    simp [encode, block, List.count_replicate] at h₁ h₂ <;>
    simp_all <;> apply Fin.ext <;> omega

private def x (t : ℕ) := zeros (t+2)
private def y (t : ℕ) := ones 1 ++ zeros (t+1)
private def z (t : ℕ) := ones 2 ++ zeros t

private lemma paths (t : ℕ) : leafPaths (x t) (y t) (z t) =
    [block (t+2) 1 (t+1), block (t+2) 2 t, block (t+1) 3 t] := by
  simp [leafPaths,x,y,z,block,List.append_assoc]
  rfl

private lemma block_infix {i a b c : ℕ} (ha : i ≤ a) (hc : i ≤ c) :
    block i b i <:+: block a b c := by
  refine ⟨zeros (a-i), zeros (c-i), ?_⟩
  simp only [block, List.append_assoc]
  rw [← List.append_assoc (zeros _), ← List.replicate_add, show a-i+i=a by omega,
    ← List.replicate_add, show i+(c-i)=c by omega]

private lemma classify {p : List Bool} {t a b c : ℕ} (ha : a ≤ t+2) (hc : c ≤ t+1)
    (hb : 0 < b) (hb' : b ≤ 3) (hs : b = 1 ∨ c ≤ t)
    (hne : p ≠ []) (hp : p.reverse = p) (h : p <:+: block a b c) :
    p ∈ Set.range (@encode t) := by
  obtain ⟨i,j,l, rfl, hi,hj,hl, hm, he⟩ := factor_block hb h
  by_cases h0 : j = 0
  · subst j
    have hh : block i 0 l = zeros (i+l) := by simp [block]
    have hsum : 0 < i+l := by
      by_contra! h
      rw [hh, show i+l=0 by omega] at hne
      exact hne rfl
    refine ⟨.inl (.inl ⟨i+l-1, by rcases he rfl with h|h <;> omega⟩), ?_⟩
    simp only [encode, hh, show i+l-1+1=i+l by omega]
  have hil := symmetric_flanks (by omega : 0 < j) hp
  subst l
  have hlim : 1 < j → i ≤ t := by
    intro hj'
    by_cases hi0 : i = 0
    · omega
    · have := hm (by omega) (by omega)
      omega
  have : j ≤ 3 := by omega
  interval_cases j
  all_goals first
    | contradiction
    | exact ⟨.inl (.inr ⟨i, by omega⟩), rfl⟩
    | exact ⟨.inr (.inl ⟨i, by have := hlim (by decide); omega⟩), rfl⟩
    | exact ⟨.inr (.inr ⟨i, by have := hlim (by decide); omega⟩), rfl⟩

private lemma encoded_pal (t : ℕ) (q : Index t) :
    encode q ∈ palindromes (x t) (y t) (z t) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases q with ((i|i)|(i|i)) <;> simp [encode,block]
  · rcases q with ((i|i)|(i|i)) <;> simp [encode,block,List.append_assoc] <;> rfl
  · rw [paths]
    rcases q with ((i|i)|(i|i))
    · refine ⟨block (t+2) 1 (t+1), by simp, ?_⟩
      apply List.infix_append_of_infix_left
      apply List.infix_replicate_iff.mpr
      simp [encode]
      omega
    · exact ⟨_, List.mem_cons_self, block_infix (by have := i.isLt; omega) (by have := i.isLt; omega)⟩
    · exact ⟨block (t+2) 2 t, by simp, block_infix (by have := i.isLt; omega) (by have := i.isLt; omega)⟩
    · exact ⟨block (t+1) 3 t, by simp, block_infix (by have := i.isLt; omega) (by have := i.isLt; omega)⟩

/-- The explicit construction of Glen, Simpson and Smyth attains the proposed maximum. -/
theorem attainable (n : ℕ) (hn : 2 ≤ n) :
    ∃ x y z : List Bool, x.length = n ∧ y.length = n ∧ z.length = n ∧
      (palindromes x y z).ncard = 4*n-2 := by
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2, by omega⟩
  refine ⟨x t, y t, z t, by simp [x], by simp [y], by simp [z]; omega, ?_⟩
  have he : palindromes (x t) (y t) (z t) = Set.range (@encode t) := by
    apply Set.Subset.antisymm
    · rintro p ⟨hn,hp,w,hw,hi⟩
      rw [paths] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl|rfl|rfl <;> apply classify (by omega) (by omega) (by decide)
        (by decide) (by omega) hn hp hi
    · rintro _ ⟨q,rfl⟩
      exact encoded_pal t q
  rw [he, Set.ncard_range_of_injective (encode_inj t)]
  simp [Index]
  omega

/-- Distinct nonempty palindromic factors of a word. -/
def pals (w : List α) : Finset (List α) :=
  w.sublists.toFinset.filter fun p => p ≠ [] ∧ p.reverse = p ∧ p <:+: w

@[simp] lemma mem_pals {p w : List α} :
    p ∈ pals w ↔ p ≠ [] ∧ p.reverse = p ∧ p <:+: w := by
  simp only [pals, Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
  exact ⟨And.right, fun h => ⟨h.2.2.sublist, h⟩⟩

lemma reverse_pals (w : List α) : pals w.reverse = pals w := by
  ext p
  simp only [mem_pals]
  constructor <;> rintro ⟨hp,hr,hi⟩ <;> refine ⟨hp,hr,?_⟩
  · simpa [hr] using List.reverse_infix.mpr hi
  · simpa [hr] using List.reverse_infix.mpr hi

lemma pals_mono {w v : List α} (h : w <:+: v) : pals w ⊆ pals v := by
  intro p hp
  obtain ⟨hne,hr,hi⟩ := mem_pals.mp hp
  exact mem_pals.mpr ⟨hne,hr,hi.trans h⟩

omit [DecidableEq α] in
lemma short_prefix {a : α} {u p q : List α}
    (h : p <:+ q) (hq : q <+: a::u) : p = q ∨ p <:+: u := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := hq
  cases s with
  | nil => exact Or.inl (by simpa using hs)
  | cons b bs =>
    rw [← hs] at ht
    exact Or.inr ⟨bs,t,by simpa using congrArg List.tail ht⟩

lemma one_new (a : α) (w : List α) :
    (pals (a::w) \ pals w).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have aux (p q : List α) (hp : p ∈ pals (a::w) \ pals w)
      (hq : q ∈ pals (a::w) \ pals w) (hlen : p.length ≤ q.length) : p = q := by
    have read (x : List α) (h : x ∈ pals (a::w) \ pals w) :
        x.reverse = x ∧ x <+: a::w ∧ ¬ x <:+: w := by
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨he,hr,hi⟩ := mem_pals.mp hp
      have hno : ¬ x <:+: w := fun hh => hn (mem_pals.mpr ⟨he,hr,hh⟩)
      exact ⟨hr, (List.infix_cons_iff.mp hi).resolve_right hno, hno⟩
    obtain ⟨hr,hpp,hn⟩ := read p hp
    obtain ⟨hs,hqq,_⟩ := read q hq
    have h := List.reverse_suffix.mpr (List.prefix_of_prefix_length_le hpp hqq hlen)
    rw [hr,hs] at h
    exact (short_prefix h hqq).resolve_right hn
  intro p hp q hq
  rcases le_total p.length q.length with h|h
  · exact aux p q hp hq h
  · exact (aux q p hq hp h).symm

lemma diff_triangle (A B C : Finset (List α)) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  apply (Finset.card_le_card (t := (A \ B) ∪ (B \ C)) ?_).trans (Finset.card_union_le ..)
  intro p hp
  simp only [Finset.mem_sdiff, Finset.mem_union] at *
  tauto

lemma extension (u v : List α) :
    (pals (u++v) \ pals v).card ≤ u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have h := diff_triangle (pals (a::(u++v))) (pals (u++v)) (pals v)
    have h₁ := one_new a (u++v)
    simp only [List.cons_append, List.length_cons]
    omega

lemma length_bound (w : List α) : (pals w).card ≤ w.length := by
  have h : pals ([] : List α) = ∅ := by ext p; simp; tauto
  simpa [h] using extension w []

/-- Palindromes on the path joining the leaves of two arms. -/
def pairPals (u v : List α) := pals (u.reverse ++ v)

lemma pair_symm (u v : List α) : pairPals u v = pairPals v u := by
  unfold pairPals
  rw [← reverse_pals (u.reverse ++ v)]
  simp

lemma tree_card (x y z : List α) :
    (palindromes x y z).ncard = (pairPals x y ∪ pairPals x z ∪ pairPals y z).card := by
  have h : palindromes x y z = (↑(pairPals x y ∪ pairPals x z ∪ pairPals y z) : Set _) := by
    ext p
    simp [palindromes,leafPaths,pairPals]
    tauto
  rw [h, Set.ncard_coe_finset]

/-- If the new arm repeats a prefix from either existing arm, its associated path
has already contributed the palindromes from the common prefix. -/
lemma shared_prefix {base other common u v : List α}
    (h : other = common ++ u) :
    (pairPals (common++v) base \ pairPals other base).card ≤ v.length := by
  subst other
  have hsub : pairPals common base ⊆ pairPals (common++u) base := by
    apply pals_mono
    simpa [List.append_assoc] using
      (List.infix_append_right (l₁ := u.reverse) (l₂ := common.reverse ++ base))
  have hdiff : pairPals (common++v) base \ pairPals (common++u) base ⊆
      pairPals (common++v) base \ pairPals common base := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨h₁,fun hc => h₂ (hsub hc)⟩
  apply (Finset.card_le_card hdiff).trans
  simpa [pairPals,List.append_assoc] using extension v.reverse (common.reverse++base)

/-- A common prefix with each of the other two arms saves one slot per letter. -/
theorem prefix_bound {x y z p q a b c d : List α}
    (hx : x = p ++ a) (hz : z = p ++ b) (hy : y = q ++ c) (hz' : z = q ++ d) :
    (palindromes x y z).ncard ≤ x.length + y.length + b.length + d.length := by
  have h₁ := shared_prefix (base := y) (v := b) hx
  have h₂ := shared_prefix (base := x) (v := d) hy
  rw [← hz, pair_symm z y] at h₁
  rw [← hz', pair_symm z x, pair_symm y x] at h₂
  have h₃ : (pairPals x y).card ≤ x.length+y.length := by
    simpa [pairPals] using length_bound (x.reverse++y)
  rw [tree_card]
  have hsub : pairPals x y ∪ pairPals x z ∪ pairPals y z ⊆
      pairPals x y ∪ (pairPals x z \ pairPals x y) ∪ (pairPals y z \ pairPals x y) := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_sdiff] at *
    tauto
  have h₄ := Finset.card_le_card hsub
  have h₅ := Finset.card_union_le (pairPals x y) (pairPals x z \ pairPals x y)
  have h₆ := Finset.card_union_le (pairPals x y ∪ (pairPals x z \ pairPals x y)) (pairPals y z \ pairPals x y)
  omega

lemma swap_first (x y z : List α) :
    (palindromes x y z).ncard = (palindromes y x z).ncard := by
  rw [tree_card, tree_card, pair_symm y x]
  congr 1
  ext p
  simp only [Finset.mem_union]
  tauto

lemma swap_last (x y z : List α) :
    (palindromes x y z).ncard = (palindromes x z y).ncard := by
  rw [tree_card, tree_card, pair_symm z y]
  congr 1
  ext p
  simp only [Finset.mem_union]
  tauto

lemma middle_shared {x z y : List α} {a : α} (n : ℕ)
    (hx : x.length+1 = n) (hy : y.length = n) (hz : z.length+1 = n) :
    (palindromes (a::x) y (a::z)).ncard ≤ 4*n-1 := by
  have h := prefix_bound (x := a::x) (y := y) (z := a::z)
    (p := [a]) (q := []) (a := x) (b := z) (c := y) (d := a::z) rfl rfl rfl rfl
  simp only [List.length_cons] at h
  omega

/-- Two shared prefix letters, counted across the two pairs, suffice for the conjectured bound. -/
theorem upper_of_prefixes {x y z p q a b c d : List α} {n : ℕ}
    (hxn : x.length = n) (hyn : y.length = n) (hzn : z.length = n)
    (hx : x = p ++ a) (hz : z = p ++ b) (hy : y = q ++ c) (hz' : z = q ++ d)
    (hshare : 2 ≤ p.length + q.length) :
    (palindromes x y z).ncard ≤ 4*n-2 := by
  have h := prefix_bound hx hz hy hz'
  have h₁ := congrArg List.length hz
  have h₂ := congrArg List.length hz'
  simp only [List.length_append] at h₁ h₂
  omega

lemma own_pals (u v : List α) : pals u ⊆ pairPals u v := by
  rw [← reverse_pals u]
  exact pals_mono List.infix_append_left

lemma new_on_pair (u v : List α) :
    (pairPals u v \ pals u).card ≤ v.length := by
  rw [pair_symm]
  simpa [pairPals] using extension v.reverse u

lemma outside_both (u v : List α) :
    (pairPals u v \ (pals u ∪ pals v)).card + (pals v \ pals u).card ≤ v.length := by
  let A := pairPals u v \ (pals u ∪ pals v)
  let B := pals v \ pals u
  have hsub : A ∪ B ⊆ pairPals u v \ pals u := by
    intro p hp
    have hv : pals v ⊆ pairPals u v := by rw [pair_symm]; exact own_pals _ _
    simp only [A,B,Finset.mem_union,Finset.mem_sdiff] at hp ⊢
    rcases hp with h|h
    · tauto
    · exact ⟨hv h.1,h.2⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1)
  have := (Finset.card_le_card hsub).trans (new_on_pair u v)
  rwa [Finset.card_union_of_disjoint hd] at this

lemma tree_via_crossing {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n) :
    (palindromes (a::u) w (a::v)).ncard ≤ 2*n + v.length +
      (pairPals (a::u) (a::v) \ (pals (a::u) ∪ pals (a::v))).card := by
  let U := a::u
  let V := a::v
  let A := pairPals U w
  let B := pairPals V w
  let C := pairPals U V
  have ha : A.card ≤ 2*n := by
    have h := length_bound (U.reverse++w)
    have hlen : (U.reverse++w).length = 2*n := by
      rw [List.length_append, List.length_reverse, show U.length=n from hu, hw, two_mul]
    rwa [hlen] at h
  have hb : (B \ A).card ≤ v.length :=
    shared_prefix (base := w) (other := U) (common := [a]) (u := u) (v := v) rfl
  have sub : C \ (B ∪ A) ⊆ C \ (pals U ∪ pals V) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
    refine Finset.mem_sdiff.mpr ⟨h₁,?_⟩
    intro h
    apply h₂
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_union_right _ (own_pals U w h)
    · exact Finset.mem_union_left _ (own_pals V w h)
  have hmono := Finset.card_le_card sub
  have hAB := Finset.card_sdiff_add_card B A
  have hABC := Finset.card_sdiff_add_card C (B ∪ A)
  have heq : (palindromes U w V).ncard = (C ∪ (B ∪ A)).card := by
    rw [tree_card, pair_symm w V]
    simp [A,B,C,Finset.union_comm,Finset.union_left_comm]
  change (palindromes U w V).ncard ≤ 2*n + v.length + (C \ (pals U ∪ pals V)).card
  rw [heq]
  omega

lemma improved {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n) :
    (palindromes (a::u) w (a::v)).ncard + (pals (a::v) \ pals (a::u)).card ≤ 4*n-1 := by
  have h := tree_via_crossing hu hv hw
  have hc := outside_both (a::u) (a::v)
  simp only [List.length_cons] at hv hc
  omega

/-- Any violation forces the two same-initial-letter arms to have identical sets of
palindromic factors, even though the arms can start with different two-letter words. -/
theorem upper_of_distinct_factors {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n)
    (hne : ∃ p, (p ≠ [] ∧ p.reverse = p) ∧ ¬ (p <:+: a::u ↔ p <:+: a::v)) :
    (palindromes (a::u) w (a::v)).ncard ≤ 4*n-2 := by
  obtain ⟨p,⟨hp,hr⟩,hne⟩ := hne
  by_cases hi : p <:+: a::u
  · have hni : ¬ p <:+: a::v := by tauto
    have hm : p ∈ pals (a::u) \ pals (a::v) := by simp [hp,hr,hi,hni]
    have hc := Finset.card_pos.mpr ⟨p,hm⟩
    have h := improved hv hu hw
    rw [swap_first (a::v) w (a::u), swap_last w (a::v) (a::u),
      ← swap_first (a::u) w (a::v)] at h
    omega
  · have hj : p <:+: a::v := by tauto
    have hm : p ∈ pals (a::v) \ pals (a::u) := by simp [hp,hr,hi,hj]
    have hc := Finset.card_pos.mpr ⟨p,hm⟩
    have h := improved hu hv hw
    omega

/-- The only remaining pairs of same-initial-letter branches must contribute one
new palindrome per letter when joined, even after discarding the palindromes
already inside either branch. -/
theorem upper_of_fewer_crossing {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n)
    (hcross : (pairPals (a::u) (a::v) \ (pals (a::u) ∪ pals (a::v))).card < n) :
    (palindromes (a::u) w (a::v)).ncard ≤ 4*n-2 := by
  have h := tree_via_crossing hu hv hw
  simp only [List.length_cons] at hv
  omega

def Rich (w : List α) := (pals w).card = w.length

lemma rich_reverse {w : List α} : Rich w.reverse ↔ Rich w := by
  simp [Rich, reverse_pals]

lemma rich_right {u v : List α} (h : Rich (u++v)) : Rich v := by
  have hcard := Finset.card_sdiff_add_card_eq_card (pals_mono (List.infix_append_right (l₁ := u) (l₂ := v)))
  have hdiff := extension u v
  have hb := length_bound v
  unfold Rich at *
  rw [List.length_append] at h
  omega

lemma rich_left {u v : List α} (h : Rich (u++v)) : Rich u := by
  have h' := rich_reverse.mpr h
  rw [List.reverse_append] at h'
  exact rich_reverse.mp (rich_right h')

lemma rich_factor {u w : List α} (hw : Rich w) (hu : u <:+: w) : Rich u := by
  obtain ⟨l,r,rfl⟩ := hu
  exact rich_left (rich_right (by simpa [List.append_assoc] using hw : Rich (l++(u++r))))

lemma orient_trim (pre v u : List α) (hr : Rich (pre++v))
    (hu : u <:+: pre++v) (hc : pals u ⊆ pals v) : u <:+: v ∨ u.reverse <:+: v := by
  induction pre generalizing u with
  | nil => exact Or.inl (by simpa using hu)
  | cons a pre ih =>
    let t := pre++v
    have hr' : Rich t := rich_right (u := [a]) hr
    have hh : u <:+: t ∨ u.reverse <:+: t := by
      rcases List.infix_cons_iff.mp hu with hp|hi
      · have larger : (pals t).card < (pals (a::t)).card := by
          change (pals (a::t)).card = (a::t).length at hr
          change (pals t).card = t.length at hr'
          simp [hr,hr']
        obtain ⟨p,hw,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
        obtain ⟨hn,hrev,hin⟩ := mem_pals.mp hw
        have notin : ¬ p <:+: t := fun h => ht (mem_pals.mpr ⟨hn,hrev,h⟩)
        have pref : p <+: a::t := (List.infix_cons_iff.mp hin).resolve_right notin
        have big : u.length < p.length := by
          by_contra! h
          have hpu := List.prefix_of_prefix_length_le pref hp h
          exact ht (pals_mono (List.infix_append_right (l₁ := pre) (l₂ := v))
            (hc (mem_pals.mpr ⟨hn,hrev,hpu.isInfix⟩)))
        have hup := List.prefix_of_prefix_length_le hp pref big.le
        have hsu := List.reverse_suffix.mpr hup
        rw [hrev] at hsu
        refine Or.inr ((short_prefix hsu pref).resolve_left ?_)
        intro he
        have := congrArg List.length he
        simp at this
        omega
      · exact Or.inl hi
    rcases hh with h|h
    · exact ih u hr' h hc
    · have he := ih u.reverse hr' h (by simpa [reverse_pals] using hc)
      simpa [or_comm] using he

/-- Within a rich word, containment of palindrome sets forces containment of a
factor in one of its two orientations. -/
theorem containment {w u v : List α} (hw : Rich w) (hu : u <:+: w) (hv : v <:+: w)
    (hc : pals u ⊆ pals v) : u <:+: v ∨ u.reverse <:+: v := by
  obtain ⟨l,r,rfl⟩ := hv
  rw [List.append_assoc] at hw hu
  have h := orient_trim l (v++r) u hw hu (hc.trans (pals_mono List.infix_append_left))
  have hr := rich_reverse.mpr (rich_right hw)
  rw [List.reverse_append] at hr
  have aux (s : List α) (hs : s <:+: v++r) (hp : pals s ⊆ pals v) :
      s <:+: v ∨ s.reverse <:+: v := by
    have hs' := List.reverse_infix.mpr hs
    rw [List.reverse_append] at hs'
    have ht := orient_trim r.reverse v.reverse s.reverse hr hs' (by simpa [reverse_pals] using hp)
    rcases ht with h|h
    · exact Or.inl (List.reverse_infix.mp h)
    · exact Or.inr (List.reverse_infix.mp h)
  rcases h with h|h
  · exact aux u h hc
  · have ht := aux u.reverse h (by simpa [reverse_pals] using hc)
    simpa [or_comm] using ht

lemma union_three (A B C : Finset (List α)) :
    (A ∪ B ∪ C).card ≤ (A ∪ B).card + (C \ A).card := by
  have hs : C \ (A ∪ B) ⊆ C \ A := by
    intro p hp
    simp only [Finset.mem_sdiff,Finset.mem_union] at *
    tauto
  have h := Finset.card_sdiff_add_card C (A ∪ B)
  rw [Finset.union_comm C] at h
  have := Finset.card_le_card hs
  omega

lemma critical_counts (E F G : Finset (List α)) (n : ℕ)
    (hbad : 4*n-2 < (E ∪ F ∪ G).card)
    (he : E.card ≤ 2*n) (hf : F.card ≤ 2*n) (hg : G.card ≤ 2*n)
    (hfe : (F \ E).card < n) (hef : (E \ F).card < n)
    (hge : (G \ E).card ≤ n) (_hgf : (G \ F).card ≤ n) (heg : (E \ G).card ≤ n) :
    E.card = 2*n ∧ F.card = 2*n ∧ G.card = 2*n ∧
      (E ∩ F).card ≤ n+1 ∧ (E ∩ G).card ≤ n := by
  have u := union_three E F G
  have v := union_three F E G
  rw [Finset.union_comm F E] at v
  have z := union_three E G F
  rw [show E ∪ G ∪ F = E ∪ F ∪ G by ac_rfl] at z
  have e := Finset.card_sdiff_add_card F E
  rw [Finset.union_comm F E] at e
  have f := Finset.card_sdiff_add_card E F
  have g := Finset.card_sdiff_add_card E G
  have uef := Finset.card_union_add_card_inter E F
  have ueg := Finset.card_union_add_card_inter E G
  omega

lemma cross_diff (u v w : List α) :
    (pairPals u v \ pairPals u w).card ≤ v.length := by
  have hsub : pairPals u v \ pairPals u w ⊆ pairPals u v \ pals u := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨h₁,fun h => h₂ (own_pals _ _ h)⟩
  exact (Finset.card_le_card hsub).trans (new_on_pair u v)

lemma bounded_pair (a b : List α) : (pairPals a b).card ≤ a.length+b.length := by
  simpa [pairPals] using length_bound (a.reverse++b)

omit [DecidableEq α] in
lemma common_near_center (a : α) (u w : List α) :
    (a::w) <:+: (a::u).reverse++w := by
  exact ⟨u.reverse,[],by simp [List.reverse_cons,List.append_assoc]⟩

lemma extremal_structure {a : α} {u v w : List α} {n : ℕ}
    (hu : (a::u).length = n) (hv : (a::v).length = n) (hw : w.length = n)
    (hbad : 4*n-2 < (palindromes (a::u) w (a::v)).ncard) :
    Rich ((a::u).reverse++w) ∧ Rich ((a::u).reverse++(a::v)) ∧
    pals (a::u) = pals (a::v) ∧ pals (a::u) ⊆ pals (a::w) ∧
    (pairPals (a::u) w ∩ pairPals (a::u) (a::v)).card ≤ n := by
  let U := a::u
  let V := a::v
  let E := pairPals U w
  let F := pairPals V w
  let G := pairPals U V
  have heq : (palindromes U w V).ncard = (E ∪ F ∪ G).card := by
    rw [tree_card,pair_symm w V]
    change (E ∪ G ∪ F).card = _
    congr 1
    ac_rfl
  have hbad' : 4*n-2 < (E ∪ F ∪ G).card := heq ▸ hbad
  have he : E.card ≤ 2*n := by simpa only [hu,hw,two_mul] using bounded_pair (a::u) w
  have hf : F.card ≤ 2*n := by simpa only [hv,hw,two_mul] using bounded_pair (a::v) w
  have hg : G.card ≤ 2*n := by simpa only [hu,hv,two_mul] using bounded_pair (a::u) (a::v)
  have hfe : (F \ E).card ≤ v.length :=
    shared_prefix (base := w) (other := U) (common := [a]) (u := u) (v := v) rfl
  have hef : (E \ F).card ≤ u.length :=
    shared_prefix (base := w) (other := V) (common := [a]) (u := v) (v := u) rfl
  have hgf : (G \ F).card ≤ n := by
    simpa only [← pair_symm U V, show U.length = n from hu] using cross_diff V U w
  obtain ⟨hE,hF,hG,hI,hJ⟩ := critical_counts E F G n hbad' he hf hg
    (by simp only [List.length_cons] at hv; omega)
    (by simp only [List.length_cons] at hu; omega) (hv ▸ cross_diff U V w) hgf (hw ▸ cross_diff U w V)
  have rE : Rich ((a::u).reverse++w) := by
    unfold Rich; rw [List.length_append,List.length_reverse,hu,hw,← two_mul]; exact hE
  have rG : Rich ((a::u).reverse++(a::v)) := by
    unfold Rich; rw [List.length_append,List.length_reverse,hu,hv,← two_mul]; exact hG
  have same : pals U = pals V := by
    ext p
    by_contra h
    have hn : p ≠ [] ∧ p.reverse = p := by
      by_cases hi : p ∈ pals U
      · exact ⟨(mem_pals.mp hi).1,(mem_pals.mp hi).2.1⟩
      · have hj : p ∈ pals V := by tauto
        exact ⟨(mem_pals.mp hj).1,(mem_pals.mp hj).2.1⟩
    have gap : ¬ (p <:+: U ↔ p <:+: V) := by simpa [hn.1,hn.2] using h
    exact (Nat.not_le_of_gt hbad) (upper_of_distinct_factors hu hv hw ⟨p,hn,gap⟩)
  let K := pals (a::w)
  have hk : K ⊆ E ∩ F := Finset.subset_inter
    (pals_mono (common_near_center a u w)) (pals_mono (common_near_center a v w))
  have rK := rich_factor rE (common_near_center a u w)
  have ck : K.card = n+1 := by simpa [K,Rich,hw] using rK
  have hk' : E ∩ F = K := Finset.eq_of_subset_of_card_le hk (by omega) |>.symm
  refine ⟨rE,rG,same,?_,hJ⟩
  change pals U ⊆ K
  rw [← hk']
  exact Finset.subset_inter (own_pals U w) (same ▸ own_pals V w)

lemma hard_case {a b : α} (hab : a ≠ b) (u v w : List α) (n : ℕ)
    (hu : (a::a::u).length = n) (hv : (a::b::v).length = n) (hw : (b::w).length = n) :
    (palindromes (a::a::u) (b::w) (a::b::v)).ncard ≤ 4*n-2 := by
  by_contra! bad
  let U := a::a::u
  let V := a::b::v
  let W := b::w
  obtain ⟨rE,rG,hS,hK,hI⟩ := extremal_structure hu hv hw bad
  have neUV : U ≠ V := by simp [U,V,hab]
  have neUW : U ≠ W := by simp [U,W,hab]
  have neVW : V ≠ W := by simp [V,W,hab]
  have rev : U.reverse = V := by
    have hh := containment (u := U.reverse) (v := V) rG List.infix_append_left
      List.infix_append_right (by rw [reverse_pals]; exact hS.le)
    rcases hh with h|h
    · exact h.eq_of_length (by rw [List.length_reverse,show U.length = n from hu,hv])
    · simp only [List.reverse_reverse] at h
      exact False.elim (neUV (h.eq_of_length (hu.trans hv.symm)))
  have hp : V <+: a::W := by
    have hh := containment (u := U.reverse) (v := a::W) rE List.infix_append_left
      (common_near_center a (a::u) W) (by rw [reverse_pals]; exact hK)
    simp only [List.reverse_reverse] at hh
    rw [rev] at hh
    rcases hh with h|h
    · rcases List.infix_cons_iff.mp h with h|h
      · exact h
      · exact False.elim (neVW (h.eq_of_length (hv.trans hw.symm)))
    · rcases List.infix_cons_iff.mp h with h|h
      · have hn : ¬ U <+: a::W := by simp [U,W,hab]
        contradiction
      · exact False.elim (neUW (h.eq_of_length (hu.trans hw.symm)))
  obtain ⟨t,ht⟩ := hp
  have hE : a::V <:+: U.reverse++W := by
    refine ⟨u.reverse,t,?_⟩
    simp only [List.append_assoc,List.cons_append,ht]
    simp [U,List.reverse_cons,List.append_assoc]
  have hG : a::V <:+: U.reverse++V := common_near_center a (a::u) V
  have hsub : pals (a::V) ⊆ pairPals U W ∩ pairPals U V :=
    Finset.subset_inter (pals_mono hE) (pals_mono hG)
  have hlen := rich_factor rE hE
  change (pals (a::V)).card = (a::V).length at hlen
  rw [List.length_cons,show V.length=n from hv] at hlen
  have := (Finset.card_le_card hsub).trans hI
  omega

lemma swap_outer (x y z : List α) :
    (palindromes x y z).ncard = (palindromes z y x).ncard := by
  rw [swap_first x y z,swap_last y x z,← swap_first z y x]


end Starlike

namespace Starlike
variable {α : Type*} [DecidableEq α]

lemma rich_letter_return {a : α} {h : List α} (ha : a ∉ h)
    (hr : Rich (a :: (h ++ [a]))) : h.reverse = h := by
  have small := length_bound (h ++ [a])
  have growth : (pals (h ++ [a])).card < (pals (a :: (h ++ [a]))).card := by
    change (pals _).card = _ at hr
    simp only [List.length_cons] at hr
    omega
  obtain ⟨p, hnew, hold⟩ := Finset.exists_mem_notMem_of_card_lt_card growth
  obtain ⟨hne, symm, hin⟩ := mem_pals.mp hnew
  have hno : ¬ p <:+: h ++ [a] := fun m => hold (mem_pals.mpr ⟨hne, symm, m⟩)
  have pref := (List.infix_cons_iff.mp hin).resolve_right hno
  cases p with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨hxa, hp⟩ := List.cons_prefix_cons.mp pref
    subst x
    rcases List.prefix_concat_iff.mp hp with full | short
    · subst xs
      simpa [List.reverse_append, List.append_assoc] using symm
    · cases xs with
      | nil => exact False.elim (hno List.infix_append_right)
      | cons y ys =>
        have hm : a ∈ y :: ys := by
          have hh := congrArg (fun z : List α => z.getLast?) symm
          have last : (y :: ys).getLast? = some a := by simpa [List.reverse_cons] using hh.symm
          exact List.mem_of_getLast? last
        exact False.elim (ha (short.subset hm))

omit [DecidableEq α] in
lemma all_eq_of_commutes (b : α) (t : List α) (h : t ++ [b] = b :: t) :
    ∀ x ∈ t, x = b := by
  induction t with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨hc,ht⟩ := h
    subst c
    simpa using ih ht

lemma return_gaps {a b : α} {v : List α} (hba : b ≠ a)
    (hb : [a] <+: v) (r₁ : Rich (v ++ v)) (r₂ : Rich (v ++ b :: v)) :
    ∃ before gap, v = before ++ a :: gap ∧ ∀ x ∈ gap, x = b := by
  have hm : a ∈ v := hb.subset (by simp)
  obtain ⟨tail, pre, he, hnot⟩ := List.eq_append_cons_of_mem (List.mem_reverse.mpr hm)
  have hv : v = pre.reverse ++ a :: tail.reverse := by
    simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse he
  have hn : a ∉ tail.reverse := by simpa using hnot
  obtain ⟨rest, hrest⟩ := hb
  have ha₁ : (a :: (tail.reverse ++ [a])) <:+: v ++ v := by
    refine ⟨pre.reverse,rest,?_⟩
    calc
      _ = (pre.reverse ++ a :: tail.reverse) ++ ([a] ++ rest) := by simp [List.append_assoc]
      _ = v ++ v := by rw [←hv,hrest]
  have ha₂ : (a :: ((tail.reverse ++ [b]) ++ [a])) <:+: v ++ b :: v := by
    refine ⟨pre.reverse,rest,?_⟩
    calc
      _ = (pre.reverse ++ a :: tail.reverse) ++ b :: ([a] ++ rest) := by simp [List.append_assoc]
      _ = v ++ b :: v := by rw [←hv,hrest]
  have p := rich_letter_return hn (rich_factor r₁ ha₁)
  have pn := rich_letter_return (a := a) (h := tail.reverse ++ [b]) (by simp [hn,Ne.symm hba])
    (rich_factor r₂ ha₂)
  refine ⟨pre.reverse,tail.reverse,hv,all_eq_of_commutes _ _ ?_⟩
  simpa [p] using pn.symm

private lemma reverse_pair {a i j : α} {u v : List α} {n : ℕ}
    (hu : (a::i::u).length=n) (hv : (a::j::v).length=n) (hij : i ≠ j)
    (rG : Rich ((a::i::u).reverse++(a::j::v))) (hS : pals (a::i::u) = pals (a::j::v)) :
    (a::i::u).reverse = a::j::v := by
  have hh := containment (u := (a::i::u).reverse) (v := a::j::v) rG List.infix_append_left
    List.infix_append_right (by rw [reverse_pals,hS])
  rcases hh with h|h
  · exact h.eq_of_length (by rw [List.length_reverse,hu,hv])
  · simp only [List.reverse_reverse] at h
    have eq := h.eq_of_length (hu.trans hv.symm)
    simp [hij] at eq

private lemma second_forced {a b i : α} {u v w : List α} {n : ℕ} (hab : a ≠ b) (hib : i ≠ b)
    (hu : (a::i::u).length=n) (hv : (a::b::v).length=n) (hw : (b::w).length=n)
    (bad : 4*n-2 < (palindromes (a::i::u) (b::w) (a::b::v)).ncard) :
    i = a := by
  obtain ⟨rE,rG,hS,hK,_⟩ := extremal_structure hu hv hw bad
  have rev := reverse_pair hu hv hib rG hS
  have hh := containment (u := (a::i::u).reverse) (v := a::b::w) rE List.infix_append_left
    (common_near_center a (i::u) (b::w)) (by rw [reverse_pals]; exact hK)
  simp only [List.reverse_reverse] at hh
  rw [rev] at hh
  have pref : (b::v) <+: b::w := by
    rcases hh with hi|hi
    · rcases List.infix_cons_iff.mp hi with hp|ht
      · exact (List.cons_prefix_cons.mp hp).2
      · have eq := ht.eq_of_length (hv.trans hw.symm)
        simp [hab] at eq
    · rcases List.infix_cons_iff.mp hi with hp|ht
      · simp [hib] at hp
      · have eq := ht.eq_of_length (hu.trans hw.symm)
        simp [hab] at eq
  rw [rev] at rE rG
  obtain ⟨last,hlast⟩ := pref
  have r₁ : Rich ((b::v)++(b::v)) := rich_factor rE ⟨[a],last,by simp [←hlast,List.append_assoc]⟩
  have r₂ : Rich ((b::v)++a::b::v) := rich_right (u := [a]) rG
  obtain ⟨before,gap,hg,all⟩ := return_gaps hab (show [b] <+: b::v from by simp) r₁ r₂
  have rev' := congrArg List.reverse rev
  rw [List.reverse_reverse,List.reverse_cons,hg,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.append_assoc] at rev'
  have letters : ∀ x ∈ gap.reverse, x=a := by simpa using all
  cases hr : gap.reverse with
  | nil => simp [hr,hab] at rev'
  | cons x xs =>
    cases xs with
    | nil => simp [hr,hib] at rev'
    | cons y ys =>
      have hy : y=a := letters y (by simp [hr])
      simp only [hr,List.cons_append,List.cons.injEq] at rev'
      exact rev'.2.1.trans hy

theorem with_shared_head (a : α) (u v w : List α) {n : ℕ} (hn : 2 ≤ n)
    (hu : (a::u).length=n) (hv : (a::v).length=n) (hw : w.length=n) :
    (palindromes (a::u) w (a::v)).ncard ≤ 4*n-2 := by
  cases u with
  | nil => simp at hu; omega
  | cons i u =>
    cases v with
    | nil => simp at hv; omega
    | cons j v =>
      cases w with
      | nil => simp at hw; omega
      | cons b w =>
        by_cases hab : a=b
        · subst b
          exact upper_of_prefixes hu hw hv (p := [a]) (q := [a])
            (a := i::u) (b := j::v) (c := w) (d := j::v) rfl rfl rfl rfl (by simp)
        by_cases hij : i=j
        · subst j
          exact upper_of_prefixes hu hw hv (p := [a,i]) (q := [])
            (a := u) (b := v) (c := b::w) (d := a::i::v) rfl rfl rfl rfl (by simp)
        by_contra! bad
        obtain ⟨rE,rG,hS,hK,_⟩ := extremal_structure hu hv hw bad
        have rev := reverse_pair hu hv hij rG hS
        have hh := containment (u := (a::i::u).reverse) (v := a::b::w) rE List.infix_append_left
          (common_near_center a (i::u) (b::w)) (by rw [reverse_pals]; exact hK)
        simp only [List.reverse_reverse] at hh
        rw [rev] at hh
        have initials : j=b ∨ i=b := by
          rcases hh with hi|hi
          · rcases List.infix_cons_iff.mp hi with hp|ht
            · exact Or.inl (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hp).2).1
            · have eq := ht.eq_of_length (hv.trans hw.symm)
              simp [hab] at eq
          · rcases List.infix_cons_iff.mp hi with hp|ht
            · exact Or.inr (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hp).2).1
            · have eq := ht.eq_of_length (hu.trans hw.symm)
              simp [hab] at eq
        rcases initials with rfl|rfl
        · have hi := second_forced hab hij hu hv hw bad
          subst i
          exact (Nat.not_lt_of_ge (hard_case hab _ _ _ _ hu hv hw)) bad
        · rw [swap_outer] at bad
          have hj := second_forced hab (Ne.symm hij) hv hu hw bad
          subst j
          exact (Nat.not_lt_of_ge (hard_case hab _ _ _ _ hv hu hw)) bad

end Starlike

namespace Starlike
variable {α : Type*} [DecidableEq α]

lemma trim_full_gain (pre v u : List α) (hr : (pals (pre++v)).card = (pals v).card + pre.length)
    (hu : u <:+: pre++v) (hc : pals u ⊆ pals v) : u <:+: v ∨ u.reverse <:+: v := by
  induction pre generalizing u with
  | nil => exact Or.inl (by simpa using hu)
  | cons a pre ih =>
    let t := pre++v
    have upper : (pals t).card ≤ (pals v).card + pre.length := by
      have hs : pals v ⊆ pals t := pals_mono List.infix_append_right
      have eq := Finset.card_sdiff_add_card_eq_card hs
      have bound := extension pre v
      change (pals t \ pals v).card ≤ pre.length at bound
      omega
    have step : (pals (a::t)).card ≤ (pals t).card+1 := by
      have hs : pals t ⊆ pals (a::t) := pals_mono ⟨[a],[],by simp⟩
      have eq := Finset.card_sdiff_add_card_eq_card hs
      have bound := one_new a t
      omega
    change (pals (a::t)).card = (pals v).card + (pre.length+1) at hr
    have hr' : (pals t).card = (pals v).card + pre.length := by omega
    have hh : u <:+: t ∨ u.reverse <:+: t := by
      rcases List.infix_cons_iff.mp hu with hp|hi
      · have larger : (pals t).card < (pals (a::t)).card := by omega
        obtain ⟨p,hw,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card larger
        obtain ⟨hn,hrev,hin⟩ := mem_pals.mp hw
        have notin : ¬ p <:+: t := fun h => ht (mem_pals.mpr ⟨hn,hrev,h⟩)
        have pref : p <+: a::t := (List.infix_cons_iff.mp hin).resolve_right notin
        have big : u.length < p.length := by
          by_contra! h
          have hpu := List.prefix_of_prefix_length_le pref hp h
          exact ht (pals_mono (List.infix_append_right (l₁ := pre) (l₂ := v))
            (hc (mem_pals.mpr ⟨hn,hrev,hpu.isInfix⟩)))
        have hup := List.prefix_of_prefix_length_le hp pref big.le
        have hsu := List.reverse_suffix.mpr hup
        rw [hrev] at hsu
        refine Or.inr ((short_prefix hsu pref).resolve_left ?_)
        intro he
        have := congrArg List.length he
        simp at this
        omega
      · exact Or.inl hi
    rcases hh with h|h
    · exact ih u hr' h hc
    · have he := ih u.reverse hr' h (by simpa [reverse_pals] using hc)
      simpa [or_comm] using he


end Starlike

namespace Starlike
variable {α : Type*} [DecidableEq α]

lemma loss_bound (X Y Z S T P : Finset α) (sX : S ⊆ X) (tX : T ⊆ X)
    (pY : P ⊆ Y) (pZ : P ⊆ Z) :
    (X ∪ Y ∪ Z).card + (P \ (S ∩ T)).card ≤ X.card+(Y \ S).card+(Z \ T).card := by
  let U := X ∪ Y ∪ Z
  have cv (K : Finset α) (h : K ⊆ U) := Finset.card_eq_sum_ite h
  rw [cv _ (by exact Finset.Subset.rfl),cv _ (by intro x h; exact Finset.mem_union_right _ (pZ (Finset.mem_sdiff.mp h).1)),
    cv X (by intro x h; exact Finset.mem_union_left _ (Finset.mem_union_left _ h)),
    cv (Y \ S) (by intro x h; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)),
    cv (Z \ T) (by intro x h; exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hs := @sX x
  have ht := @tX x
  have hy := @pY x
  have hz := @pZ x
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  split_ifs <;> first | omega | tauto

lemma local_budget (A B C : List α) :
    (palindromes A B C).ncard + (pals C \ (pals A ∩ pals B)).card ≤
    (pairPals A B).card+(pairPals A C \ pals A).card+(pairPals B C \ pals B).card := by
  rw [tree_card]
  exact loss_bound _ _ _ _ _ _ (own_pals A B) (by rw [pair_symm]; exact own_pals B A)
    (by rw [pair_symm]; exact own_pals C A) (by rw [pair_symm]; exact own_pals C B)

lemma orientation_of_full (A C : List α) (hl : A.length=C.length)
    (hc : pals C ⊆ pals A) (he : (pairPals A C \ pals A).card=C.length) :
    A=C ∨ A=C.reverse := by
  have cnt := Finset.card_sdiff_add_card_eq_card (own_pals A C)
  rw [he,pair_symm A C] at cnt
  have hr : (pals (C.reverse++A)).card=(pals A).card+C.reverse.length := by
    simpa [pairPals,Nat.add_comm] using cnt.symm
  have hh := trim_full_gain C.reverse A C.reverse hr List.infix_append_left (by simpa [reverse_pals] using hc)
  simp only [List.reverse_reverse] at hh
  rcases hh with h|h
  · exact Or.inr (h.eq_of_length (by simpa using hl.symm)).symm
  · exact Or.inl (h.eq_of_length hl.symm).symm

lemma distinct_path_rich {a b c : α} {u v w : List α} {n : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : (a::u).length=n) (hv : (b::v).length=n) (hw : (c::w).length=n)
    (hbad : 4*n-2 < (palindromes (a::u) (b::v) (c::w)).ncard) :
    Rich ((a::u).reverse++(b::v)) := by
  let A := a::u
  let B := b::v
  let C := c::w
  change 4*n-2 < (palindromes A B C).ncard at hbad
  change (pairPals A B).card = ((a::u).reverse++(b::v)).length
  rw [List.length_append,List.length_reverse,hu,hv]
  have bp : (pairPals A B).card ≤ n+n := by simpa only [A,B,hu,hv] using bounded_pair A B
  by_contra h
  have eA : (pairPals A C \ pals A).card ≤ n := hw ▸ new_on_pair A C
  have eB : (pairPals B C \ pals B).card ≤ n := hw ▸ new_on_pair B C
  have budget := local_budget A B C
  have z : (pals C \ (pals A ∩ pals B)).card = 0 := by omega
  have s := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp z)
  have oa := orientation_of_full A C (hu.trans hw.symm) (s.trans Finset.inter_subset_left)
    (by rw [show C.length=n from hw]; omega)
  have ob := orientation_of_full B C (hv.trans hw.symm) (s.trans Finset.inter_subset_right)
    (by rw [show C.length=n from hw]; omega)
  have ac : A ≠ C := by simp [A,C,hac]
  have bc : B ≠ C := by simp [B,C,hbc]
  have ab : A ≠ B := by simp [A,B,hab]
  exact ab ((oa.resolve_left ac).trans (ob.resolve_left bc).symm)

lemma singleton_pal (a : α) (w : List α) : [a] ∈ pals w ↔ a ∈ w := by
  rw [mem_pals]
  constructor
  · exact fun h => h.2.2.subset (by simp)
  · intro h
    obtain ⟨pre,post,h⟩ := List.mem_iff_append.mp h
    exact ⟨by simp,by simp,pre,post,by simpa [List.append_assoc] using h.symm⟩

lemma letter_budget (A B C : List α) {n : ℕ} (ha : A.length=n) (hb : B.length=n)
    (hc : C.length=n) (bad : 4*n-2 < (palindromes A B C).ncard) :
    C.toFinset.card ≤ (A.toFinset ∩ B.toFinset ∩ C.toFinset).card+1 := by
  let singles : α ↪ List α := ⟨fun a => [a], by intro x y h; simpa using h⟩
  let K := C.toFinset \ (A.toFinset ∩ B.toFinset)
  have sub : K.map singles ⊆ pals C \ (pals A ∩ pals B) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hp
    change [x] ∈ pals C \ (pals A ∩ pals B)
    simpa only [K,Finset.mem_sdiff,Finset.mem_inter,List.mem_toFinset,singleton_pal] using hx
  have hsub := Finset.card_le_card sub
  rw [Finset.card_map] at hsub
  have bd := local_budget A B C
  have path := bounded_pair A B
  rw [ha,hb] at path
  have e₁ := new_on_pair A C
  have e₂ := new_on_pair B C
  rw [hc] at e₁ e₂
  have small : K.card ≤ 1 := by omega
  have decomp := Finset.card_sdiff_add_card_inter C.toFinset (A.toFinset ∩ B.toFinset)
  rw [Finset.inter_comm C.toFinset] at decomp
  change (C.toFinset \ _).card ≤ 1 at small
  omega

end Starlike

namespace Starlike
variable {α : Type*} [DecidableEq α]

def link (a b : α) : Finset (Finset α) :=
  if a = b then ∅ else {{a,b}}

def walkEdges (a : α) : List α → Finset (Finset α)
  | [] => ∅
  | b :: v => link a b ∪ walkEdges b v

def edges : List α → Finset (Finset α)
  | [] => ∅
  | a :: v => walkEdges a v

theorem link_comm (a b : α) : link a b = link b a := by
  by_cases h : a=b
  · subst b; rfl
  · simp [link,h,Ne.symm h,Finset.pair_comm]

theorem walk_bridge (a b : α) (u v : List α) :
    edges ((a::u).reverse ++ (b::v)) =
      walkEdges a u ∪ walkEdges b v ∪ link a b := by
  induction u generalizing a b v with
  | nil => simp [edges,walkEdges,Finset.union_comm]
  | cons i u ih =>
    rw [List.reverse_cons,List.append_assoc]
    change edges ((i::u).reverse ++ a::b::v) = _
    rw [ih,walkEdges,walkEdges,link_comm i a]
    ac_rfl

theorem endpoints {a : α} {w : List α} {e : Finset α} (h : e ∈ walkEdges a w) :
    e ⊆ (a::w).toFinset := by
  induction w generalizing a with
  | nil => simp [walkEdges] at h
  | cons b t ih =>
    rcases Finset.mem_union.mp h with he|he
    · by_cases hab : a=b
      · simp [link,hab] at he
      · simp [link,hab] at he
        subst e
        simp
    · exact (ih he).trans (by simp)

theorem infix_edge {a b c : α} {w : List α} (hab : a ≠ b)
    (h : [a,b] <:+: c::w) : {a,b} ∈ walkEdges c w := by
  induction w generalizing c with
  | nil => have := h.length_le; simp at this
  | cons d t ih =>
    rcases List.infix_cons_iff.mp h with hp|ht
    · simp only [List.cons_prefix_cons] at hp
      obtain ⟨rfl,rfl,_⟩ := hp
      simp [walkEdges,link,hab]
    · exact Finset.mem_union_right _ (ih ht)

lemma rich_known_edge {a b : α} {t : List α} (h : Rich (a::b::t))
    (ha : a ∈ b::t) (hab : a ≠ b) : {a,b} ∈ walkEdges b t := by
  have hc : (pals (b::t)).card < (pals (a::b::t)).card := by
    have h₁ := length_bound (b::t)
    change (pals _).card = _ at h
    simp only [List.length_cons] at *
    omega
  obtain ⟨p,hp,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hn,hr,hi⟩ := mem_pals.mp hp
  have no : ¬p <:+: b::t := fun hf => hnot (mem_pals.mpr ⟨hn,hr,hf⟩)
  have pre := (List.infix_cons_iff.mp hi).resolve_right no
  cases p with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨hx,pre'⟩ := List.cons_prefix_cons.mp pre
    subst x
    cases xs with
    | nil =>
      obtain ⟨before,after,heq⟩ := List.mem_iff_append.mp ha
      exact False.elim (no ⟨before,after,by simpa [List.append_assoc] using heq.symm⟩)
    | cons y ys =>
      obtain ⟨hy,_⟩ := List.cons_prefix_cons.mp pre'
      subst y
      have hs : [b,a] <:+ (a::b::ys) := by
        have := List.reverse_suffix.mpr (show [a,b] <+: a::b::ys from by simp)
        simpa [hr] using this
      have hin := (short_prefix hs pre).resolve_left (by simp [Ne.symm hab])
      simpa [Finset.pair_comm] using infix_edge (Ne.symm hab) hin

theorem walk_tree_count (a : α) (w : List α) :
    (a::w).toFinset.card ≤ (walkEdges a w).card+1 ∧
    (Rich (a::w) → (walkEdges a w).card+1 = (a::w).toFinset.card) := by
  induction w generalizing a with
  | nil => simp [walkEdges]
  | cons b t ih =>
    obtain ⟨bound,eq⟩ := ih b
    have sub := Finset.card_le_card (Finset.subset_union_right (s₁ := link a b)
      (s₂ := walkEdges b t))
    by_cases ha : a ∈ b::t
    · have hv : (a::b::t).toFinset = (b::t).toFinset := by
        rw [List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
      refine ⟨by rw [hv,walkEdges]; omega,fun h => ?_⟩
      have htail := rich_right (u := [a]) (v := b::t) h
      have qed := eq htail
      rw [hv,walkEdges]
      by_cases hab : a=b
      · simpa [link,hab] using qed
      · have hin := rich_known_edge h ha hab
        simpa [link,hab,hin] using qed
    · have hab : a ≠ b := by intro hab; subst a; simp at ha
      have newedge : ({a,b} : Finset α) ∉ walkEdges b t := by
        intro hm
        exact ha (List.mem_toFinset.mp (endpoints hm (by simp)))
      have newletter : a ∉ (b::t).toFinset := fun hm => ha (List.mem_toFinset.mp hm)
      have hv : (a::b::t).toFinset.card = (b::t).toFinset.card+1 := by
        rw [List.toFinset_cons,Finset.card_insert_of_notMem newletter]
      have he : (walkEdges a (b::t)).card = (walkEdges b t).card+1 := by
        simp [walkEdges,link,hab,newedge]
      rw [hv,he]
      exact ⟨by omega, fun h => by have := eq (rich_right (u := [a]) h); omega⟩

lemma walk_growth (a : α) (w : List α) (V : Finset α) (E : Finset (Finset α))
    (has : a ∈ V) (covered : ∀ e ∈ E, e ⊆ V) :
    (V ∪ (a::w).toFinset).card + E.card ≤ (E ∪ walkEdges a w).card + V.card := by
  induction w generalizing a V E with
  | nil => simp [walkEdges,has,Nat.add_comm]
  | cons b w ih =>
    let V' := insert b V
    let E' := E ∪ link a b
    have cov : ∀ e ∈ E', e ⊆ V' := by
      intro e he
      rcases Finset.mem_union.mp he with he|he
      · exact (covered _ he).trans (Finset.subset_insert _ _)
      · by_cases h : a=b
        · simp [link,h] at he
        · simp [link,h] at he
          subst e
          intro x hx
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl|rfl <;> simp_all [V']
    have next := ih b V' E' (by simp [V']) cov
    have vs : V' ∪ (b::w).toFinset = V ∪ (a::b::w).toFinset := by
      ext x; simp [V']; grind
    have es : E' ∪ walkEdges b w = E ∪ walkEdges a (b::w) := by simp [E',walkEdges,Finset.union_assoc]
    rw [vs,es] at next
    have step : V'.card+E.card ≤ E'.card+V.card := by
      by_cases hb : b ∈ V
      · have eq : V'=V := Finset.insert_eq_of_mem hb
        have sub : E ⊆ E' := Finset.subset_union_left
        have := Finset.card_le_card sub
        rw [eq]; omega
      · have hab : a ≠ b := fun h => hb (h ▸ has)
        have hn : ({a,b} : Finset α) ∉ E := fun he => hb (covered _ he (by simp))
        simp [V',E',link,hab,hb,hn,Finset.union_comm E]
        omega
    omega

lemma cover_walk {a : α} {w : List α} {S : Finset α} (ne : (walkEdges a w).Nonempty)
    (inside : ∀ e ∈ walkEdges a w, e ⊆ S) : (a::w).toFinset ⊆ S := by
  induction w generalizing a with
  | nil => simp [walkEdges] at ne
  | cons b w ih =>
    have last : ∀ e ∈ walkEdges b w, e ⊆ S := fun e he => inside e (Finset.mem_union_right _ he)
    by_cases hab : a=b
    · subst a
      have ne' : (walkEdges b w).Nonempty := by simpa [walkEdges,link] using ne
      simpa using ih ne' last
    · have sub := inside {a,b} (by simp [walkEdges,link,hab])
      have ha : a ∈ S := sub (by simp)
      have hb : b ∈ S := sub (by simp)
      rw [List.toFinset_cons,Finset.insert_subset_iff]
      refine ⟨ha,?_⟩
      by_cases ht : (walkEdges b w).Nonempty
      · exact ih ht last
      · have z := Finset.not_nonempty_iff_eq_empty.mp ht
        have h := (walk_tree_count b w).1
        rw [z] at h
        have singleton : {b} ⊆ (b::w).toFinset := by simp
        have eq := Finset.eq_of_subset_of_card_le singleton (by simpa using h)
        rw [←eq]
        simpa using hb

lemma card_pair_graph {a b : α} {u v : List α} (hr : Rich ((a::u).reverse++(b::v))) :
    (walkEdges a u ∪ walkEdges b v ∪ link a b).card + 1 =
      ((a::u).toFinset ∪ (b::v).toFinset).card := by
  have aux (s : List α) (hs : s ≠ []) (h : Rich s) : (edges s).card+1=s.toFinset.card := by
    cases s with
    | nil => contradiction
    | cons x xs => exact (walk_tree_count x xs).2 h
  have eq := aux _ (by simp) hr
  simpa only [walk_bridge,List.toFinset_append,List.toFinset_reverse] using eq

end Starlike

namespace Starlike
variable {α : Type*} [DecidableEq α]

lemma three_union_counts (A B C : Finset α) :
    (A ∪ B).card+(A ∪ C).card+(B ∪ C).card+(A ∩ B ∩ C).card =
      (A ∪ B ∪ C).card+A.card+B.card+C.card := by
  let U := A ∪ B ∪ C
  have cv (K : Finset α) (h : K ⊆ U) := Finset.card_eq_sum_ite h
  rw [cv (A ∪ B) (by grind),cv (A ∪ C) (by grind),
    cv (B ∪ C) (by grind),cv (A ∩ B ∩ C) (by grind),
    cv (A ∪ B ∪ C) Finset.Subset.rfl,cv A (by grind),
    cv B (by grind),cv C (by grind)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;> simp [ha,hb,hc]

private theorem incidence_point : ∀ a b c x y z : Bool,
    (a → x) → (a → y) → (b → x) → (b → z) → (c → y) → (c → z) →
    (if (x ∨ y) ∨ z then 1 else 0)+(if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0) ≤
    (if x then 1 else 0)+(if y then 1 else 0)+(if z then 1 else 0)+(if (a ∧ b) ∧ c then 1 else 0) := by decide

lemma three_edge_counts (A B C X Y Z : Finset α) (ax : A ⊆ X) (ay : A ⊆ Y)
    (bx : B ⊆ X) (bz : B ⊆ Z) (cy : C ⊆ Y) (cz : C ⊆ Z) :
    (X ∪ Y ∪ Z).card+A.card+B.card+C.card ≤ X.card+Y.card+Z.card+(A ∩ B ∩ C).card := by
  let U := X ∪ Y ∪ Z
  have xu : X ⊆ U := (Finset.subset_union_left (s₂ := Y)).trans Finset.subset_union_left
  have yu : Y ⊆ U := (Finset.subset_union_right (s₁ := X)).trans Finset.subset_union_left
  have zu : Z ⊆ U := Finset.subset_union_right
  have cv (K : Finset α) (h : K ⊆ U) := Finset.card_eq_sum_ite h
  rw [cv (X ∪ Y ∪ Z) Finset.Subset.rfl,cv A (ax.trans xu),cv B (bx.trans xu),cv C (cz.trans zu),
    cv X xu,cv Y yu,cv Z zu,cv (A ∩ B ∩ C) (Finset.inter_subset_right.trans (cz.trans zu))]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  simp only [Finset.mem_union,Finset.mem_inter]
  simpa only [decide_eq_true_eq] using incidence_point (decide (p∈A)) (decide (p∈B))
    (decide (p∈C)) (decide (p∈X)) (decide (p∈Y)) (decide (p∈Z))
    (by simpa using @ax p) (by simpa using @ay p) (by simpa using @bx p)
    (by simpa using @bz p) (by simpa using @cy p) (by simpa using @cz p)

end Starlike

namespace Starlike
variable {α : Type*} [DecidableEq α]

lemma enlarge_graph (a : α) (w : List α) (V : Finset α) (E : Finset (Finset α))
    (has : a ∈ V) (s : V.card ≤ E.card) (covered : ∀ e ∈ E, e ⊆ V) :
    (V ∪ (a::w).toFinset).card ≤ (E ∪ walkEdges a w).card ∧
    ∀ e ∈ E ∪ walkEdges a w, e ⊆ V ∪ (a::w).toFinset := by
  have h := walk_growth a w V E has covered
  refine ⟨by omega,?_⟩
  intro e he
  rcases Finset.mem_union.mp he with h|h
  · exact (covered _ h).trans Finset.subset_union_left
  · exact (endpoints h).trans Finset.subset_union_right

lemma triangle_bound {a b c : α} (u v w : List α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((a::u).toFinset ∪ (b::v).toFinset ∪ (c::w).toFinset).card ≤
    ((walkEdges a u ∪ walkEdges b v ∪ link a b) ∪ (walkEdges a u ∪ walkEdges c w ∪ link a c) ∪
     (walkEdges b v ∪ walkEdges c w ∪ link b c)).card := by
  let V : Finset α := {a,b,c}
  let E : Finset (Finset α) := {{a,b},{a,c},{b,c}}
  have h₁ : ({a,b} : Finset α) ≠ {a,c} := by
    intro h; have hh := congrArg (fun s : Finset α => b∈s) h
    simp [Ne.symm hab,hbc] at hh
  have h₂ : ({a,b} : Finset α) ≠ {b,c} := by
    intro h; have hh := congrArg (fun s : Finset α => a∈s) h
    simp [hab,hac] at hh
  have h₃ : ({a,c} : Finset α) ≠ {b,c} := by
    intro h; have hh := congrArg (fun s : Finset α => a∈s) h
    simp [hab,hac] at hh
  have cov : ∀ e ∈ E, e ⊆ V := by
    intro e he x hx
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp_all [V] <;> tauto
  obtain ⟨s₁,c₁⟩ := enlarge_graph a u V E (by simp [V])
    (by simp [V,E,hab,hac,hbc,h₁,h₂,h₃]) cov
  obtain ⟨s₂,c₂⟩ := enlarge_graph b v _ _ (by simp [V]) s₁ c₁
  have s₃ := (enlarge_graph c w _ _ (by simp [V]) s₂ c₂).1
  have eqV : V ∪ (a::u).toFinset ∪ (b::v).toFinset ∪ (c::w).toFinset =
        (a::u).toFinset ∪ (b::v).toFinset ∪ (c::w).toFinset := by
    ext x; simp [V]; grind only
  have eqE : E ∪ walkEdges a u ∪ walkEdges b v ∪ walkEdges c w =
      (walkEdges a u ∪ walkEdges b v ∪ link a b) ∪ (walkEdges a u ∪ walkEdges c w ∪ link a c) ∪
      (walkEdges b v ∪ walkEdges c w ∪ link b c) := by
    ext x; simp [E,link,hab,hac,hbc]; grind only
  rwa [eqV,eqE] at s₃

end Starlike

namespace Starlike
variable {α : Type*} [DecidableEq α]

private lemma same_edges (P Q R : Finset α) (hp : P.card ≤ (P ∩ Q ∩ R).card)
    (hq : Q.card ≤ (P ∩ Q ∩ R).card) (hr : R.card ≤ (P ∩ Q ∩ R).card) :
    Q=P ∧ R=P := by
  have p := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left.trans Finset.inter_subset_left) hp
  have q := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left.trans Finset.inter_subset_right) hq
  have r := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hr
  exact ⟨q.symm.trans p,r.symm.trans p⟩

private lemma singleton_vertices (a : α) (w : List α) (z : walkEdges a w = ∅) :
    (a::w).toFinset={a} := by
  have h := (walk_tree_count a w).1
  rw [z] at h
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (by simp)
  simpa using h

private lemma empty_edges_case {a b c : α} {u v w : List α} {n : ℕ} (hac : a ≠ c)
    (hn : 2 ≤ n) (hu : (a::u).length=n) (hv : (b::v).length=n) (hw : (c::w).length=n)
    (hbad : 4*n-2 < (palindromes (a::u) (b::v) (c::w)).ncard) (rc : Rich (c::w))
    (ea : walkEdges a u = ∅) (ec : walkEdges c w = ∅) : False := by
  let A := a::u
  let B := b::v
  let C := c::w
  have sa := singleton_vertices a u ea
  have sc := singleton_vertices c w ec
  have diff : pals C \ (pals A ∩ pals B) = pals C := by
    ext p
    rw [Finset.mem_sdiff,Finset.mem_inter]
    refine ⟨And.left,fun h => ⟨h,fun hi => ?_⟩⟩
    obtain ⟨hn,_,hf⟩ := mem_pals.mp h
    have ha := (mem_pals.mp hi.1).2.2
    cases p with
    | nil => contradiction
    | cons x xs =>
      have va : x ∈ (a::u).toFinset := List.mem_toFinset.mpr (ha.subset (by simp))
      have vc : x ∈ (c::w).toFinset := List.mem_toFinset.mpr (hf.subset (by simp))
      rw [sa] at va
      rw [sc] at vc
      exact hac ((Finset.mem_singleton.mp va).symm.trans (Finset.mem_singleton.mp vc))
  have budget := local_budget A B C
  rw [diff,show (pals C).card=n from rc.trans hw] at budget
  have path := bounded_pair A B
  have pa := new_on_pair A C
  have pb := new_on_pair B C
  change A.length=n at hu
  change B.length=n at hv
  change C.length=n at hw
  rw [hu,hv] at path
  rw [hw] at pa pb
  change 4*n-2 < (palindromes A B C).ncard at hbad
  omega

theorem with_distinct_heads {a b c : α} {u v w : List α} {n : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn : 2 ≤ n)
    (hu : (a::u).length=n) (hv : (b::v).length=n) (hw : (c::w).length=n) :
    (palindromes (a::u) (b::v) (c::w)).ncard ≤ 4*n-2 := by
  by_contra! bad
  let A := a::u
  let B := b::v
  let C := c::w
  let P := walkEdges a u
  let Q := walkEdges b v
  let R := walkEdges c w
  let X := P ∪ Q ∪ link a b
  let Y := P ∪ R ∪ link a c
  let Z := Q ∪ R ∪ link b c
  let K := A.toFinset ∩ B.toFinset ∩ C.toFinset
  change 4*n-2 < (palindromes A B C).ncard at bad
  have bad₂ := bad
  rw [swap_last A B C] at bad₂
  have bad₃ := bad
  rw [swap_first A B C,swap_last B A C] at bad₃
  have rx := distinct_path_rich hab hac hbc hu hv hw bad
  have ry := distinct_path_rich hac hab (Ne.symm hbc) hu hw hv bad₂
  have rz := distinct_path_rich hbc (Ne.symm hab) (Ne.symm hac) hv hw hu bad₃
  have rA : Rich A := rich_reverse.mp (rich_left rx)
  have rB : Rich B := rich_right rx
  have rC : Rich C := rich_right ry
  have ca : P.card+1=A.toFinset.card := (walk_tree_count a u).2 rA
  have cb : Q.card+1=B.toFinset.card := (walk_tree_count b v).2 rB
  have cc : R.card+1=C.toFinset.card := (walk_tree_count c w).2 rC
  have cx : X.card+1=(A.toFinset ∪ B.toFinset).card := card_pair_graph rx
  have cy : Y.card+1=(A.toFinset ∪ C.toFinset).card := card_pair_graph ry
  have cz : Z.card+1=(B.toFinset ∪ C.toFinset).card := card_pair_graph rz
  have letters := three_union_counts A.toFinset B.toFinset C.toFinset
  have edges := three_edge_counts P Q R X Y Z (by dsimp [X]; grind) (by dsimp [Y]; grind)
    (by dsimp [X]; grind) (by dsimp [Z]; grind) (by dsimp [Y]; grind) (by dsimp [Z]; grind)
  have tri : (A.toFinset ∪ B.toFinset ∪ C.toFinset).card ≤ (X ∪ Y ∪ Z).card :=
    triangle_bound u v w hab hac hbc
  have k : K.card ≤ (P ∩ Q ∩ R).card := by dsimp only [K]; omega
  have la : A.toFinset.card ≤ K.card+1 := by
    simpa only [K,Finset.inter_assoc,Finset.inter_left_comm,Finset.inter_comm] using letter_budget B C A hv hw hu bad₃
  have lb : B.toFinset.card ≤ K.card+1 := by
    simpa only [K,Finset.inter_assoc,Finset.inter_left_comm,Finset.inter_comm] using letter_budget A C B hu hw hv bad₂
  have lc : C.toFinset.card ≤ K.card+1 := letter_budget A B C hu hv hw bad
  obtain ⟨eqQ,eqR⟩ := same_edges P Q R (by omega) (by omega) (by omega)
  by_cases ne : P.Nonempty
  · have vpq : A.toFinset=B.toFinset := by
      apply Finset.Subset.antisymm
      · exact cover_walk ne (fun e h => endpoints (show e∈Q from eqQ ▸ h))
      · exact cover_walk (show Q.Nonempty from eqQ ▸ ne)
          (fun e h => endpoints (show e∈P from eqQ ▸ h))
    have vpr : A.toFinset=C.toFinset := by
      apply Finset.Subset.antisymm
      · exact cover_walk ne (fun e h => endpoints (show e∈R from eqR ▸ h))
      · exact cover_walk (show R.Nonempty from eqR ▸ ne)
          (fun e h => endpoints (show e∈P from eqR ▸ h))
    rw [←vpq,Finset.union_self] at cx
    rw [←vpr,Finset.union_self] at cy
    rw [←vpq,←vpr,Finset.union_self] at cz
    have ex : X=P := (Finset.eq_of_subset_of_card_le (show P ⊆ X by dsimp [X]; grind) (by omega)).symm
    have ey : Y=P := (Finset.eq_of_subset_of_card_le (show P ⊆ Y by dsimp [Y]; grind) (by omega)).symm
    have ez : Z=P := (Finset.eq_of_subset_of_card_le (show P ⊆ Z by dsimp [Z]; rw [eqQ]; grind) (by omega)).symm
    rw [←vpq,←vpr,ex,ey,ez,Finset.union_self,Finset.union_self,Finset.union_self,Finset.union_self] at tri
    omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    exact empty_edges_case hac hn hu hv hw bad rC empty (eqR.trans empty)

end Starlike

namespace Starlike

/-- Every alphabet satisfies the upper bound, without a finiteness assumption. -/
theorem upper {α : Type*} {x y z : List α} {n : ℕ} (hn : 2 ≤ n)
    (hx : x.length=n) (hy : y.length=n) (hz : z.length=n) :
    (palindromes x y z).ncard ≤ 4*n-2 := by
  classical
  cases x with
  | nil => simp at hx; omega
  | cons a x =>
    cases y with
    | nil => simp at hy; omega
    | cons b y =>
      cases z with
      | nil => simp at hz; omega
      | cons c z =>
        by_cases hac : a=c
        · subst c; exact with_shared_head a x z _ hn hx hz hy
        by_cases hab : a=b
        · subst b
          rw [swap_last]
          exact with_shared_head a x y _ hn hx hy hz
        by_cases hbc : b=c
        · subst c
          rw [swap_first]
          exact with_shared_head b y z _ hn hy hz hx
        exact with_distinct_heads hab hac hbc hn hx hy hz

/-- The maximum across all labelled three-arm trees is achieved on two symbols. -/
theorem arbitrary_alphabet_maximum {α : Type*} (n : ℕ) (hn : 2 ≤ n) :
    (∃ x y z : List Bool, x.length=n ∧ y.length=n ∧ z.length=n ∧
      (palindromes x y z).ncard=4*n-2) ∧
    (∀ x y z : List α, x.length=n → y.length=n → z.length=n →
      (palindromes x y z).ncard ≤ 4*n-2) :=
  ⟨attainable n hn,fun _ _ _ hx hy hz => upper hn hx hy hz⟩

end Starlike


namespace Starlike

theorem all_path_orientations {α : Type*} (arm : Fin 3 → List α) :
    OMA.S_arxiv_1805_10646.pathPalindromes arm = palindromes (arm 0) (arm 1) (arm 2) := by
  ext p
  constructor
  · rintro ⟨nonempty,pal,i,j,distinct,occurs⟩
    refine ⟨nonempty,pal,?_⟩
    simp only [leafPaths,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
    have rev {x y : List α} (h : p <:+: x.reverse ++ y) : p <:+: y.reverse ++ x := by
      simpa only [List.reverse_append,List.reverse_reverse,pal] using List.reverse_infix.mpr h
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (distinct rfl)
      | exact Or.inl occurs
      | exact Or.inr (Or.inl occurs)
      | exact Or.inr (Or.inr occurs)
      | exact Or.inl (rev occurs)
      | exact Or.inr (Or.inl (rev occurs))
      | exact Or.inr (Or.inr (rev occurs))
  · rintro ⟨nonempty,pal,w,hw,h⟩
    refine ⟨nonempty,pal,?_⟩
    simp only [leafPaths,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨0,2,by decide,h⟩
    · exact ⟨1,2,by decide,h⟩

end Starlike

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_10646.main := by
  intro n hn
  constructor
  · obtain ⟨x,y,z,hx,hy,hz,count⟩ := Starlike.attainable n hn
    refine ⟨![x,y,z],?_,?_⟩
    · intro i
      fin_cases i <;> first | exact hx | exact hy | exact hz
    · rw [Starlike.all_path_orientations]
      exact count
  · intro α arm lengths
    rw [Starlike.all_path_orientations]
    exact Starlike.upper hn (lengths 0) (lengths 1) (lengths 2)
