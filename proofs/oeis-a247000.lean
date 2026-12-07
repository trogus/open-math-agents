import OMAStatements.S_oeis_a247000
import Mathlib

/-! Circular palindrome bounds for OEIS A247000, trogus with Codex.
The one-new-palindrome argument adapts the binary starlike-tree proof of
DrSubspace (Apache-2.0, lefttosolve2/open-math-agents PR 17874).
-/
namespace CircularPalindromes

variable {α β : Type*}

def reflect (θ : α → α) (w : List α) : List α := (w.map θ).reverse

@[simp] theorem reflect_append (θ : α → α) (v w : List α) :
    reflect θ (v ++ w) = reflect θ w ++ reflect θ v := by simp [reflect]

@[simp] theorem reflect_singleton (θ : α → α) (a : α) :
    reflect θ [a] = [θ a] := rfl

theorem reflect_twice {θ : α → α} (hθ : Function.Involutive θ) (w : List α) :
    reflect θ (reflect θ w) = w := by
  simp [reflect, List.map_map, hθ]

def symmetric (θ : α → α) (w : List α) : Prop := w.IsRotated (reflect θ w)

def cyclicFactor (w p : List α) : Prop := ∃ t, w.IsRotated (p ++ t)

theorem rotated_cut {w v : List α} (h : w.IsRotated v) :
    ∃ a b, w = a ++ b ∧ v = b ++ a := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨_, _, (List.take_append_drop (n % w.length) w).symm, List.rotate_eq_drop_append_take_mod⟩

noncomputable def circlePals (θ : α → α) (w : List α) : Finset (List α) := by
  classical
  exact ((Finset.range (w.length + 1)).biUnion fun i => (w.rotate i).inits.toFinset).filter
    fun p => p ≠ [] ∧ reflect θ p = p

@[simp] theorem mem_circlePals {θ : α → α} {p w : List α} :
    p ∈ circlePals θ w ↔ p ≠ [] ∧ reflect θ p = p ∧ cyclicFactor w p := by
  classical
  simp only [circlePals, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    List.mem_toFinset, List.mem_inits, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨i, _, t, ht⟩, hn, hr⟩
    exact ⟨hn, hr, t, i, ht.symm⟩
  · rintro ⟨hn, hr, t, ht⟩
    obtain ⟨i, hi, he⟩ := List.isRotated_iff_mod.mp ht
    exact ⟨⟨i, hi, t, he.symm⟩, hn, hr⟩

theorem rotated_pals {θ : α → α} {w v : List α} (h : w.IsRotated v) :
    circlePals θ w = circlePals θ v := by
  ext p
  simp only [mem_circlePals, cyclicFactor]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨t, ht⟩ => ⟨t, h.symm.trans ht⟩, fun ⟨t, ht⟩ => ⟨t, h.trans ht⟩⟩

theorem rotate_flatMap {v w : List α} (h : v.IsRotated w) (f : α → List β) :
    (v.flatMap f).IsRotated (w.flatMap f) := by
  obtain ⟨i, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  have split := List.take_append_drop (i % v.length) v
  conv_lhs => rw [← split, List.flatMap_append]
  exact List.isRotated_append

structure Gap (α : Type*) where
  left : α
  inside : List α
  right : α
  deriving DecidableEq

namespace Gap
def flip (θ : α → α) (e : Gap α) : Gap α := ⟨θ e.right, reflect θ e.inside, θ e.left⟩
def outgoing (e : Gap α) := e.left :: e.inside
def incoming (e : Gap α) := e.inside ++ [e.right]

theorem flip_involutive {θ : α → α} (hθ : Function.Involutive θ) :
    Function.Involutive (flip θ) := by
  rintro ⟨a, u, b⟩
  simp [flip, hθ a, hθ b, reflect_twice hθ]

theorem decode_reflection (θ : α → α) (es : List (Gap α)) :
    (reflect (flip θ) es).flatMap outgoing = reflect θ (es.flatMap incoming) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (reflect (flip θ) ([e] ++ es)).flatMap outgoing = _
    rw [reflect_append, List.flatMap_append, reflect_singleton, ih]
    simp [flip, outgoing, incoming, reflect]

def chain (a : α) : List (Gap α) → α → Prop
  | [], b => a = b
  | e :: es, b => a = e.left ∧ chain e.right es b

theorem endpoints {es : List (Gap α)} {a b : α} (h : chain a es b) :
    a :: es.flatMap incoming = es.flatMap outgoing ++ [b] := by
  induction es generalizing a with
  | nil => simpa [chain] using h
  | cons e es ih =>
    obtain ⟨rfl, h⟩ := h
    simpa [incoming, outgoing, List.append_assoc] using
      congrArg (fun l => e.left :: (e.inside ++ l)) (ih h)

theorem decode_rotation {es : List (Gap α)} {a : α} (h : chain a es a) :
    (es.flatMap outgoing).IsRotated (es.flatMap incoming) := by
  cases es with
  | nil => exact List.IsRotated.refl _
  | cons e es =>
    obtain ⟨rfl, h⟩ := h
    have hh := endpoints h
    simp only [List.flatMap_cons, incoming, outgoing, List.cons_append, List.append_assoc,
      List.nil_append]
    rw [hh, ← List.append_assoc]
    exact List.IsRotated.cons_append_singleton

theorem symmetry_lifts {θ : α → α} {es : List (Gap α)} {a : α}
    (hc : chain a es a) (hs : symmetric (flip θ) es) :
    symmetric θ (es.flatMap outgoing) := by
  have h := rotate_flatMap hs outgoing
  rw [decode_reflection] at h
  have hr := ((decode_rotation hc).map θ).reverse
  exact h.trans hr.symm

def valid (mark : α → Prop) (e : Gap α) : Prop :=
  mark e.left ∧ (∀ x ∈ e.inside, ¬ mark x) ∧ mark e.right

def decode (es : List (Gap α)) (b : α) : List α := es.flatMap outgoing ++ [b]

theorem chain_append {a b c : α} {es fs : List (Gap α)} (h : chain a es b)
    (k : chain b fs c) : chain a (es ++ fs) c := by
  induction es generalizing a with
  | nil => cases (show a = b from h); exact k
  | cons e es ih =>
    exact ⟨h.1, ih h.2⟩

theorem flip_chain (θ : α → α) {a b : α} {es : List (Gap α)} (h : chain a es b) :
    chain (θ b) (reflect (flip θ) es) (θ a) := by
  induction es generalizing a with
  | nil => cases (show a = b from h); rfl
  | cons e es ih =>
    obtain ⟨rfl, ht⟩ := h
    change chain _ (reflect (flip θ) ([e] ++ es)) _
    rw [reflect_append, reflect_singleton]
    exact chain_append (ih ht) ⟨rfl, rfl⟩

theorem flip_valid {mark : α → Prop} {θ : α → α} (stable : ∀ x, mark (θ x) ↔ mark x)
    {es : List (Gap α)} (h : ∀ e ∈ es, valid mark e) :
    ∀ f ∈ reflect (flip θ) es, valid mark f := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
  obtain ⟨hl, hm, hr⟩ := h e he
  refine ⟨(stable _).mpr hr, ?_, (stable _).mpr hl⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  exact fun yes => hm y hy ((stable _).mp yes)

theorem reflect_decode (θ : α → α) {a b : α} {es : List (Gap α)} (h : chain a es b) :
    decode (reflect (flip θ) es) (θ a) = reflect θ (decode es b) := by
  unfold decode
  rw [decode_reflection, ← endpoints h]
  simp [reflect]

private theorem split_mark {mark : α → Prop} {v w : List α} {x y : α} {s t : List α}
    (hv : ∀ a ∈ v, ¬ mark a) (hw : ∀ a ∈ w, ¬ mark a)
    (hx : mark x) (hy : mark y) (he : v ++ x :: s = w ++ y :: t) :
    v = w ∧ x = y ∧ s = t := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => simpa using he
    | cons b w =>
      have : x = b := (List.cons.inj he).1
      exact False.elim (hw b (by simp) (this ▸ hx))
  | cons a v ih =>
    cases w with
    | nil =>
      have : a = y := (List.cons.inj he).1
      exact False.elim (hv a (by simp) (this ▸ hy))
    | cons b w =>
      obtain ⟨rfl, ht⟩ := List.cons.inj he
      obtain ⟨rfl, rfl, rfl⟩ := ih (fun z hz => hv z (by simp [hz]))
        (fun z hz => hw z (by simp [hz])) ht
      exact ⟨rfl, rfl, rfl⟩

theorem decode_unique {mark : α → Prop} {es fs : List (Gap α)} {a b c d : α}
    (h : chain a es b) (k : chain c fs d)
    (he : ∀ e ∈ es, valid mark e) (hf : ∀ f ∈ fs, valid mark f)
    (eq : decode es b = decode fs d) : es = fs := by
  induction es generalizing a c fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      have len := congrArg List.length eq
      simp [decode, outgoing] at len
  | cons e es ih =>
    cases fs with
    | nil =>
      have len := congrArg List.length eq
      simp [decode, outgoing] at len
    | cons f fs =>
      obtain ⟨_, hm, hr⟩ := he e (by simp)
      obtain ⟨_, hn, hs⟩ := hf f (by simp)
      have eq' : e.left :: (e.inside ++ e.right :: es.flatMap incoming) =
          f.left :: (f.inside ++ f.right :: fs.flatMap incoming) := by
        rw [endpoints h.2, endpoints k.2]
        simpa [decode, outgoing, List.append_assoc] using eq
      obtain ⟨hl, ht⟩ := List.cons.inj eq'
      obtain ⟨hi, hj, rest⟩ := split_mark hm hn hr hs ht
      have eqTail : decode es b = decode fs d := by
        unfold decode
        rw [← endpoints h.2, ← endpoints k.2, hj, rest]
      have tail := ih h.2 k.2 (fun z hz => he z (by simp [hz]))
        (fun z hz => hf z (by simp [hz])) eqTail
      have heads : e = f := by cases e; cases f; simp_all
      rw [heads, tail]

theorem palindrome_encodes {θ : α → α} {mark : α → Prop} (stable : ∀ x, mark (θ x) ↔ mark x)
    {es : List (Gap α)} {a b : α} (h : chain a es b) (hv : ∀ e ∈ es, valid mark e)
    (pal : reflect θ (decode es b) = decode es b) : reflect (flip θ) es = es := by
  exact decode_unique (flip_chain θ h) h (flip_valid stable hv) hv
    ((reflect_decode θ h).trans pal)

theorem split_chain {es fs : List (Gap α)} {a b : α} (h : chain a (es ++ fs) b) :
    ∃ c, chain a es c ∧ chain c fs b := by
  induction es generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons e es ih =>
    obtain ⟨c, h₁, h₂⟩ := ih h.2
    exact ⟨c, ⟨h.1, h₁⟩, h₂⟩

theorem rotate_chain {es fs : List (Gap α)} {a : α} (h : chain a es a)
    (hr : es.IsRotated fs) : ∃ b, chain b fs b := by
  obtain ⟨u, v, rfl, rfl⟩ := rotated_cut hr
  obtain ⟨b, hu, hv⟩ := split_chain h
  exact ⟨b, chain_append hv hu⟩

theorem cut_at_mark {mark : α → Prop} {es : List (Gap α)} {u v : List α} {a : α}
    (hv : ∀ e ∈ es, valid mark e) (ha : mark a) (h : es.flatMap outgoing = u ++ a :: v) :
    ∃ left right, es = left ++ right ∧ left.flatMap outgoing = u ∧ right.flatMap outgoing = a :: v := by
  induction es generalizing u with
  | nil => simp at h
  | cons e es ih =>
    cases u with
    | nil => exact ⟨[], e :: es, rfl, rfl, h⟩
    | cons b u =>
      change (e.left :: e.inside) ++ es.flatMap outgoing = (b :: u) ++ a :: v at h
      obtain ⟨hl, hrest⟩ := List.cons.inj h
      rcases List.append_eq_append_iff.mp hrest with ⟨t, rfl, ht⟩ | ⟨t, ht, htail⟩
      · obtain ⟨l, r, rfl, he, hf⟩ := ih (fun z hz => hv z (by simp [hz])) ht
        exact ⟨e :: l, r, rfl, by simp [outgoing, he, hl], hf⟩
      · cases t with
        | nil =>
          obtain ⟨l, r, rfl, he, hf⟩ := ih (u := []) (fun z hz => hv z (by simp [hz]))
            (by simpa using htail.symm)
          exact ⟨e :: l, r, rfl, by simp [outgoing, he, hl, ht], hf⟩
        | cons c cs =>
          have hac := (List.cons.inj htail).1
          have hm := (hv e (by simp)).2.1 c (by simp [ht])
          exact (hm (hac ▸ ha)).elim

theorem align_start {mark : α → Prop} {es : List (Gap α)} {a : α} {v : List α}
    (hv : ∀ e ∈ es, valid mark e) (ha : mark a)
    (hr : (es.flatMap outgoing).IsRotated (a :: v)) :
    ∃ fs, es.IsRotated fs ∧ fs.flatMap outgoing = a :: v := by
  obtain ⟨x, y, hx, hy⟩ := rotated_cut hr
  cases y with
  | nil => exact ⟨es, List.IsRotated.refl _, by simpa using hx.trans (by simpa using hy.symm)⟩
  | cons b y =>
    obtain ⟨rfl, hv'⟩ := List.cons.inj hy
    obtain ⟨l, r, he, hl, hr⟩ := cut_at_mark hv ha hx
    exact ⟨r ++ l, he ▸ List.isRotated_append, by simp [hr, hl, hv']⟩

def unroll : List (Gap α) → List α
  | [] => []
  | e :: es => e.left :: (e :: es).flatMap incoming

theorem unroll_eq {es : List (Gap α)} {a b : α} (hc : chain a es b) (hne : es ≠ []) :
    unroll es = decode es b := by
  cases es with
  | nil => contradiction
  | cons e es =>
    change e.left :: _ = _
    rw [← hc.1]
    exact endpoints hc

theorem encode_factor {mark : α → Prop} {θ : α → α} (stable : ∀ x, mark (θ x) ↔ mark x)
    {es : List (Gap α)} {base a b : α} {middle : List α}
    (hc : chain base es base) (hv : ∀ e ∈ es, valid mark e) (ha : mark a) (hb : mark b)
    (hp : a :: (middle ++ [b]) ∈ circlePals θ (es.flatMap outgoing)) :
    ∃ gs ∈ circlePals (flip θ) es, unroll gs = a :: (middle ++ [b]) := by
  obtain ⟨_, pal, tail, hr⟩ := mem_circlePals.mp hp
  obtain ⟨fs, rot, he⟩ := align_start hv ha hr
  have validF : ∀ e ∈ fs, valid mark e := fun e he => hv e (rot.mem_iff.mpr he)
  obtain ⟨s, hs⟩ := rotate_chain hc rot
  have cut : fs.flatMap outgoing = (a :: middle) ++ b :: tail := by simpa [List.append_assoc] using he
  obtain ⟨gs, rest, hfs, hg, hrest⟩ := cut_at_mark validF hb cut
  subst fs
  obtain ⟨j, hj, hj'⟩ := split_chain hs
  have hjb : j = b := by
    cases rest with
    | nil => simp at hrest
    | cons e rest =>
      exact hj'.1.trans (List.cons.inj hrest).1
  subst j
  have hdec : decode gs b = a :: (middle ++ [b]) := by simp [decode, hg]
  have hne : gs ≠ [] := by rintro rfl; simp at hg
  have hp' := palindrome_encodes stable hj (fun e he => validF e (by simp [he]))
    (by simpa [hdec] using pal)
  exact ⟨gs, mem_circlePals.mpr ⟨hne, hp', rest, rot⟩, (unroll_eq hj hne).trans hdec⟩

def pack (mark : α → Prop) [DecidablePred mark] (last : α) (a : α) (v : List α) :
    List α → List (Gap α)
  | [] => [⟨a, v, last⟩]
  | x :: xs => if mark x then ⟨a, v, x⟩ :: pack mark last x [] xs
               else pack mark last a (v ++ [x]) xs

theorem pack_spec {mark : α → Prop} [DecidablePred mark] {last a : α} {v : List α}
    (ha : mark a) (hz : mark last) (hv : ∀ x ∈ v, ¬ mark x) (xs : List α) :
    let es := pack mark last a v xs
    chain a es last ∧ (∀ e ∈ es, valid mark e) ∧ es.flatMap outgoing = a :: (v ++ xs) ∧
      es.length = 1 + (xs.filter (fun x => decide (mark x))).length := by
  induction xs generalizing a v with
  | nil => simpa [pack, chain, valid, ha, hz, outgoing] using hv
  | cons x xs ih =>
    by_cases hx : mark x
    · obtain ⟨hc, hgood, hword, hlen⟩ := ih (v := []) hx (by simp)
      simpa [pack, hx, chain, valid, ha, hc, outgoing, hword, hlen, Nat.add_comm] using
        And.intro hv hgood
    · have more : ∀ z ∈ v ++ [x], ¬ mark z := by
        intro z h
        rcases List.mem_append.mp h with h | h
        · exact hv z h
        · simpa [List.mem_singleton.mp h] using hx
      obtain ⟨hc, hgood, hword, hlen⟩ := ih ha more
      simpa [pack, hx, List.append_assoc] using And.intro hc (And.intro hgood (And.intro hword hlen))

theorem pack_circle {mark : α → Prop} [DecidablePred mark] {w : List α} {x : α}
    (hx : x ∈ w) (hm : mark x) :
    ∃ es, chain x es x ∧ (∀ e ∈ es, valid mark e) ∧ w.IsRotated (es.flatMap outgoing) ∧
      es.length = (w.filter (fun a => decide (mark a))).length := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hx
  let es := pack mark x x [] (v ++ u)
  obtain ⟨hc, hv, hw, hl⟩ := pack_spec (v := []) hm hm (by simp) (v ++ u)
  refine ⟨es, hc, hv, ?_, ?_⟩
  · change (u ++ x :: v).IsRotated ((pack mark x x [] (v ++ u)).flatMap outgoing)
    rw [hw]
    exact List.isRotated_append
  · change (pack mark x x [] (v ++ u)).length = _
    rw [hl]
    simp [List.filter_append, hm, Nat.add_comm, Nat.add_left_comm]
end Gap

noncomputable def markedPals (θ : α → α) (o : Finset α) (w : List α) : Finset (List α) := by
  classical
  exact (circlePals θ w).filter fun p => ∃ a ∈ o, ∃ t, p = a :: t

noncomputable def singletons (θ : α → α) (o : Finset α) : Finset (List α) := by
  classical
  exact (o.filter fun a => θ a = a).image fun a => [a]

theorem gap_bound {θ : α → α} {o : Finset α} (stable : ∀ x, θ x ∈ o ↔ x ∈ o)
    {w : List α} {es : List (Gap α)} {x : α} (hc : Gap.chain x es x)
    (hv : ∀ e ∈ es, Gap.valid (· ∈ o) e) (hw : w.IsRotated (es.flatMap Gap.outgoing)) :
    (markedPals θ o w).card ≤ (singletons θ o).card + (circlePals (Gap.flip θ) es).card := by
  classical
  have sub : markedPals θ o w ⊆
      singletons θ o ∪ (circlePals (Gap.flip θ) es).image Gap.unroll := by
    intro p hp
    obtain ⟨hp, a, ha, t, rfl⟩ := Finset.mem_filter.mp hp
    rw [rotated_pals hw] at hp
    obtain ⟨_, pal, _⟩ := mem_circlePals.mp hp
    induction t using List.reverseRecOn with
    | nil =>
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, by simpa [reflect] using pal⟩, rfl⟩
    | append_singleton t b _ =>
      have hba : θ b = a := by
        have head := congrArg List.head? pal
        simpa [reflect] using head
      have hb := (stable b).mp (hba ▸ ha)
      obtain ⟨gs, hgs, hg⟩ := Gap.encode_factor stable hc hv ha hb hp
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨gs, hgs, hg⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_image_le _))

theorem singleton_nonsymmetric {θ : α → α} {x : α} (hn : ¬ symmetric θ [x]) :
    circlePals θ [x] = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hne, hpal, t, ht⟩ := mem_circlePals.mp hp
  have hh : [x] = p ++ t := List.isRotated_singleton_iff'.mp ht
  cases p with
  | nil => contradiction
  | cons a p =>
    obtain ⟨rfl, he⟩ := List.cons.inj hh
    have : p = [] := (List.append_eq_nil_iff.mp he.symm).1
    subst p
    apply hn
    unfold symmetric
    rw [hpal]

section FiniteWord
variable [DecidableEq α]

def linearPals (θ : α → α) (w : List α) : Finset (List α) :=
  w.sublists.toFinset.filter fun p => p ≠ [] ∧ reflect θ p = p ∧ p <:+: w

@[simp] theorem mem_linearPals {θ : α → α} {p w : List α} :
    p ∈ linearPals θ w ↔ p ≠ [] ∧ reflect θ p = p ∧ p <:+: w := by
  simp only [linearPals, Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
  exact ⟨And.right, fun h => ⟨h.2.2.sublist, h⟩⟩

omit [DecidableEq α] in
private theorem proper_suffix {p q w : List α} {a : α} (h : p <:+ q)
    (hq : q <+: a :: w) : p = q ∨ p <:+: w := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := hq
  cases s with
  | nil => exact Or.inl (by simpa using hs)
  | cons b bs =>
    rw [← hs] at ht
    exact Or.inr ⟨bs, t, by simpa using congrArg List.tail ht⟩

theorem linear_gain (θ : α → α) (a : α) (w : List α) :
    (linearPals θ (a :: w) \ linearPals θ w).card ≤ 1 := by
  let new := linearPals θ (a :: w) \ linearPals θ w
  have read {p} (hp : p ∈ new) : reflect θ p = p ∧ p <+: a :: w ∧ ¬ p <:+: w := by
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hne, hr, hi⟩ := mem_linearPals.mp hp
    have no : ¬ p <:+: w := fun hh => hn (mem_linearPals.mpr ⟨hne, hr, hh⟩)
    exact ⟨hr, (List.infix_cons_iff.mp hi).resolve_right no, no⟩
  have uniq {p q} (hp : p ∈ new) (hq : q ∈ new) (hlen : p.length ≤ q.length) : p = q := by
    obtain ⟨hr, hpp, hn⟩ := read hp
    obtain ⟨hs, hqq, _⟩ := read hq
    obtain ⟨v, hv⟩ := List.prefix_of_prefix_length_le hpp hqq hlen
    have suffix : p <:+ q := ⟨reflect θ v, by
      simpa [reflect_append, hr, hs] using congrArg (reflect θ) hv⟩
    exact (proper_suffix suffix hqq).resolve_right hn
  apply Finset.card_le_one.mpr
  intro p hp q hq
  rcases le_total p.length q.length with hh | hh
  · exact uniq hp hq hh
  · exact (uniq hq hp hh).symm

theorem linear_bound (θ : α → α) (w : List α) : (linearPals θ w).card ≤ w.length := by
  induction w with
  | nil =>
    have : linearPals θ [] = ∅ := by ext p; simp; tauto
    simp [this]
  | cons a w ih =>
    have sub : linearPals θ w ⊆ linearPals θ (a :: w) := by
      intro p hp
      obtain ⟨hne, hr, hi⟩ := mem_linearPals.mp hp
      exact mem_linearPals.mpr ⟨hne, hr, List.infix_cons_iff.mpr (Or.inr hi)⟩
    have h := Finset.card_sdiff_add_card_eq_card sub
    have g := linear_gain θ a w
    simp only [List.length_cons]
    omega
end FiniteWord
end CircularPalindromes

namespace CircularPalindromes
variable {α : Type*} {θ : α → α}

private theorem peel {a b : α} {u : List α}
    (h : reflect θ (a :: (u ++ [b])) = a :: (u ++ [b])) :
    θ b = a ∧ reflect θ u = u ∧ θ a = b := by
  change reflect θ (([a] ++ u) ++ [b]) = _ at h
  simp only [reflect_append, reflect_singleton, List.singleton_append] at h
  obtain ⟨hl, he⟩ := List.cons.inj h
  change reflect θ ([a] ++ u) = _ at he
  rw [reflect_append θ [a] u, reflect_singleton] at he
  have hs := (List.append_eq_append_iff_of_size_eq_right (show [θ a].length = [b].length from rfl)).mp he
  exact ⟨hl, hs.1, by simpa using hs.2⟩

theorem palindrome_middle (w : List α) (hp : reflect θ w = w) :
    ∃ u c, w = u ++ c ++ reflect θ u ∧ c.length ≤ 1 ∧ reflect θ c = c := by
  cases w with
  | nil => exact ⟨[], [], rfl, by simp, rfl⟩
  | cons a t =>
    cases t using List.reverseRecOn with
    | nil => exact ⟨[], [a], by simp [reflect], by simp, hp⟩
    | append_singleton u b =>
      obtain ⟨_, hu, hab⟩ := peel hp
      obtain ⟨v, c, h, hl, hc⟩ := palindrome_middle u hu
      refine ⟨a :: v, c, ?_, hl, hc⟩
      simp [h, reflect, hab, List.append_assoc]
termination_by w.length
decreasing_by all_goals simp_all

private theorem long_inside [DecidableEq α] {n : ℕ} {w : List α}
    (hp : reflect θ w = w) :
    (w.length - n + 1)/2 ≤ ((linearPals θ w).filter (fun p => n < p.length)).card := by
  classical
  by_cases hn : w.length ≤ n
  · simp [Nat.sub_eq_zero_of_le hn]
  cases w with
  | nil => simp at hn
  | cons a t =>
    cases t using List.reverseRecOn with
    | nil =>
      have hm : [a] ∈ (linearPals θ [a]).filter (fun p => n < p.length) :=
        Finset.mem_filter.mpr ⟨mem_linearPals.mpr ⟨by simp, hp, List.infix_refl _⟩, by omega⟩
      have := Finset.card_pos.mpr ⟨_, hm⟩
      simp at hn ⊢
      omega
    | append_singleton u b =>
      let w := a :: (u ++ [b])
      let inner := (linearPals θ u).filter (fun p => n < p.length)
      let outer := (linearPals θ w).filter (fun p => n < p.length)
      have hu := (peel hp).2.1
      have ih := long_inside (n := n) hu
      have hi : u <:+: w := ⟨[a], [b], rfl⟩
      have hw : w ∈ outer := Finset.mem_filter.mpr
        ⟨mem_linearPals.mpr ⟨by simp [w], hp, List.infix_refl w⟩, Nat.lt_of_not_ge hn⟩
      have hsub : insert w inner ⊆ outer := by
        intro p h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact hw
        obtain ⟨h, hn⟩ := Finset.mem_filter.mp h
        obtain ⟨hne, hr, hpu⟩ := mem_linearPals.mp h
        exact Finset.mem_filter.mpr ⟨mem_linearPals.mpr ⟨hne, hr, hpu.trans hi⟩, hn⟩
      have hnot : w ∉ inner := by
        intro hm
        have hh := (mem_linearPals.mp (Finset.mem_filter.mp hm).1).2.2.length_le
        simp [w] at hh
      have hs := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hs
      change (w.length - n + 1)/2 ≤ outer.card
      change (u.length - n + 1)/2 ≤ inner.card at ih
      have hl : w.length = u.length + 2 := by simp [w]
      change ¬ w.length ≤ n at hn
      omega
termination_by w.length
decreasing_by all_goals simp_all

theorem cyclic_in_window {w p z : List α} (hz : w.dropLast <+: z) (hf : cyclicFactor w p) :
    p <:+: w ++ z := by
  obtain ⟨t, h⟩ := hf
  obtain ⟨u, v, he, he'⟩ := rotated_cut h
  cases v with
  | nil =>
    have eq : p ++ t = w := by simpa [he] using he'
    exact ⟨[], t ++ z, by simp [← eq, List.append_assoc]⟩
  | cons a v =>
    have hprefix : u <+: w := ⟨a :: v, he.symm⟩
    have hl : u.length ≤ w.dropLast.length := by simp [he]
    have hsub := (List.prefix_of_prefix_length_le hprefix (List.dropLast_prefix w) hl).trans hz
    obtain ⟨q, hq⟩ := hsub
    refine ⟨u, t ++ q, ?_⟩
    simpa [he, ← hq, List.append_assoc] using (congrArg (fun l => u ++ l ++ q) he')

theorem symmetric_bound {w : List α} (hθ : Function.Involutive θ) (hs : symmetric θ w) :
    (circlePals θ w).card ≤ 3*w.length/2 := by
  classical
  have windowBound {v z : List α} (hw : w.IsRotated v) (hz : v.dropLast <+: z)
      (pal : reflect θ (v ++ z) = v ++ z)
      (size : (v ++ z).length = 2*w.length ∨ (v ++ z).length + 1 = 2*w.length) :
      (circlePals θ w).card ≤ 3*w.length/2 := by
    let window := v ++ z
    let all := linearPals θ window
    let long := all.filter (fun p => w.length < p.length)
    have bound := linear_bound θ window
    have subtract := long_inside (n := w.length) pal
    have cover : circlePals θ w ⊆ all \ long := by
      intro p hp
      obtain ⟨hn, hr, t, ht⟩ := mem_circlePals.mp hp
      have hi := cyclic_in_window hz ⟨t, hw.symm.trans ht⟩
      have len := ht.perm.length_eq
      simp only [List.length_append] at len
      exact Finset.mem_sdiff.mpr ⟨mem_linearPals.mpr ⟨hn, hr, hi⟩,
        fun hh => (by have := (Finset.mem_filter.mp hh).2; omega)⟩
    have ncover := Finset.card_le_card cover
    have add := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p => w.length < p.length) all)
    change (all \ long).card + long.card = all.card at add
    change all.card ≤ window.length at bound
    change (window.length - w.length + 1)/2 ≤ long.card at subtract
    change window.length = _ ∨ window.length + 1 = _ at size
    omega
  obtain ⟨u, v, he, hflip⟩ := rotated_cut hs
  have eq : reflect θ v ++ reflect θ u = v ++ u := by simpa [he] using hflip
  have hpair := (List.append_eq_append_iff_of_size_eq_left (by simp [reflect])).mp eq
  obtain ⟨t, c, hu, hc, hcp⟩ := palindrome_middle u hpair.2
  let mid := reflect θ t ++ v ++ t
  have hmid : reflect θ mid = mid := by simp [mid, hpair.1, reflect_twice hθ, List.append_assoc]
  have rot : w.IsRotated (c ++ mid) := by
    rw [he, hu]
    simpa [mid, List.append_assoc] using (List.isRotated_append (l := t) (l' := c ++ reflect θ t ++ v))
  have length := rot.perm.length_eq
  cases c with
  | nil =>
    simp at rot length
    apply windowBound rot (List.dropLast_prefix mid)
    · simp [hmid]
    · left; simp; omega
  | cons a tail =>
    change tail.length + 1 ≤ 1 at hc
    have htl : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    have rot' := rot.trans (List.isRotated_append (l := [a]) (l' := mid))
    apply windowBound (z := mid) rot' (by simp)
    · calc
        reflect θ ((mid ++ [a]) ++ mid) = reflect θ mid ++ (reflect θ [a] ++ reflect θ mid) := by
          rw [reflect_append θ (mid ++ [a]) mid, reflect_append θ mid [a]]
        _ = (mid ++ [a]) ++ mid := by rw [hmid, hcp, List.append_assoc mid [a] mid]
    · right; simp at length ⊢; omega
end CircularPalindromes

namespace CircularPalindromes
universe u
variable {α : Type u} {θ : α → α}

section
variable [DecidableEq α]

def orbit (θ : α → α) (x : α) : Finset α := {x, θ x}

def represented (θ : α → α) (w : List α) := w.toFinset.image (orbit θ)

theorem orbit_mem {x y : α} (hθ : Function.Involutive θ) :
    y ∈ orbit θ x ↔ orbit θ y = orbit θ x := by
  constructor
  · intro hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · obtain rfl := Finset.mem_singleton.mp hy
      ext z
      simp [orbit, hθ x, or_comm]
  · intro he
    rw [← he]
    simp [orbit]

theorem orbit_stable (hθ : Function.Involutive θ) (x y : α) :
    θ y ∈ orbit θ x ↔ y ∈ orbit θ x := by
  have he : orbit θ (θ y) = orbit θ y := (orbit_mem hθ).mp (by simp [orbit])
  rw [orbit_mem hθ, orbit_mem hθ, he]

def frequency (o : Finset α) (w : List α) := (w.filter (fun x => decide (x ∈ o))).length

theorem total_frequency (hθ : Function.Involutive θ) (w : List α) :
    ∑ o ∈ represented θ w, frequency o w = w.length := by
  suffices aux : ∀ (v : List α), (∀ a ∈ v, a ∈ w) →
      ∑ o ∈ represented θ w, frequency o v = v.length by exact aux w (by simp)
  intro v
  induction v with
  | nil => simp [frequency]
  | cons a v ih =>
    intro h
    have ha : orbit θ a ∈ represented θ w := Finset.mem_image.mpr ⟨a, by simpa using h a (by simp), rfl⟩
    have step (o) (ho : o ∈ represented θ w) :
        frequency o (a :: v) = (if orbit θ a = o then 1 else 0) + frequency o v := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
      by_cases hm : a ∈ orbit θ x <;> simp [frequency, hm, ← orbit_mem hθ, Nat.add_comm]
    calc
      _ = ∑ o ∈ represented θ w, ((if orbit θ a = o then 1 else 0) + frequency o v) :=
        Finset.sum_congr rfl step
      _ = _ := by rw [Finset.sum_add_distrib, ih (fun x hx => h x (by simp [hx]))]; simp [ha, Nat.add_comm]

omit [DecidableEq α] in
private theorem head_mem_word {w t : List α} {a : α} (h : cyclicFactor w (a :: t)) : a ∈ w := by
  obtain ⟨v, hv⟩ := h
  exact hv.mem_iff.mpr (by simp)

theorem total_marked (hθ : Function.Involutive θ) (w : List α) :
    ∑ o ∈ represented θ w, (markedPals θ o w).card = (circlePals θ w).card := by
  classical
  let key : List α → Finset α := fun p => match p with
    | [] => ∅
    | a :: _ => orbit θ a
  have eq (o) (ho : o ∈ represented θ w) : markedPals θ o w = (circlePals θ w).filter
      (fun p => key p = o) := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
    ext p
    simp only [markedPals, Finset.mem_filter]
    apply and_congr_right
    intro hp
    cases p with
    | nil => exact ((mem_circlePals.mp hp).1 rfl).elim
    | cons a t => simp [key, ← orbit_mem hθ]
  have mem (p) (hp : p ∈ circlePals θ w) : key p ∈ represented θ w := by
    cases p with
    | nil => exact ((mem_circlePals.mp hp).1 rfl).elim
    | cons a t =>
      exact Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr (head_mem_word (mem_circlePals.mp hp).2.2), rfl⟩
  calc
    _ = ∑ o ∈ represented θ w, ((circlePals θ w).filter (fun p => key p = o)).card :=
      Finset.sum_congr rfl fun o ho => congrArg Finset.card (eq o ho)
    _ = _ := by rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem mem]

theorem singles_card (hθ : Function.Involutive θ) (x : α) :
    (singletons θ (orbit θ x)).card = if θ x = x then 1 else 0 := by
  classical
  by_cases hx : θ x = x
  · have hh : singletons θ (orbit θ x) = {[x]} := by
      ext p
      simp [singletons, orbit, Finset.filter_singleton, hx, eq_comm]
    simp [hh, hx]
  · have hh : singletons θ (orbit θ x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      simp only [singletons, Finset.mem_image, Finset.mem_filter] at hp
      obtain ⟨a, ⟨ha, h⟩, rfl⟩ := hp
      rcases Finset.mem_insert.mp ha with rfl | hh
      · exact hx h
      · obtain rfl := Finset.mem_singleton.mp hh
        exact hx ((hθ x).symm.trans h).symm
    simp [hh, hx]

noncomputable def deficit (θ : α → α) (o : Finset α) (w : List α) :=
  5 * frequency o w - 3 * (markedPals θ o w).card

theorem orbit_estimate {w : List α} (hn : ¬ symmetric θ w) (hθ : Function.Involutive θ)
    {x : α} (hx : x ∈ w) (small : frequency (orbit θ x) w < w.length)
    (ih : ∀ (g : List (Gap α)), 2 ≤ g.length → g.length < w.length →
      ¬ symmetric (Gap.flip θ) g → 3*(circlePals (Gap.flip θ) g).card + 6 ≤ 5*g.length) :
    3*(markedPals θ (orbit θ x) w).card +
      (if θ x = x then (if frequency (orbit θ x) w = 1 then 2 else 3) else 5)
      ≤ 5*frequency (orbit θ x) w := by
  classical
  let o := orbit θ x
  obtain ⟨es, hc, hv, hr, hl⟩ := Gap.pack_circle (mark := (· ∈ o)) hx (by simp [o, orbit])
  change es.length = frequency o w at hl
  have no : ¬ symmetric (Gap.flip θ) es := by
    intro hs
    exact hn (hr.trans ((Gap.symmetry_lifts hc hs).trans ((hr.map θ).reverse.symm)))
  have bound := gap_bound (orbit_stable hθ x) hc hv hr
  rw [singles_card hθ] at bound
  have nonempty : es ≠ [] := by
    rintro rfl
    have := List.isRotated_nil_iff.mp hr
    simp [this] at hx
  cases es with
  | nil => contradiction
  | cons e t =>
    cases t with
    | nil =>
      rw [singleton_nonsymmetric no] at bound
      change 1 = frequency (orbit θ x) w at hl
      simp only [Finset.card_empty, Nat.add_zero] at bound
      by_cases hh : θ x = x <;> simp [hh, ← hl] at * <;> omega
    | cons f t =>
      have hlen : 2 ≤ (e :: f :: t).length := by simp
      have hh := ih _ hlen (hl.trans_lt small) no
      change (e :: f :: t).length = frequency (orbit θ x) w at hl
      by_cases hf : θ x = x <;> by_cases hm : frequency (orbit θ x) w = 1 <;>
        simp only [hf, hm, if_true, if_false] at bound ⊢ <;> omega

private theorem frequency_lt {w : List α} {o : Finset α} {b : α} (hb : b ∈ w) (hn : b ∉ o) :
    frequency o w < w.length := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hb
  have hu := List.length_filter_le (fun a => decide (a ∈ o)) u
  have hv := List.length_filter_le (fun a => decide (a ∈ o)) v
  simp [frequency, hn]
  omega

private theorem single_letter_reflection {w : List α} {x y : α} (hx : θ x = x) (hy : θ y = y)
    (hw : ∀ a ∈ w, a = x ∨ a = y) (hm : x ∈ w) (once : frequency (orbit θ x) w = 1) :
    symmetric θ w := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hm
  have rest : (v ++ u).filter (fun a => decide (a ∈ orbit θ x)) = [] := by
    have mem : x ∈ orbit θ x := by simp [orbit]
    simp [frequency, mem] at once
    apply List.length_eq_zero_iff.mp
    simp only [List.filter_append, List.length_append]
    omega
  have same := List.eq_replicate_of_mem (a := y) (l := v ++ u) (by
    intro z hz
    have hz' : z ∈ u ++ x :: v := by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    rcases hw z hz' with rfl | h
    · have := (List.filter_eq_nil_iff.mp rest) z hz
      simp [orbit] at this
    · exact h)
  have rot : (u ++ x :: v).IsRotated ([x] ++ (v ++ u)) := List.isRotated_append
  have hyp : symmetric θ ([x] ++ (v ++ u)) := by
    unfold symmetric
    rw [reflect_append]
    have r : reflect θ (v ++ u) = v ++ u := by
      conv_lhs => rw [same]
      simpa [reflect, hy] using same.symm
    rw [r, reflect_singleton, hx]
    exact List.isRotated_append
  exact rot.trans (hyp.trans ((rot.map θ).reverse.symm))

theorem multiple_orbits_bound {w : List α} (hn : ¬ symmetric θ w) (hθ : Function.Involutive θ)
    (multi : 2 ≤ (represented θ w).card)
    (ih : ∀ (g : List (Gap α)), 2 ≤ g.length → g.length < w.length →
      ¬ symmetric (Gap.flip θ) g → 3*(circlePals (Gap.flip θ) g).card + 6 ≤ 5*g.length) :
    3*(circlePals θ w).card + 6 ≤ 5*w.length := by
  classical
  let os := represented θ w
  let d := fun o => deficit θ o w
  have small (x) (_ : x ∈ w) : frequency (orbit θ x) w < w.length := by
    obtain ⟨o, r, ho, hr, hne⟩ := Finset.one_lt_card_iff.mp multi
    have ex : ∃ k ∈ os, k ≠ orbit θ x := by
      by_cases h : o = orbit θ x
      · exact ⟨r, hr, fun hh => hne (h.trans hh.symm)⟩
      · exact ⟨o, ho, h⟩
    obtain ⟨k, hk, hd⟩ := ex
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    exact frequency_lt (List.mem_toFinset.mp hb) (fun h => hd ((orbit_mem hθ).mp h))
  have localBound (x) (hx : x ∈ w) := orbit_estimate hn hθ hx (small x hx) ih
  have weak (o) (ho : o ∈ os) : 2 ≤ d o ∧
      3*(markedPals θ o w).card + d o = 5*frequency o w := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    have h := localBound x (List.mem_toFinset.mp hx)
    dsimp [d, deficit]
    split_ifs at h <;> omega
  have exactSum :
      3*(circlePals θ w).card + ∑ o ∈ os, d o = 5*w.length := by
    rw [← total_marked hθ, ← total_frequency hθ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o ho => (weak o ho).2
  suffices enough : 6 ≤ ∑ o ∈ os, d o by omega
  by_cases three : 3 ≤ os.card
  · have h := Finset.sum_le_sum (s := os) (fun o ho => (weak o ho).1)
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    change os.card*2 ≤ ∑ o ∈ os, d o at h
    omega
  have two : os.card = 2 := by change 2 ≤ os.card at multi; omega
  obtain ⟨o, r, hne, hos⟩ := Finset.card_eq_two.mp two
  have ho : o ∈ os := by simp [hos]
  have hr : r ∈ os := by simp [hos]
  obtain ⟨x, hx, er⟩ := Finset.mem_image.mp ho
  obtain ⟨y, hy, es⟩ := Finset.mem_image.mp hr
  subst o
  subst r
  have hx' := List.mem_toFinset.mp hx
  have hy' := List.mem_toFinset.mp hy
  have bx := localBound x hx'
  have by' := localBound y hy'
  have wx := (weak _ ho).2
  have wy := (weak _ hr).2
  rw [hos, Finset.sum_pair hne]
  by_cases fx : θ x = x <;> by_cases fy : θ y = y
  case pos =>
    have only (a) (ha : a ∈ w) : a = x ∨ a = y := by
      have hm : orbit θ a ∈ os := Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩
      rw [hos, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Or.inl (by simpa [orbit, fx] using (orbit_mem hθ).mpr h)
      · exact Or.inr (by simpa [orbit, fy] using (orbit_mem hθ).mpr h)
    have mx : frequency (orbit θ x) w ≠ 1 := fun h => hn (single_letter_reflection fx fy only hx' h)
    have my : frequency (orbit θ y) w ≠ 1 := fun h => hn
      (single_letter_reflection fy fx (fun a h => (only a h).symm) hy' h)
    simp [fx, fy, mx, my] at bx by'
    omega
  all_goals split_ifs at bx by' <;> omega
end
end CircularPalindromes

namespace CircularPalindromes
namespace Pairs
variable {α : Type*} {θ : α → α}

def flip (θ : α → α) (p : α × α) := (θ p.2, θ p.1)
def letters (p : α × α) := [p.1, p.2]
def expand (g : List (α × α)) := g.flatMap letters

@[simp] theorem expand_append (g h : List (α × α)) : expand (g ++ h) = expand g ++ expand h := by
  simp [expand]

@[simp] theorem expand_length (g : List (α × α)) : (expand g).length = 2*g.length := by
  induction g with
  | nil => rfl
  | cons a g ih => simp [expand, letters] at ih ⊢; omega

theorem flip_involutive (hθ : Function.Involutive θ) : Function.Involutive (flip θ) :=
  fun ⟨a, b⟩ => by simp [flip, hθ a, hθ b]

theorem reflect_expand (θ : α → α) (g : List (α × α)) :
    reflect θ (expand g) = expand (reflect (flip θ) g) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    change reflect θ (letters a ++ expand g) = expand (reflect (flip θ) ([a] ++ g))
    rw [reflect_append, reflect_append, expand_append, ih]
    rfl

theorem pref_iff {g h : List (α × α)} : expand g <+: expand h ↔ g <+: h := by
  constructor
  · induction g generalizing h with
    | nil => simp
    | cons a g ih =>
      cases h with
      | nil => simp [expand, letters]
      | cons b h =>
        obtain ⟨a₁, a₂⟩ := a
        obtain ⟨b₁, b₂⟩ := b
        change a₁ :: a₂ :: expand g <+: b₁ :: b₂ :: expand h → _
        simp only [List.cons_prefix_cons]
        rintro ⟨rfl, rfl, hp⟩
        exact ⟨rfl, ih hp⟩
  · rintro ⟨t, rfl⟩
    exact ⟨expand t, (expand_append ..).symm⟩

theorem injective : Function.Injective (@expand α) := by
  intro g h eq
  apply List.IsPrefix.eq_of_length (pref_iff.mp (show expand g <+: expand h by rw [eq]))
  have len := congrArg List.length eq
  simp only [expand_length] at len
  omega

theorem exists_expand (w : List α) (even : w.length % 2 = 0) : ∃ g, expand g = w := by
  cases w with
  | nil => exact ⟨[], rfl⟩
  | cons a t =>
    cases t with
    | nil => simp at even
    | cons b t =>
      obtain ⟨g, rfl⟩ := exists_expand t (by simp only [List.length_cons] at even; omega)
      exact ⟨(a,b) :: g, rfl⟩
termination_by w.length
decreasing_by all_goals simp_all

theorem rotate_expand (g : List (α × α)) (k : ℕ) :
    (expand g).rotate (2*k) = expand (g.rotate k) := by
  have step (s : List (α × α)) : (expand s).rotate 2 = expand (s.rotate 1) := by
    cases s with
    | nil => rfl
    | cons a s =>
      simp [expand, letters, List.rotate_cons_succ, List.append_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← List.rotate_rotate, ih, step, List.rotate_rotate]

theorem double_rotate (w : List α) (k : ℕ) :
    (w ++ w).rotate k = w.rotate k ++ w.rotate k := by
  have step (s : List α) : (s ++ s).rotate 1 = s.rotate 1 ++ s.rotate 1 := by
    cases s <;> simp [List.rotate_cons_succ, List.append_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, ih, step, List.rotate_rotate]

theorem symmetry_lifts {g : List (α × α)} (hg : symmetric (flip θ) g) : symmetric θ (expand g) := by
  unfold symmetric
  rw [reflect_expand]
  exact rotate_flatMap hg letters

theorem double_symmetric {w : List α} (hs : symmetric θ (w ++ w)) : symmetric θ w := by
  obtain ⟨i, hi⟩ := hs
  rw [double_rotate, reflect_append] at hi
  exact ⟨i, ((List.append_eq_append_iff_of_size_eq_left (show (w.rotate i).length =
    (reflect θ w).length by simp [reflect])).mp hi).1⟩

theorem aligned {g : List (α × α)} {p : List α} (even : p.length % 2 = 0) {k : ℕ}
    (hp : p <+: (expand g).rotate (2*k)) : ∃ q, cyclicFactor g q ∧ expand q = p := by
  obtain ⟨q, rfl⟩ := exists_expand p even
  rw [rotate_expand] at hp
  obtain ⟨t, ht⟩ := pref_iff.mp hp
  exact ⟨q, ⟨t, k, ht.symm⟩, rfl⟩

theorem even_cover {w p : List α} {g h : List (α × α)} (eg : expand g = w)
    (eh : expand h = w.rotate 1) (even : p.length % 2 = 0) (hf : cyclicFactor w p) :
    ∃ q, (cyclicFactor g q ∨ cyclicFactor h q) ∧ expand q = p := by
  obtain ⟨t, i, hi⟩ := hf
  have hp : p <+: w.rotate i := ⟨t, hi.symm⟩
  by_cases e : i%2 = 0
  · obtain ⟨q, hq, he⟩ := aligned (g := g) (k := i/2) even (by simpa [eg, show 2*(i/2)=i by omega] using hp)
    exact ⟨q, Or.inl hq, he⟩
  · obtain ⟨q, hq, he⟩ := aligned (g := h) (k := i/2) even (by
      simpa [eh, List.rotate_rotate, show 1+2*(i/2)=i by omega] using hp)
    exact ⟨q, Or.inr hq, he⟩

theorem odd_cover {w p : List α} {g : List (α × α)} (eg : expand g = w ++ w)
    (odd : w.length % 2 = 1) (even : p.length % 2 = 0) (hf : cyclicFactor w p) :
    ∃ q, cyclicFactor g q ∧ expand q = p := by
  obtain ⟨t, i, hi⟩ := hf
  let j := if i%2 = 0 then i else w.length + i
  have ej : 2*(j/2) = j := by dsimp [j]; split_ifs <;> omega
  have hj : w.rotate j = w.rotate i := by
    dsimp [j]
    split_ifs
    · rfl
    · rw [← List.rotate_rotate, List.rotate_length]
  apply aligned (k := j/2) even
  rw [eg, ej, double_rotate, hj, hi]
  exact ⟨t ++ (p ++ t), by simp [List.append_assoc]⟩

theorem pal_lifts {p : List α} {g q : List (α × α)} (hq : cyclicFactor g q) (he : expand q = p)
    (hne : p ≠ []) (hr : reflect θ p = p) : q ∈ circlePals (flip θ) g := by
  apply mem_circlePals.mpr
  refine ⟨fun eq => hne (he ▸ eq ▸ rfl), injective ?_, hq⟩
  simpa [← reflect_expand, he] using hr

theorem no_fixed_even {p : List α} (hr : reflect θ p = p) (none : ∀ x ∈ p, θ x ≠ x) :
    p.length % 2 = 0 := by
  obtain ⟨t, c, he, hl, hc⟩ := palindrome_middle p hr
  cases c with
  | nil => simp [he, reflect]; omega
  | cons x xs =>
    change xs.length + 1 ≤ 1 at hl
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact (none x (by simp [he]) (by simpa [reflect] using hc)).elim

theorem factor_mem {p w : List α} {a : α} (hf : cyclicFactor w p) (ha : a ∈ p) : a ∈ w := by
  obtain ⟨t, hr⟩ := hf
  exact hr.mem_iff.mpr (List.mem_append_left t ha)

private theorem adjacent_linear {x y : α} (t : List α) (hy : y ∈ t)
    (only : ∀ a ∈ t, a = x ∨ a = y) : [x,y] <:+: x :: t := by
  induction t with
  | nil => simp at hy
  | cons a t ih =>
    by_cases h : a = y
    · subst a
      exact ⟨[], t, rfl⟩
    · obtain rfl := (only a (by simp)).resolve_right h
      apply List.infix_cons_iff.mpr
      exact Or.inr (ih ((List.mem_cons.mp hy).resolve_left (Ne.symm h))
        (fun a ha => only a (by simp [ha])))

theorem adjacent_cyclic {x y : α} {w : List α} (hx : x ∈ w) (hy : y ∈ w) (hxy : x ≠ y)
    (only : ∀ a ∈ w, a = x ∨ a = y) : cyclicFactor w [x,y] := by
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hx
  have rot : (u ++ x :: v).IsRotated (x :: (v ++ u)) := List.isRotated_append
  obtain ⟨l, r, h⟩ := adjacent_linear (x := x) (y := y) (v ++ u)
    ((List.mem_cons.mp (rot.mem_iff.mp hy)).resolve_left (Ne.symm hxy))
    (fun a ha => only a (rot.mem_iff.mpr (by simp [ha])))
  refine ⟨r ++ l, rot.trans ?_⟩
  rw [← h]
  simpa [List.append_assoc] using (List.isRotated_append (l := l) (l' := [x,y] ++ r))

theorem recover_pair {q : List (α × α)} {a b : α} (h : expand q = [a,b]) : q = [(a,b)] := by
  apply injective
  exact h

universe u
theorem one_orbit_bound {β : Type u} {τ : β → β} (hτ : Function.Involutive τ)
    {w : List β} (_hl : 2 ≤ w.length) (hn : ¬ symmetric τ w)
    {x y : β} (hx : x ∈ w) (hy : y ∈ w) (hxy : x ≠ y) (sx : τ x = y) (sy : τ y = x)
    (only : ∀ a ∈ w, a = x ∨ a = y)
    (ih : ∀ (γ : Type u) (σ : γ → γ), Function.Involutive σ → ∀ g : List γ,
      2 ≤ g.length → g.length < w.length → ¬ symmetric σ g →
        3*(circlePals σ g).card + 6 ≤ 5*g.length) :
    3*(circlePals τ w).card + 6 ≤ 5*w.length := by
  classical
  have evp {p} (hp : p ∈ circlePals τ w) : p.length % 2 = 0 := by
    obtain ⟨_, hr, hf⟩ := mem_circlePals.mp hp
    apply no_fixed_even hr
    intro a ha
    rcases only a (factor_mem hf ha) with rfl | rfl
    · simpa [sx] using hxy.symm
    · simpa [sy] using hxy
  by_cases ev : w.length % 2 = 0
  · obtain ⟨g, eg⟩ := exists_expand w ev
    obtain ⟨h, eh⟩ := exists_expand (w.rotate 1) (by simpa using ev)
    have cover : circlePals τ w ⊆
        (circlePals (flip τ) g).image expand ∪ (circlePals (flip τ) h).image expand := by
      intro p hp
      obtain ⟨hnp, hr, hf⟩ := mem_circlePals.mp hp
      obtain ⟨q, hq, he⟩ := even_cover eg eh (evp hp) hf
      rcases hq with hq | hq
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, pal_lifts hq he hnp hr, he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, pal_lifts hq he hnp hr, he⟩)
    have half (l : List (β × β)) (rot : w.IsRotated (expand l)) :
        3*(circlePals (flip τ) l).card + 3 ≤ 5*l.length := by
      have len := rot.perm.length_eq
      simp only [expand_length] at len
      have hns : ¬ symmetric (flip τ) l := fun hs =>
        hn (rot.trans ((symmetry_lifts hs).trans ((rot.map τ).reverse.symm)))
      cases l with
      | nil => exact (hns (List.IsRotated.refl _)).elim
      | cons a l =>
        cases l with
        | nil => simp [singleton_nonsymmetric hns]
        | cons b t =>
          have hs : 2 ≤ (a :: b :: t).length := by simp
          have := ih _ (flip τ) (flip_involutive hτ) _ hs (by omega) hns
          omega
    have r₁ : w.IsRotated (expand g) := eg ▸ List.IsRotated.refl _
    have r₂ : w.IsRotated (expand h) := ⟨1, eh.symm⟩
    have l₁ := r₁.perm.length_eq
    have l₂ := r₂.perm.length_eq
    simp only [expand_length] at l₁ l₂
    have a := half g r₁
    have b := half h r₂
    have c := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
    omega
  · obtain ⟨g, eg⟩ := exists_expand (w ++ w) (by simp; omega)
    have len := congrArg List.length eg
    simp only [expand_length, List.length_append] at len
    have hg : g.length = w.length := by omega
    have hns : ¬ symmetric (flip τ) g := fun hs => hn (double_symmetric (eg ▸ symmetry_lifts hs))
    have factorPair {a b : β} (hf : cyclicFactor w [a,b]) : (a,b) ∈ g := by
      obtain ⟨q, hq, he⟩ := odd_cover eg (by omega) (by simp) hf
      obtain rfl := recover_pair he
      exact factor_mem hq (by simp)
    have mxy := factorPair (adjacent_cyclic hx hy hxy only)
    have myx := factorPair (adjacent_cyclic hy hx hxy.symm (fun a ha => (only a ha).symm))
    have in_orbits {p : β × β} (h : p ∈ g) : orbit (flip τ) p ∈ represented (flip τ) g :=
      Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr h, rfl⟩
    have multi : 2 ≤ (represented (flip τ) g).card := by
      apply Finset.one_lt_card_iff.mpr
      refine ⟨_, _, in_orbits mxy, in_orbits myx, ?_⟩
      simp [orbit, flip, sx, sy, hxy]
    have bound := multiple_orbits_bound hns (flip_involutive hτ) multi
      (fun s h₁ h₂ => ih _ _ (Gap.flip_involutive (flip_involutive hτ)) s h₁ (hg ▸ h₂))
    have cover : circlePals τ w ⊆ (circlePals (flip τ) g).image expand := by
      intro p hp
      obtain ⟨hnp, hr, hf⟩ := mem_circlePals.mp hp
      obtain ⟨q, hq, he⟩ := odd_cover eg (by omega) (evp hp) hf
      exact Finset.mem_image.mpr ⟨q, pal_lifts hq he hnp hr, he⟩
    have := (Finset.card_le_card cover).trans Finset.card_image_le
    omega
end Pairs

universe u
theorem nonsymmetric_bound (n : ℕ) (α : Type u) (θ : α → α) (hθ : Function.Involutive θ)
    (w : List α) (len : w.length = n) (large : 2 ≤ n) (hn : ¬ symmetric θ w) :
    3*(circlePals θ w).card + 6 ≤ 5*n := by
  classical
  induction n using Nat.strong_induction_on generalizing α with
  | h n ih =>
    have recur (γ : Type u) (σ : γ → γ) (hσ : Function.Involutive σ) (g : List γ)
        (hg : 2 ≤ g.length) (hs : g.length < w.length) (hn' : ¬ symmetric σ g) :
        3*(circlePals σ g).card + 6 ≤ 5*g.length := ih g.length (len ▸ hs) γ σ hσ g rfl hg hn'
    by_cases multi : 2 ≤ (represented θ w).card
    · exact len ▸ multiple_orbits_bound hn hθ multi (recur _ _ (Gap.flip_involutive hθ))
    have existsLetter : ∃ x, x ∈ w := by cases w with
      | nil => simp at len; omega
      | cons a t => exact ⟨a, by simp⟩
    obtain ⟨x, hx⟩ := existsLetter
    have only (a) (ha : a ∈ w) : a = x ∨ a = θ x := by
      have mem (b) (h : b ∈ w) : orbit θ b ∈ represented θ w :=
        Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr h, rfl⟩
      have he := Finset.card_le_one.mp (show (represented θ w).card ≤ 1 by omega) _ (mem a ha) _ (mem x hx)
      simpa [orbit] using (orbit_mem hθ).mpr he
    by_cases same : ∀ a ∈ w, a = x
    · have constantWord := List.eq_replicate_of_mem same
      have different : θ x ≠ x := by
        intro h
        apply hn
        unfold symmetric
        conv_lhs => rw [constantWord]
        conv_rhs => rw [constantWord]
        simp [reflect, h]
        exact List.IsRotated.refl _
      have empty : circlePals θ w = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hne, hr, hf⟩ := mem_circlePals.mp hp
        have rep := List.eq_replicate_of_mem (fun a ha => same a (Pairs.factor_mem hf ha))
        have image : List.replicate p.length (θ x) = List.replicate p.length x := by
          calc
            _ = reflect θ p := by conv_rhs => rw [rep]; simp [reflect]
            _ = _ := hr.trans rep
        cases p with
        | nil => contradiction
        | cons a t =>
          exact different (List.cons.inj (by simpa only [List.length_cons, List.replicate_succ]
            using image)).1
      rw [empty]
      simp; omega
    · obtain ⟨y, hy, hne⟩ : ∃ y ∈ w, y ≠ x := by simpa only [not_forall, exists_prop] using same
      obtain rfl := (only y hy).resolve_left hne
      exact len ▸ Pairs.one_orbit_bound hθ (len ▸ large) hn hx hy hne.symm rfl (hθ x) only recur

theorem upper_bound {α : Type u} {θ : α → α} (hθ : Function.Involutive θ) (w : List α)
    (hn : 12 ≤ w.length) : (circlePals θ w).card ≤ 5*w.length/3-2 := by
  classical
  by_cases hs : symmetric θ w
  · have := symmetric_bound hθ hs
    omega
  · have := nonsymmetric_bound w.length α θ hθ w rfl (by omega) hs
    omega
end CircularPalindromes

namespace CircularPalindromes
namespace Attainment

private abbrev zeros (n : ℕ) := List.replicate n false
private def run (n : ℕ) := zeros n ++ [true]
def word (x y z : ℕ) := run x ++ run y ++ run z

theorem word_length (x y z : ℕ) : (word x y z).length = x+y+z+3 := by
  simp [word, run]; omega

private def single (i : ℕ) := zeros i ++ [true] ++ zeros i
private def double (i j : ℕ) := zeros i ++ ([true] ++ zeros j ++ [true]) ++ zeros i

private abbrev Index (x y z : ℕ) :=
  (Fin z ⊕ Fin (y+1)) ⊕ (Fin (y+1) ⊕ (Fin (x+1) ⊕ Fin (x+1)))

private def encode (x y z : ℕ) : Index x y z → List Bool
  | .inl (.inl i) => zeros (i.val+1)
  | .inl (.inr i) => single i
  | .inr (.inl i) => double i x
  | .inr (.inr (.inl i)) => double i y
  | .inr (.inr (.inr i)) => double i z

private theorem idx (n : ℕ) (t : List Bool) : (zeros n ++ true :: t).idxOf true = n := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem inj {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    Function.Injective (encode x y z) := by
  rintro ((i|i)|(i|(i|i))) ((j|j)|(j|(j|j))) he <;>
    have c := congrArg (List.count true) he <;> have l := congrArg List.length he <;>
    have pos := congrArg (List.idxOf true) he <;>
    simp [encode, single, double, List.count_replicate, List.append_assoc, idx] at c l pos <;>
    simp_all <;> omega

private theorem rotated (x y z : ℕ) : (word x y z).IsRotated (word y z x) := by
  simpa [word, List.append_assoc] using (List.isRotated_append (l := run x) (l' := run y ++ run z))

private theorem of_infix {α : Type*} {w p : List α} (h : p <:+: w) : cyclicFactor w p := by
  obtain ⟨l, r, he⟩ := h
  refine ⟨r++l, ?_⟩
  rw [← he]
  simpa [List.append_assoc] using (List.isRotated_append (l := l) (l' := p++r))

private theorem trim {a b i : ℕ} (t : List Bool) (ha : i ≤ a) (hb : i ≤ b) :
    zeros i ++ t ++ zeros i <:+: zeros a ++ t ++ zeros b := by
  refine ⟨zeros (a-i), zeros (b-i), ?_⟩
  simp only [List.append_assoc]
  rw [← List.append_assoc (zeros _), ← List.replicate_add, show a-i+i=a by omega,
    ← List.replicate_add, show i+(b-i)=b by omega]

private theorem double_in {a b c i : ℕ} (ha : i ≤ a) (hc : i ≤ c) :
    cyclicFactor (word a b c) (double i b) := by
  apply of_infix
  apply (trim ([true] ++ zeros b ++ [true]) ha hc).trans
  exact ⟨[], [true], by simp [word, run, List.append_assoc]⟩

private theorem single_in {a b c i : ℕ} (ha : i ≤ a) (hb : i ≤ b) :
    cyclicFactor (word a b c) (single i) := by
  apply of_infix
  apply (trim [true] ha hb).trans
  exact ⟨[], [true] ++ run c, by simp [word, run, List.append_assoc]⟩

private theorem zero_in {a b c i : ℕ} (ha : i ≤ a) : cyclicFactor (word a b c) (zeros i) := by
  apply of_infix
  refine ⟨[], zeros (a-i) ++ [true] ++ run b ++ run c, ?_⟩
  simp only [List.nil_append, word, run, List.append_assoc]
  rw [← List.append_assoc (zeros i), ← List.replicate_add, show i+(a-i)=a by omega]

private theorem change_rotation {α : Type*} {u v p : List α} (h : u.IsRotated v)
    (hp : cyclicFactor v p) : cyclicFactor u p := by
  obtain ⟨t, ht⟩ := hp
  exact ⟨t, h.trans ht⟩

private theorem occurs {x y z : ℕ} (hxy : x < y) (hyz : y < z) (i : Index x y z) :
    encode x y z i ∈ circlePals id (word x y z) := by
  apply mem_circlePals.mpr
  have r := rotated x y z
  have s := r.trans (rotated y z x)
  have fw : cyclicFactor (word x y z) (encode x y z i) := by
    rcases i with ((i|i)|(i|(i|i)))
    · exact change_rotation s (zero_in (by have := i.isLt; omega))
    · exact change_rotation r (single_in (by have := i.isLt; omega) (by have := i.isLt; omega))
    · exact change_rotation s (double_in (by have := i.isLt; omega) (by have := i.isLt; omega))
    · exact double_in (by have := i.isLt; omega) (by have := i.isLt; omega)
    · exact change_rotation r (double_in (by have := i.isLt; omega) (by have := i.isLt; omega))
  refine ⟨?_, ?_, fw⟩ <;> rcases i with ((i|i)|(i|(i|i))) <;>
    simp [encode, reflect, single, double, List.append_assoc]

theorem count_lower {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    z+2*y+2*x+4 ≤ (circlePals id (word x y z)).card := by
  classical
  have sub : Finset.univ.image (encode x y z) ⊆ circlePals id (word x y z) := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact occurs hxy hyz i
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (inj hxy hyz), Finset.card_univ] at h
  simp [Index] at h
  omega

theorem exists_word (n : ℕ) (hn : 12 ≤ n) :
    ∃ w : List Bool, w.length = n ∧ (circlePals id w).card = 5*n/3-2 := by
  let k := n/3
  have hk : 4 ≤ k := by dsimp [k]; omega
  have build (x y z : ℕ) (hxy : x < y) (hyz : y < z) (len : x+y+z+3=n)
      (count : 5*n/3-2 ≤ z+2*y+2*x+4) :
      ∃ w : List Bool, w.length = n ∧ (circlePals id w).card = 5*n/3-2 := by
    have he := (word_length x y z).trans len
    exact ⟨_, he, Nat.le_antisymm (he ▸ upper_bound (θ := id) (fun _ => rfl) (word x y z) (he ▸ hn))
      (count.trans (count_lower hxy hyz))⟩
  by_cases h₀ : n%3 = 0
  · apply build (k-2) (k-1) k <;> dsimp [k] <;> omega
  by_cases h₁ : n%3 = 1
  · apply build (k-2) (k-1) (k+1) <;> dsimp [k] <;> omega
  · apply build (k-2) k (k+1) <;> dsimp [k] <;> omega
end Attainment
end CircularPalindromes

namespace CircularPalindromes
namespace Catalogue
open OMA.S_oeis_a247000

def bits (n v : ℕ) : List Bool := (List.range n).map v.testBit

@[simp] theorem bits_length (n v : ℕ) : (bits n v).length = n := by simp [bits]

def pack : List Bool → ℕ
  | [] => 0
  | b :: w => Nat.bit b (pack w)

theorem pack_lt (w : List Bool) : pack w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih => simpa [pack] using ih

theorem bit_pack (w : List Bool) (k : ℕ) (hk : k < w.length) : (pack w).testBit k = w[k] := by
  induction w generalizing k with
  | nil => simp at hk
  | cons a w ih =>
    cases k with
    | zero => simp [pack]
    | succ k => simpa [pack, Nat.testBit_bit_succ] using ih k (by simpa using hk)

theorem packed (w : List Bool) : bits w.length (pack w) = w := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simpa [bits] using bit_pack w i hi

theorem factor_eq {n v i m : ℕ} (hm : m ≤ n) :
    factor n v i m = ((bits n v).rotate i).take m := by
  apply List.ext_getElem
  · simp [factor, hm]
  · intro k h₁ h₂
    simp [factor, List.getElem_rotate, bits, Nat.add_comm]

theorem catalogue_pals {n : ℕ} (v : ℕ) (hn : 0 < n) :
    pals n v = circlePals id (bits n v) := by
  classical
  ext p
  simp only [pals, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, mem_circlePals]
  constructor
  · rintro ⟨⟨⟨i,m⟩, ⟨hi, hm₁, hm₂⟩, rfl⟩, hr⟩
    have he := factor_eq (v := v) (i := i) hm₂
    refine ⟨?_, by simpa [reflect] using hr.symm, ((bits n v).rotate i).drop m, i, ?_⟩
    · intro h
      have len := congrArg List.length h
      simp [factor] at len
      omega
    · simp [he]
  · rintro ⟨hne, hr, t, i, hi⟩
    have len := congrArg List.length hi
    simp only [List.length_rotate, bits_length, List.length_append] at len
    have ht := congrArg (List.take p.length) hi
    have hpos : 0 < p.length := List.length_pos_iff.mpr hne
    refine ⟨⟨(i%n, p.length), ⟨Nat.mod_lt _ hn, hpos, by omega⟩, ?_⟩,
      by simpa [reflect] using hr.symm⟩
    rw [factor_eq (by omega : p.length ≤ n)]
    change ((bits n v).rotate (i%n)).take p.length = p
    rw [show (bits n v).rotate (i%n) = (bits n v).rotate i by
      simpa only [bits_length] using List.rotate_mod (bits n v) i]
    simpa using ht

def expected (n : ℕ) : ℕ :=
  if n = 2 then 2 else if n < 12 then 3*n/2 else 5*n/3-2

theorem small_word_upper {w : List Bool} (hn : 2 ≤ w.length) (hs : w.length < 12) :
    (circlePals id w).card ≤ 3*w.length/2 := by
  by_cases h : symmetric id w
  · exact symmetric_bound (fun _ => rfl) h
  · have := nonsymmetric_bound w.length Bool id (fun _ => rfl) w rfl hn h
    omega

private def smallWitness (n : ℕ) := if n%2=0 then 3 else 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_lower {n : ℕ} (lo : 3 ≤ n) (hi : n < 12) :
    3*n/2 ≤ (pals n (smallWitness n)).card := by
  interval_cases n <;> decide

theorem sequence (n : ℕ) : a n = expected n := by
  by_cases large : 12 ≤ n
  · have hn : 0 < n := by omega
    have e : expected n = 5*n/3-2 := by simp [expected, show n ≠ 2 by omega, show ¬ n < 12 by omega]
    rw [e]
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro v _
      rw [catalogue_pals v hn]
      simpa using upper_bound (θ := id) (fun _ => rfl) (bits n v) (by simpa)
    · obtain ⟨w, hw, he⟩ := Attainment.exists_word n large
      have hin : pack w ∈ Finset.range (2^n) := Finset.mem_range.mpr (hw ▸ pack_lt w)
      have h := Finset.le_sup (f := fun v => (pals n v).card) hin
      change (pals n (pack w)).card ≤ a n at h
      rw [catalogue_pals _ hn, ← hw, packed, hw, he] at h
      exact h
  · by_cases lo : 3 ≤ n
    · have he : expected n = 3*n/2 := by simp [expected, show n ≠ 2 by omega, show n < 12 by omega]
      rw [he]
      apply Nat.le_antisymm
      · apply Finset.sup_le
        intro v _
        rw [catalogue_pals v (by omega)]
        simpa using small_word_upper (w := bits n v) (by simp; omega) (by simpa using large)
      · have pow : 4 ≤ 2^n := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n))
        have hin : smallWitness n ∈ Finset.range (2^n) := by
          apply Finset.mem_range.mpr
          unfold smallWitness
          split <;> omega
        exact (small_lower lo (by omega)).trans (Finset.le_sup (f := fun v => (pals n v).card) hin)
    · have hi : n ≤ 2 := by omega
      interval_cases n <;> decide
end Catalogue
end CircularPalindromes

namespace CircularPalindromes.Catalogue
open OMA.S_oeis_a247000 PowerSeries

theorem recurrence (n : ℕ) (hn : 14 < n) :
    (a n : ℤ) = a (n-1) + a (n-3) - a (n-4) := by
  simp only [sequence]
  by_cases h : n = 15
  · subst n
    decide
  · have step (k : ℕ) (hk : 12 ≤ k) : expected (k+3) = expected k + 5 := by
      have div : 5*(k+3)/3 = 5*k/3 + 5 := by omega
      simp (disch := omega) only [expected, if_neg]
      omega
    have a₁ := step (n-3) (by omega)
    have a₂ := step (n-4) (by omega)
    rw [show n-3+3 = n by omega] at a₁
    rw [show n-4+3 = n-1 by omega] at a₂
    omega

theorem corrected : type_of% @OMA.S_oeis_a247000.main := by
  refine ⟨recurrence, ?_⟩
  let F : PowerSeries ℤ := mk (fun n => if n = 0 then 0 else (a n : ℤ))
  change F * _ = _
  have den : F * ((X-1)^2 * (X^2+X+1)) = F-F*X^1-F*X^3+F*X^4 := by ring
  have num : (X * (X^13-X^12+X^11-X^10+X^9-X^8+X^7-X^6+X^3+2*X^2+X+1) : PowerSeries ℤ) =
      X^1+X^2+X^3+X^3+X^4-X^7+X^8-X^9+X^10-X^11+X^12-X^13+X^14 := by ring
  rw [den, num]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  by_cases hi : 14 < n
  · simp (disch := omega) only [if_neg, if_pos]
    linarith [recurrence n hi]
  · have h : n ≤ 14 := by omega
    interval_cases n <;> norm_num [sequence, expected]

theorem printed_recurrence_fails :
    ¬ ((a 7 : ℤ) = a (7-1) + a (7-3) - a (7-4)) := by
  simp only [sequence]
  decide
end CircularPalindromes.Catalogue

theorem OMA.solution : type_of% @OMA.S_oeis_a247000.main := CircularPalindromes.Catalogue.corrected
