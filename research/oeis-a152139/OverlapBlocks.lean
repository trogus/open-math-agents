import OverlapBoundary

/-! Uniform substitution preserves the complete ordered overlap profile.
At a shift inside a block, a comparison splits at the two sets of block
boundaries into full suffix-prefix matches of the original blocks. -/
namespace OverlapBoundary

def substitute {α} (k : ℕ) (blocks : Words α) (labels : Words Bool) : Words α :=
  fun i t => blocks (labels i (t/k)) (t%k)

theorem read_block {α} {k u : ℕ} (hk : 0 < k) (hu : u < k) (blocks : Words α)
    (labels : Words Bool) (i : Bool) (p : ℕ) :
    substitute k blocks labels i (u+p*k) = blocks (labels i p) u := by
  simp [substitute,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]

theorem block_profile_oneway {α β} {k m : ℕ} (hk : 0 < k)
    {x : Words α} {y : Words β} (h : sameProfile k x y) (a : Words Bool)
    (i j : Bool) {l : ℕ} (hl : l ≤ m*k) (ov : overlap (m*k) (substitute k x a) i j l) :
    overlap (m*k) (substitute k y a) i j l := by
  intro t ht
  let s := m*k-l
  let p := (s+t)/k
  let q := t/k
  let u := (s+t)%k
  let v := t%k
  have hu : u < k := Nat.mod_lt _ hk
  have hv : v < k := Nat.mod_lt _ hk
  have hp : u+p*k = s+t := by simpa [u,p,Nat.mul_comm k] using Nat.mod_add_div (s+t) k
  have hq : v+q*k = t := by simpa [v,q,Nat.mul_comm k] using Nat.mod_add_div t k
  have hst : s+t < m*k := by dsimp [s]; omega
  have cut : p*k+k ≤ m*k := by
    have hp' : p < m := (Nat.div_lt_iff_lt_mul hk).mpr hst
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hp')
  change substitute k y a i (s+t) = substitute k y a j t
  rw [← hp,← hq,read_block hk hu,read_block hk hv]
  by_cases huv : v ≤ u
  · let z := u-v
    have hz : z < k := by dsimp [z]; omega
    have align : z+p*k = s+q*k := by dsimp [z]; omega
    have whole : overlap k x (a i p) (a j q) (k-z) := by
      intro b hb
      have lo : b+q*k < l := by dsimp [s] at align; omega
      have e := ov (b+q*k) lo
      change substitute k x a i (s+(b+q*k)) = substitute k x a j (b+q*k) at e
      rw [show s+(b+q*k) = (z+b)+p*k by omega,
        read_block hk (show z+b < k by omega),read_block hk (show b < k by omega)] at e
      simpa [show k-(k-z)=z by omega] using e
    have out := (h (a i p) (a j q) (k-z) (by omega) (by omega)).mp whole v (by dsimp [z]; omega)
    simpa [show k-(k-z)+v=u by dsimp [z]; omega] using out
  · let z := v-u
    have hz : z < k := by dsimp [z]; omega
    have align : p*k = s+(z+q*k) := by dsimp [z]; omega
    have whole : overlap k x (a j q) (a i p) (k-z) := by
      intro b hb
      have lo : (z+b)+q*k < l := by dsimp [s] at align; omega
      have e := ov ((z+b)+q*k) lo
      change substitute k x a i (s+((z+b)+q*k)) = substitute k x a j ((z+b)+q*k) at e
      rw [show s+((z+b)+q*k) = b+p*k by omega,read_block hk (show b < k by omega),
        read_block hk (show z+b < k by omega)] at e
      simpa [show k-(k-z)=z by omega] using e.symm
    have out := (h (a j q) (a i p) (k-z) (by omega) (by omega)).mp whole u (by dsimp [z]; omega)
    simpa [show k-(k-z)+u=v by dsimp [z]; omega] using out.symm

theorem substitution_profile {α β} {k : ℕ} (hk : 0 < k) {x : Words α} {y : Words β}
    (h : sameProfile k x y) (a : Words Bool) (m : ℕ) :
    sameProfile (m*k) (substitute k x a) (substitute k y a) := by
  intro i j l _ hl
  exact ⟨block_profile_oneway hk h a i j hl,
    block_profile_oneway hk (fun i j l h₁ h₂ => (h i j l h₁ h₂).symm) a i j hl⟩

#print axioms substitution_profile

theorem substitute_four {α} {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (blocks : Words α)
    (hb : different k blocks) (a : Words Bool) (h : fourAt k)
    (hw : different (m*k) (substitute k blocks a)) :
    ∃ z : Words (Fin 4), different (m*k) z ∧
      sameProfile (m*k) (substitute k blocks a) z := by
  obtain ⟨v,_,hv⟩ := h _ blocks hb
  have he := substitution_profile hk hv a m
  refine ⟨substitute k v a,?_,he⟩
  by_contra! no
  unfold different at no
  push Not at no
  have hit : overlap (m*k) (substitute k v a) false true (m*k) := by
    simpa [overlap] using no
  have bad := (he false true _ (Nat.mul_pos hm hk) le_rfl).mpr hit
  exact Bool.false_ne_true ((full hw false true).mp bad)

#print axioms substitute_four
end OverlapBoundary
