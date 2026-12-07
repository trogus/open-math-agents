import OMAStatements.S_oeis_a152139
import OverlapBoundary

namespace OverlapBoundary
open OMA.S_oeis_a152139

def restrict {n q : ℕ} (w : Words (Fin q)) (i : Bool) (t : Fin n) := w i t

theorem catalogue_overlap {n q : ℕ} (w : Words (Fin q)) (i j : Bool) (s : Fin n) :
    cor (restrict w i) (restrict w j) s = true ↔ overlap n w i j (n-s.val) := by
  simp only [cor,restrict,overlap]
  constructor
  · intro h t ht
    have bound := s.isLt
    have heq : n-(n-s.val) = s.val := by omega
    rw [heq]
    exact of_decide_eq_true h ⟨t,by omega⟩ ⟨s.val+t,by omega⟩ rfl
  · intro h
    apply decide_eq_true
    intro t k eq
    have h₁ := s.isLt
    have h₂ := k.isLt
    rw [eq]
    simpa [show n-(n-s.val)=s.val by omega] using h t.val (by omega)

theorem same_catalogue_matrix {n q r : ℕ} {w : Words (Fin q)} {v : Words (Fin r)}
    (h : sameProfile n w v) :
    corMat (restrict w false : Fin n → _) (restrict w true) =
      corMat (restrict v false) (restrict v true) := by
  have entry (i j : Bool) :
      cor (restrict w i : Fin n → _) (restrict w j) = cor (restrict v i) (restrict v j) := by
    funext s
    have hi := s.isLt
    have he := (catalogue_overlap w i j s).trans
      ((h i j _ (by omega) (by omega)).trans (catalogue_overlap v i j s).symm)
    exact Bool.eq_iff_iff.mpr he
  simp only [corMat,entry]

theorem restrict_ne {n q : ℕ} {w : Words (Fin q)} (h : different n w) :
    (restrict w false : Fin n → _) ≠ restrict w true := by
  obtain ⟨j,hj,ne⟩ := h
  exact fun eq => ne (congrFun eq ⟨j,hj⟩)

theorem member_iff {n q : ℕ} {M : Quad n} :
    M ∈ attained n q ↔ ∃ X Y : Fin n → Fin q, X ≠ Y ∧ corMat X Y = M := by
  classical
  simp [attained]

theorem fourAt_catalogue {n q : ℕ} (hn : 0 < n) (hq : 4 ≤ q)
    (h : fourAt n) : b n q = b n 4 := by
  classical
  have eqsets : attained n q = attained n 4 := by
    ext M
    simp only [member_iff]
    constructor
    · rintro ⟨X,Y,ne,rfl⟩
      let w : Words (Fin q) := fun i t =>
        (if i then Y else X) ⟨t % n,Nat.mod_lt _ hn⟩
      have ex : (restrict w false : Fin n → _) = X := by
        funext t
        simp [restrict,w,Nat.mod_eq_of_lt t.isLt]
      have ey : (restrict w true : Fin n → _) = Y := by
        funext t
        simp [restrict,w,Nat.mod_eq_of_lt t.isLt]
      have diff : different n w := by
        by_contra! hh
        unfold different at hh
        push Not at hh
        apply ne
        rw [← ex, ← ey]
        exact funext fun t => hh t.val t.isLt
      obtain ⟨v,hv,same⟩ := h _ w diff
      exact ⟨restrict v false,restrict v true,restrict_ne hv,
        by simpa only [ex,ey] using (same_catalogue_matrix same).symm⟩
    · rintro ⟨X,Y,ne,rfl⟩
      let f : Fin 4 → Fin q := Fin.castLE hq
      have inj : Function.Injective f := fun a b e => Fin.ext (congrArg (Fin.val (n:=q)) e)
      have eq (A B : Fin n → Fin 4) : cor (f ∘ A) (f ∘ B) = cor A B := by
        funext s
        simp [cor,inj.eq_iff]
      exact ⟨f ∘ X,f ∘ Y,fun he => ne (funext fun t => inj (congrFun he t)),
        by simp [corMat,eq]⟩
  simp only [b,eqsets]

#print axioms fourAt_catalogue
end OverlapBoundary
