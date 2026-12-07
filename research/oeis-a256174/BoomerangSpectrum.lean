import Mathlib

/-! Spectral restrictions for paths of positive rational shears. -/
namespace BoomerangSpectrum

structure M where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def start : M := ⟨1,0,0,1⟩

def step (h : ℝ) (up : Bool) (m : M) : M :=
  if up then ⟨m.a+h*m.c, m.b+h*m.d, m.c, m.d⟩
  else ⟨m.a, m.b, m.c+h*m.a, m.d+h*m.b⟩

def path (h : ℝ) : List Bool → M
  | [] => start
  | x::xs => step h x (path h xs)

lemma shear_norm (x y h : ℝ) (hh : 0 ≤ h) :
    (x+h*y)^2+y^2 ≤ Real.exp h*(x^2+y^2) := by
  let q := 1+h+h^2/2+h^3/6
  have hq : q ≤ Real.exp h := by
    have H := Real.sum_le_exp_of_nonneg hh 4
    norm_num [Finset.sum_range_succ, Nat.factorial, q] at H ⊢
    linarith
  by_cases hz : h = 0
  · simp [hz]
  have hpos : 0 < q-1 := by
    have hp : 0 < h := lt_of_le_of_ne hh (Ne.symm hz)
    dsimp [q]
    nlinarith [sq_nonneg h, mul_nonneg hh (sq_nonneg h)]
  have hident : (q-1)*(q*(x^2+y^2)-((x+h*y)^2+y^2)) =
      ((q-1)*x-h*y)^2 + (h^4*(h^2+3)/36)*y^2 := by dsimp [q]; ring
  have H : 0 ≤ (q-1)*(q*(x^2+y^2)-((x+h*y)^2+y^2)) := by rw [hident]; positivity
  have := nonneg_of_mul_nonneg_right H hpos
  exact (by linarith : (x+h*y)^2+y^2 ≤ q*(x^2+y^2)).trans
    (mul_le_mul_of_nonneg_right hq (by positivity))

lemma upper_norm (h : ℝ) (hh : 0 ≤ h) (w : List Bool) :
    ((path h w).a+(path h w).b)^2 + ((path h w).c+(path h w).d)^2 ≤
      2*Real.exp ((w.length:ℝ)*h) := by
  induction w with
  | nil => norm_num [path,start]
  | cons x w ih =>
    let m := path h w
    have scaled := mul_le_mul_of_nonneg_left ih (Real.exp_pos h).le
    change Real.exp h*((m.a+m.b)^2+(m.c+m.d)^2) ≤ _ at scaled
    have E : 2*Real.exp (((x::w).length:ℝ)*h) =
        Real.exp h*(2*Real.exp ((w.length:ℝ)*h)) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
      ring
    rw [E]
    cases x with
    | true =>
      have H := shear_norm (m.a+m.b) (m.c+m.d) h hh
      change (m.a+h*m.c+(m.b+h*m.d))^2+(m.c+m.d)^2 ≤ _
      exact (by linarith only [H] : _ ≤ Real.exp h*((m.a+m.b)^2+(m.c+m.d)^2)).trans scaled
    | false =>
      have H := shear_norm (m.c+m.d) (m.a+m.b) h hh
      change (m.a+m.b)^2+(m.c+h*m.a+(m.d+h*m.b))^2 ≤ _
      exact (by linarith only [H] : _ ≤ Real.exp h*((m.a+m.b)^2+(m.c+m.d)^2)).trans scaled

lemma trace_data (h : ℝ) (hh : 0 ≤ h) (w : List Bool) :
    let m := path h w
    1 ≤ m.a ∧ 1 ≤ m.d ∧ (w.count true:ℝ)*h ≤ m.b ∧ (w.count false:ℝ)*h ≤ m.c ∧
      2+(w.count true:ℝ)*(w.count false:ℝ)*h^2 ≤ m.a+m.d ∧ m.a*m.d-m.b*m.c = 1 := by
  induction w with
  | nil => norm_num [path,start]
  | cons x w ih =>
    let m := path h w
    obtain ⟨ha,hd,hb,hc,ht,hdet⟩ := ih
    change 1 ≤ m.a at ha
    change 1 ≤ m.d at hd
    change _ ≤ m.b at hb
    change _ ≤ m.c at hc
    change _ ≤ m.a+m.d at ht
    change m.a*m.d-m.b*m.c=1 at hdet
    have hbp : 0 ≤ m.b := le_trans (by positivity) hb
    have hcp : 0 ≤ m.c := le_trans (by positivity) hc
    have hht := mul_le_mul_of_nonneg_left hb hh
    have hhf := mul_le_mul_of_nonneg_left hc hh
    cases x <;> simp [path, step] <;> dsimp [m] at * <;>
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [mul_nonneg hh hbp, mul_nonneg hh hcp,
        mul_nonneg hh (sub_nonneg.mpr ha), mul_nonneg hh (sub_nonneg.mpr hd)]

/-- For a returning balanced word, its eigenvalue meets both spectral bounds. -/
theorem balanced_bounds (h : ℝ) (hh : 0 ≤ h) (w : List Bool) (s : ℕ)
    (hu : w.count true=s) (hl : w.count false=s) (hsize : w.length = 2*s)
    (t : ℝ) (ht : 0 < t) (h₁ : (path h w).a+(path h w).b=t)
    (h₂ : (path h w).c+(path h w).d=t) :
    2+((s:ℝ)*h)^2 ≤ t + 1/t ∧ t ≤ Real.exp ((s:ℝ)*h) := by
  obtain ⟨_,_,_,_,htr,hd⟩ := trace_data h hh w
  have heq : (path h w).a + (path h w).d = t + 1/t := by
    have B : (path h w).b=t-(path h w).a := by linarith
    have C : (path h w).c=t-(path h w).d := by linarith
    rw [B,C] at hd
    field_simp
    nlinarith
  constructor
  · rw [← heq]
    rw [hu,hl] at htr
    nlinarith
  · have H := upper_norm h hh w
    rw [h₁,h₂,hsize] at H
    have E : Real.exp (((2*s:ℕ):ℝ)*h) = Real.exp ((s:ℝ)*h)^2 := by
      push_cast
      rw [show (2:ℝ)*s*h = (s:ℝ)*h+(s:ℝ)*h by ring, Real.exp_add]
      ring
    rw [E] at H
    nlinarith [Real.exp_pos ((s:ℝ)*h)]

def flip (m : M) : M := ⟨m.d,m.c,m.b,m.a⟩

lemma flip_path (h : ℝ) (w : List Bool) :
    path h (w.map Bool.not) = flip (path h w) := by
  induction w with
  | nil => rfl
  | cons op w ih => cases op <;> simp [path, step, flip, ih]

/-- The list is in outermost-operation-first order. A reciprocal exchanges
the two shears, and the starting column (1,1) is invariant under swapping. -/
def encode : List Bool → List Bool
  | [] => []
  | true::w => true::encode w
  | false::w => (encode w).map Bool.not

def column (h : ℝ) : List Bool → ℝ × ℝ
  | [] => (1,1)
  | true::w => let z := column h w; (z.1+h*z.2,z.2)
  | false::w => let z := column h w; (z.2,z.1)

theorem column_encode (h : ℝ) (w : List Bool) :
    column h w = ((path h (encode w)).a+(path h (encode w)).b,
      (path h (encode w)).c+(path h (encode w)).d) := by
  induction w with
  | nil => simp [column, encode, path, start]
  | cons op w ih =>
    cases op
    · simp [column,encode,flip_path,flip,ih,add_comm]
    · simp [column,encode,path,step,ih]
      ring

theorem original_bounds (h : ℝ) (hh : 0 ≤ h) (w : List Bool) (s : ℕ)
    (hu : (encode w).count true=s) (hl : (encode w).count false=s)
    (hs : (encode w).length=2*s) (t : ℝ) (ht : 0<t) (ret : column h w=(t,t)) :
    2+((s:ℝ)*h)^2 ≤ t+1/t ∧ t ≤ Real.exp ((s:ℝ)*h) := by
  rw [column_encode, Prod.mk.injEq] at ret
  exact balanced_bounds h hh _ s hu hl hs t ht ret.1 ret.2

/-- A single residue test eliminates positive run lengths that cannot
extend a fixed prefix to the prescribed return eigenvalue. -/
lemma next_congruence (n a prev prevPrev D : ℤ)
    (ok : D ∣ a*prev+n^2*prevPrev) :
    a*prev ≡ -(n^2*prevPrev) [ZMOD D] := by
  rw [Int.modEq_iff_dvd]
  have h : -(n^2*prevPrev) - a*prev = -(a*prev+n^2*prevPrev) := by ring
  rw [h]
  exact dvd_neg.mpr ok

#print axioms original_bounds
#print axioms next_congruence

end BoomerangSpectrum
