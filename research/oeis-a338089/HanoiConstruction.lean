import OMAStatements.S_oeis_a338089

namespace HanoiConstruction
open OMA.S_oeis_a338089

abbrev Peg := Fin 4
abbrev Cfg (n : ℕ) := Fin n → Peg

structure Pattern where
  a : Peg
  b : Peg
  c : Peg
  d : Peg
  e : Peg
  f : Peg
  g : Peg
  deriving DecidableEq

def Pattern.tail (t : Pattern) : Pattern := ⟨t.b,t.c,t.d,t.e,t.f,t.g,t.f⟩
def free (p x : Peg) : Prop := x ≠ p ∧ x ≠ p+1
instance (p x : Peg) : Decidable (free p x) := inferInstanceAs (Decidable (_ ∧ _))
def Safe (p : Peg) (t : Pattern) : Prop :=
  free p t.a ∧ free p t.b ∧ free p t.c ∧ free p t.d ∧
  free p t.e ∧ free p t.f ∧ free p t.g
instance (p : Peg) (t : Pattern) : Decidable (Safe p t) := by unfold Safe; infer_instance

def extend {n : ℕ} (s : Cfg n) (p : Peg) : Cfg (n+1) := Fin.lastCases p s
@[simp] theorem extend_last {n : ℕ} (s : Cfg n) (p : Peg) :
    extend s p (Fin.last n) = p := Fin.lastCases_last
@[simp] theorem extend_cast {n : ℕ} (s : Cfg n) (p : Peg) (i : Fin n) :
    extend s p i.castSucc = s i := Fin.lastCases_castSucc i

def config : (n : ℕ) → Pattern → Cfg n
  | 0, _ => Fin.elim0
  | n+1,t => extend (config n t.tail) t.a

theorem config_free (p : Peg) (n : ℕ) (t : Pattern) (h : Safe p t) :
    ∀ i, free p (config n t i) := by
  induction n generalizing t with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [config] using h.1
    · have ht : Safe p t.tail := by simp_all [Safe, Pattern.tail]
      simpa [config] using ih t.tail ht j

theorem reach_add {n k l : ℕ} {s t u : Cfg n}
    (h : Reach k s t) (g : Reach l t u) : Reach (k+l) s u := by
  induction k generalizing s with
  | zero => change s=t at h; subst t; simpa using g
  | succ k ih =>
    obtain ⟨v,hv,hr⟩ := h
    rw [Nat.succ_add]
    exact ⟨v,hv,ih hr⟩

theorem lift_step {n : ℕ} {s t : Cfg n} (p : Peg) (h : Step s t) :
    Step (extend s p) (extend t p) := by
  obtain ⟨d,hd,rfl⟩ := h
  refine ⟨d.castSucc,?_,?_⟩
  · intro e
    refine Fin.lastCases ?_ (fun j => ?_) e
    · intro hbad
      have := d.isLt
      change n < d.val at hbad
      omega
    · intro hj
      simpa using hd j (by exact hj)
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d))]
    · by_cases hj : j=d
      · subst j; simp
      · have hj' : j.castSucc ≠ d.castSucc := fun he => hj (Fin.castSucc_injective _ he)
        simp [Function.update_of_ne hj, Function.update_of_ne hj']

theorem lift_reach {n k : ℕ} {s t : Cfg n} (p : Peg) (h : Reach k s t) :
    Reach k (extend s p) (extend t p) := by
  induction k generalizing s with
  | zero => change s=t at h; rw [h]; rfl
  | succ k ih =>
    obtain ⟨u,hs,hu⟩ := h
    exact ⟨extend u p,lift_step p hs,ih hu⟩

theorem largest_step {n : ℕ} {s : Cfg n} (p : Peg) (h : ∀ i, free p (s i)) :
    Step (extend s p) (extend s (p+1)) := by
  refine ⟨Fin.last n,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · intro _; simpa [free] using h j
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

structure Rule (I : Type) where
  src : Pattern
  dst : Pattern
  children : List I

variable {I : Type} (rules : I → Rule I)

def Chain (p : Peg) (a : Pattern) (q : Peg) (b : Pattern) : List I → Prop
  | [] => p=q ∧ a=b
  | [i] => (rules i).src=a ∧ (rules i).dst=b ∧ p=q
  | i::j::rest => (rules i).src=a ∧ Safe p (rules i).dst ∧
      Chain (p+1) (rules i).dst q b (j::rest)

def chainDec (p : Peg) (a : Pattern) (q : Peg) (b : Pattern) :
    (l : List I) → Decidable (Chain rules p a q b l)
  | [] => by unfold Chain; infer_instance
  | [_] => by unfold Chain; infer_instance
  | i::j::rest => by
      letI := chainDec (p+1) (rules i).dst q b (j::rest)
      unfold Chain
      infer_instance

def cost (v : I → ℕ) : List I → ℕ
  | [] => 0
  | [i] => v i
  | i::j::rest => v i + (cost v (j::rest) + 1)

def lengthAt : ℕ → I → ℕ
  | 0,_ => 0
  | n+1,i => cost (lengthAt n) (rules i).children

theorem chain_reach (n : ℕ) (v : I → ℕ)
    (ih : ∀ i, Reach (v i) (config n (rules i).src) (config n (rules i).dst))
    (p : Peg) (a : Pattern) (q : Peg) (b : Pattern) (l : List I)
    (h : Chain rules p a q b l) :
    Reach (cost v l) (extend (config n a) p) (extend (config n b) q) := by
  match l with
  | [] => obtain ⟨rfl,rfl⟩ := h; rfl
  | [i] =>
    obtain ⟨hs,he,rfl⟩ := h
    simpa [cost,←hs,←he] using lift_reach p (ih i)
  | i::j::rest =>
    obtain ⟨hs,hsafe,hr⟩ := h
    have part := lift_reach p (ih i)
    rw [hs] at part
    have step := largest_step p (config_free p n _ hsafe)
    have lastPart := chain_reach n v ih (p+1) _ q b (j::rest) hr
    exact reach_add part ⟨_,step,lastPart⟩

theorem legal (valid : ∀ i, Chain rules (rules i).src.a (rules i).src.tail
    (rules i).dst.a (rules i).dst.tail (rules i).children) :
    ∀ n i, Reach (lengthAt rules n i) (config n (rules i).src) (config n (rules i).dst) := by
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro i
    exact chain_reach rules n _ ih _ _ _ _ _ (valid i)

def tower (p : Peg) : Pattern := ⟨p,p,p,p,p,p,p⟩
theorem tower_config (p : Peg) (n : ℕ) : config n (tower p) = fun _ => p := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [config,tower]
    · simp only [config,extend_cast]
      exact congrFun ih j

def residual (n : ℕ) (i : I) : ℤ :=
  (lengthAt rules (n+5) i : ℤ) - lengthAt rules (n+4) i -
    lengthAt rules (n+3) i - lengthAt rules (n+2) i + 2*lengthAt rules n i

theorem cost_difference (a b c d e : I → ℕ) (l : List I) :
    (cost a l : ℤ) - cost b l - cost c l - cost d l + 2*cost e l =
      (l.map (fun i => (a i : ℤ) - b i - c i - d i + 2*e i)).sum := by
  match l with
  | [] => simp [cost]
  | [i] => simp [cost]
  | i::j::rest =>
    have h := cost_difference a b c d e (j::rest)
    simp only [cost, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons] at h ⊢
    linarith

theorem residual_succ (n : ℕ) (i : I) :
    residual rules (n+1) i = ((rules i).children.map (residual rules n)).sum :=
  cost_difference _ _ _ _ _ _

theorem residual_sign (r : I → ℤ) (h : ∀ i, residual rules 5 i = r i)
    (eig : ∀ i, ((rules i).children.map r).sum = -r i) (n : ℕ) :
    ∀ i, residual rules (n+5) i = (-1:ℤ)^n * r i := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro i
    rw [Nat.succ_add,residual_succ]
    have hfun : residual rules (n+5) = fun j => (-1:ℤ)^n*r j := funext ih
    rw [hfun]
    have mult (l : List I) :
        (l.map (fun j => (-1:ℤ)^n*r j)).sum = (-1:ℤ)^n*(l.map r).sum := by
      induction l with
      | nil => simp
      | cons j l ihl => simp [ihl, mul_add]
    rw [mult, eig, pow_succ]
    ring

end HanoiConstruction
