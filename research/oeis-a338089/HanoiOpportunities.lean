import HanoiTables

namespace HanoiOpportunities

open HanoiConstruction HanoiCertificate

abbrev Mask := BitVec 4
abbrev Word := List Peg
abbrev Lang := Set Word

def allowed (m : Mask) (p : Peg) : Bool := m.getLsbD p.val
def admits (m : Mask) : Lang := {w | ∀ p ∈ w, allowed m p = true}
def eps : Lang := {[]}
def cat (a b : Lang) : Lang := {w | ∃ u ∈ a, ∃ v ∈ b, u ++ v = w}
def lang : List Mask → Lang
  | [] => eps
  | m::ms => cat (admits m) (lang ms)

theorem cat_assoc (a b c : Lang) : cat (cat a b) c = cat a (cat b c) := by
  ext w
  constructor
  · rintro ⟨_, ⟨u,hu,v,hv,rfl⟩, z,hz,rfl⟩
    exact ⟨u,hu,_,⟨v,hv,z,hz,rfl⟩,(List.append_assoc ..).symm⟩
  · rintro ⟨u,hu,_,⟨v,hv,z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,v,hv,rfl⟩,z,hz,List.append_assoc ..⟩

theorem cat_left_eps (a : Lang) : cat eps a = a := by
  ext w
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    have h : u=[] := hu
    simpa [h] using hv
  · intro h
    exact ⟨[],rfl,w,h,rfl⟩

theorem cat_right_eps (a : Lang) : cat a eps = a := by
  ext w
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    have h : v=[] := hv
    simpa [h] using hu
  · intro h
    exact ⟨w,h,[],rfl,List.append_nil _⟩

theorem mask_subset : ∀ a b : Mask, a &&& b = a → ∀ p : Peg,
    allowed a p = true → allowed b p = true := by decide +kernel

theorem mask_inter : ∀ a b : Mask, ∀ p : Peg,
    allowed (a &&& b) p = (allowed a p && allowed b p) := by decide +kernel

theorem admits_append (m : Mask) (u v : Word) :
    u++v ∈ admits m ↔ u ∈ admits m ∧ v ∈ admits m := by
  simp only [admits,Set.mem_ofPred_eq,List.mem_append]
  grind

theorem absorbs (a b : Mask) (h : a &&& b=a) :
    cat (admits a) (admits b) = admits b ∧ cat (admits b) (admits a) = admits b := by
  have sub : admits a ⊆ admits b := fun _ hw p hp => mask_subset a b h p (hw p hp)
  have empty : [] ∈ admits a := by simp [admits]
  constructor <;> ext w
  · constructor
    · rintro ⟨u,hu,v,hv,rfl⟩; exact (admits_append ..).mpr ⟨sub hu,hv⟩
    · intro hw; exact ⟨[],empty,w,hw,rfl⟩
  · constructor
    · rintro ⟨u,hu,v,hv,rfl⟩; exact (admits_append ..).mpr ⟨hu,sub hv⟩
    · intro hw; exact ⟨w,hw,[],empty,List.append_nil _⟩

theorem admits_zero : admits 0 = eps := by
  ext w
  cases w with
  | nil => simp [admits,eps]
  | cons p w =>
    have h : ∀ q : Peg, allowed 0 q=false := by decide +kernel
    constructor
    · intro hw
      have hp := hw p List.mem_cons_self
      rw [h p] at hp
      contradiction
    · rintro ⟨⟩

def push (a : Mask) : List Mask → List Mask
  | [] => if a=0 then [] else [a]
  | b::bs => if a &&& b = a then b::bs else if b &&& a = b then push a bs else a::b::bs

theorem push_correct (a : Mask) (l : List Mask) :
    lang (push a l) = cat (admits a) (lang l) := by
  induction l with
  | nil =>
    by_cases h : a=0
    · subst a
      change eps = cat (admits 0) eps
      rw [admits_zero,cat_left_eps]
    · simp only [push,if_neg h,lang]
  | cons b bs ih =>
    by_cases h : a &&& b=a
    · simp [push,h,lang,←cat_assoc,(absorbs a b h).1]
    · by_cases g : b &&& a=b
      · simp [push,h,g,ih,lang,←cat_assoc,(absorbs b a g).2]
      · simp [push,h,g,lang]

def reduce (s : List Mask) := s.foldr push []

theorem reduce_correct (s : List Mask) : lang (reduce s) = lang s := by
  induction s with
  | nil => rfl
  | cons a s ih => exact (push_correct a (reduce s)).trans (congrArg (cat (admits a)) ih)

theorem lang_append (a b : List Mask) : lang (a++b) = cat (lang a) (lang b) := by
  induction a with
  | nil => simp [lang,cat_left_eps]
  | cons a l ih => simp [lang,ih,cat_assoc]

theorem map_correct (l : List Mask) (c : Mask) (w : Word) :
    w ∈ lang (l.map (· &&& c)) ↔ w ∈ lang l ∧ w ∈ admits c := by
  induction l generalizing w with
  | nil =>
    change w=[] ↔ w=[] ∧ _
    constructor
    · rintro rfl; exact ⟨rfl,by simp [admits]⟩
    · exact And.left
  | cons a l ih =>
    have split (u : Word) : u ∈ admits (a &&& c) ↔ u ∈ admits a ∧ u ∈ admits c := by
      simp [admits,mask_inter,forall_and]
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨ha,hc⟩ := (split u).mp hu
      obtain ⟨hl,hd⟩ := (ih v).mp hv
      exact ⟨⟨u,ha,v,hl,rfl⟩,(admits_append ..).mpr ⟨hc,hd⟩⟩
    · rintro ⟨⟨u,hu,v,hv,rfl⟩,hw⟩
      obtain ⟨hc,hd⟩ := (admits_append ..).mp hw
      exact ⟨u,(split u).mpr ⟨hu,hc⟩,v,(ih v).mpr ⟨hv,hd⟩,rfl⟩

def openAt : Peg → Mask
  | 0 => 6
  | 1 => 12
  | 2 => 9
  | _ => 3

theorem openAt_spec : ∀ p e : Peg, allowed (openAt p) e = true ↔ free e p := by
  decide +kernel

def maskOf : {n : ℕ} → Cfg n → Mask
  | 0,_ => 15
  | n+1,s => maskOf (fun j : Fin n => s j.castSucc) &&& openAt (s (Fin.last n))

theorem mask_extend {n : ℕ} (s : Cfg n) (p : Peg) :
    maskOf (extend s p) = maskOf s &&& openAt p := by simp [maskOf,extend_last,extend_cast]

theorem maskOf_spec {n : ℕ} (s : Cfg n) (e : Peg) :
    allowed (maskOf s) e = true ↔ ∀ d, free e (s d) := by
  induction n with
  | zero =>
    have h : ∀ q : Peg, allowed 15 q=true := by decide +kernel
    exact ⟨fun _ d => Fin.elim0 d,fun _ => h e⟩
  | succ n ih =>
    change allowed (maskOf (fun j : Fin n => s j.castSucc) &&& openAt _) e = true ↔ _
    rw [mask_inter,Bool.and_eq_true,ih,openAt_spec]
    exact ⟨fun h d => Fin.lastCases h.2 (fun j => h.1 j) d,
      fun h => ⟨fun j => h j.castSucc,h _⟩⟩

def segments (f : Task → List Mask) (p : Peg) : List Task → List Mask
  | [] => []
  | j::js => (f j).map (· &&& openAt p) ++ segments f (p+1) js

def advance (f : Task → List Mask) (i : Task) :=
  reduce (segments f (rules i).src.a (rules i).children)

def signature : ℕ → Task → List Mask
  | 0,_ => [15]
  | n+1,i => advance (signature n) i

def raw : ℕ → Task → List Mask
  | 0,_ => [15]
  | n+1,i => segments (raw n) (rules i).src.a (rules i).children

def liftVisits {n : ℕ} (f : Task → List (Cfg n)) (p : Peg) : List Task → List (Cfg (n+1))
  | [] => []
  | j::js => (f j).map (fun s => extend s p) ++ liftVisits f (p+1) js

def visits : (n : ℕ) → Task → List (Cfg n)
  | 0,_ => [Fin.elim0]
  | n+1,i => liftVisits (visits n) (rules i).src.a (rules i).children

theorem lift_masks {n : ℕ} (f : Task → List (Cfg n)) (p : Peg) (cs : List Task) :
    (liftVisits f p cs).map maskOf = segments (fun j => (f j).map maskOf) p cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons j cs ih =>
    simp [liftVisits,segments,List.map_append,List.map_map,Function.comp_def,mask_extend,ih]

theorem visit_masks (n : ℕ) (i : Task) : (visits n i).map maskOf = raw n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [visits,raw,lift_masks,ih]

theorem segments_congr {f g : Task → List Mask} (h : ∀ i, lang (f i) = lang (g i))
    (p : Peg) (cs : List Task) : lang (segments f p cs) = lang (segments g p cs) := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    have hm : lang ((f c).map (· &&& openAt p)) = lang ((g c).map (· &&& openAt p)) := by
      ext w
      rw [map_correct,map_correct,h c]
    simp only [segments,lang_append,hm,ih (p+1)]

theorem signature_correct (n : ℕ) : ∀ i : Task, lang (signature n i) = lang (raw n i) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    exact (reduce_correct _).trans (segments_congr ih _ _)

def endpoint (p : Pattern) : Mask :=
  openAt p.a &&& openAt p.b &&& openAt p.c &&& openAt p.d &&&
    openAt p.e &&& openAt p.f &&& openAt p.g

set_option maxRecDepth 120000
set_option maxHeartbeats 40000000

theorem depth_four : ∀ i : Task, signature 4 i =
    reduce [endpoint (rules i).src,endpoint (rules i).dst] := by decide +kernel

theorem fixed_point : ∀ i : Task, advance (fun j =>
    reduce [endpoint (rules j).src,endpoint (rules j).dst]) i =
    reduce [endpoint (rules i).src,endpoint (rules i).dst] := by decide +kernel

theorem stationary (b : ℕ) : ∀ i : Task, signature (b+4) i =
    reduce [endpoint (rules i).src,endpoint (rules i).dst] := by
  induction b with
  | zero => exact depth_four
  | succ b ih =>
    intro i
    change advance (signature (b+4)) i = _
    rw [funext ih]
    exact fixed_point i

theorem endpoints_suffice (b : ℕ) (i : Task) : lang (raw (b+4) i) =
    cat (admits (endpoint (rules i).src)) (admits (endpoint (rules i).dst)) := by
  rw [← signature_correct,stationary,reduce_correct]
  simp [lang,cat_right_eps]

#print axioms endpoints_suffice

theorem parking_along_visits (b : ℕ) (i : Task) :
    lang ((visits (b+4) i).map maskOf) =
      cat (admits (endpoint (rules i).src)) (admits (endpoint (rules i).dst)) := by
  rw [visit_masks,endpoints_suffice]

#print axioms parking_along_visits

end HanoiOpportunities
