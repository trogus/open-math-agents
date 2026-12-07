import HanoiTables

namespace HanoiCertificate
open HanoiConstruction OMA.S_oeis_a338089

set_option maxRecDepth 65000
set_option maxHeartbeats 20000000

instance (p : Peg) (a : Pattern) (q : Peg) (b : Pattern) (l : List Task) :
    Decidable (Chain rules p a q b l) := chainDec rules p a q b l

theorem table_valid : ∀ i : Task, Chain rules (rules i).src.a (rules i).src.tail
    (rules i).dst.a (rules i).dst.tail (rules i).children := by decide +kernel

theorem zero_values : ∀ i : Task, values 0 i = 0 := by decide +kernel
theorem step_values : ∀ n : Fin 10, ∀ i : Task,
    values (n.val+1) i = cost (values n.val) (rules i).children := by decide +kernel

theorem initial_length (n : ℕ) (hn : n ≤ 10) (i : Task) :
    lengthAt rules n i = values n i := by
  induction n generalizing i with
  | zero => exact (zero_values i).symm
  | succ n ih =>
    have eq : lengthAt rules n = values n := funext (ih (by omega))
    simpa [lengthAt,eq] using (step_values ⟨n,by omega⟩ i).symm

theorem base_table : ∀ i : Task, (values 10 i : ℤ) - values 9 i - values 8 i -
    values 7 i + 2*values 5 i = r i := by decide +kernel
theorem eigen_table : ∀ i : Task, ((rules i).children.map r).sum = -r i := by decide +kernel

theorem base_res (i : Task) : residual rules 5 i = r i := by
  change (lengthAt rules 10 i : ℤ) - lengthAt rules 9 i - lengthAt rules 8 i -
    lengthAt rules 7 i + 2*lengthAt rules 5 i = r i
  rw [initial_length 10 (by decide),initial_length 9 (by decide),
    initial_length 8 (by decide),initial_length 7 (by decide),initial_length 5 (by decide)]
  exact base_table i

abbrev pathLength (n : ℕ) := lengthAt rules n 0

theorem exists_path (n : ℕ) :
    Reach (pathLength n) (fun _ : Fin n => (0 : Fin 4)) (fun _ => 3) := by
  have h := legal rules table_valid n 0
  have hs : (rules 0).src = tower 0 := by decide +kernel
  have he : (rules 0).dst = tower 3 := by decide +kernel
  simpa [hs,he,tower_config] using h

theorem actual_le (n : ℕ) : a n ≤ pathLength n :=
  Nat.sInf_le (exists_path n)

theorem conjectured_path_recurrence (n : ℕ) (hn : 9 < n) :
    (pathLength n : ℤ) = pathLength (n-1) + pathLength (n-2) +
      pathLength (n-3) - 2*pathLength (n-5) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+10 := ⟨n-10,by omega⟩
  have h := residual_sign rules r base_res eigen_table j 0
  have z : r 0 = 0 := by decide +kernel
  rw [z,mul_zero] at h
  unfold HanoiConstruction.residual at h
  change (lengthAt rules (j+10) 0 : ℤ) = _ 
  have h1 : j+10-1=j+9 := by omega
  have h2 : j+10-2=j+8 := by omega
  have h3 : j+10-3=j+7 := by omega
  have h5 : j+10-5=j+5 := by omega
  rw [h1,h2,h3,h5]
  dsimp only [pathLength]
  linarith

theorem initial_path_lengths :
    (List.range 10).map pathLength = [0,3,10,21,40,75,134,233,400,683] := by
  have h : (List.range 10).map pathLength = (List.range 10).map (fun n => values n 0) :=
    List.map_congr_left (fun n hn => initial_length n (by simpa using (Nat.le_of_lt (List.mem_range.mp hn))) 0)
  rw [h]
  decide +kernel

#print axioms actual_le
#print axioms conjectured_path_recurrence
#print axioms initial_path_lengths

end HanoiCertificate
