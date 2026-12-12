import Target

open scoped BigOperators

private theorem ncard_eq_indicator_sum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {u | p u}.ncard = ∑ u, (if p u then (1 : ℕ) else 0) := by
  classical
  have hset : (↑(Finset.univ.filter p) : Set (Fin n)) = {u | p u} := by
    ext u
    simp
  calc
    _ = (↑(Finset.univ.filter p) : Set (Fin n)).ncard := congrArg Set.ncard hset.symm
    _ = (Finset.univ.filter p).card := Set.ncard_coe_finset _
    _ = _ := (Finset.sum_boole p Finset.univ).symm

private theorem cycle_degree_count {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i)
    (ha : ∀ u, VegaAllowed dY dR (f u)) :
    VegaDegree dY dR f (.cycleX .red) + VegaDegree dY dR f (.cycleY .red) +
      (VegaDegree dY dR f (.cycleX .blue) + VegaDegree dY dR f (.cycleY .blue)) +
      (VegaDegree dY dR f (.cycleX .green) + VegaDegree dY dR f (.cycleY .green)) =
    2 * n + VegaClassSize f .apexX + VegaClassSize f .apexY := by
  classical
  have htwo : 2 * n = ∑ _u : Fin n, (2 : ℕ) := by simp [Nat.mul_comm]
  rw [htwo]
  unfold VegaDegree VegaClassSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hu := ha u
  clear ha
  cases hf : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward]
  all_goals (rename_i c; cases c <;> simp_all)

private theorem border_degree_count {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i)
    (ha : ∀ u, VegaAllowed dY dR (f u))
    (c : VegaColor) (v : VegaVertex i) (hv : VegaAllowed dY dR v)
    (hcolor : VegaBorderColor v = some c) :
    VegaDegree dY dR f v + VegaDegree dY dR f (.cycleX c) +
      VegaDegree dY dR f (.cycleY c) +
      {u | (VegaBorderColor (f u)).isSome ∧ VegaBorderColor (f u) ≠ some c ∧
        ¬ VegaAdj dY dR v (f u)}.ncard =
    n + VegaBorderSize f c := by
  classical
  have hone : n = ∑ _u : Fin n, (1 : ℕ) := by simp
  conv_rhs =>
    arg 1
    rw [hone]
  unfold VegaDegree VegaBorderSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  cases v <;> simp [VegaBorderColor] at hcolor
  all_goals
    subst c
    have hu := ha u
    clear ha
    cases hf : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor]
  all_goals first | (split_ifs <;> omega) | (rename_i col; cases col <;> simp_all)

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i _ dY dR f h
  dsimp only
  constructor
  · have hcount := congrArg (fun a : ℕ => (a : ℚ)) (cycle_degree_count dY dR f h.1)
    push_cast at hcount
    unfold VegaColorSlack VegaSlack
    linarith
  · intro c v hv hcolor
    have hcount := congrArg (fun a : ℕ => (a : ℚ))
      (border_degree_count dY dR f h.1 c v hv hcolor)
    push_cast at hcount
    unfold VegaColorSlack VegaSlack
    linarith
