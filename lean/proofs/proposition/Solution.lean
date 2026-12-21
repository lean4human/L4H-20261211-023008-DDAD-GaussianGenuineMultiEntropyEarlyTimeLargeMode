-- trureturing-ref: a93c5b1722f76d03b631f0503463b336677b31b9
import Target
import DDADReplica

open Filter
open scoped Topology
open D5.S3.Quantum.Entanglement.GaussianMultiEntropyAsymptotic

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  refine ⟨DDAD.limitValue, 2, 1, by norm_num, by norm_num, ?_,
    DDAD.limitValue_large, DDAD.limitValue_weak⟩
  intro a ha
  have ha' : 1 ≤ a := ha.elim (fun h => by linarith) (fun h => h.1.le)
  apply (DDAD.finiteValue_tendsto a ha').congr
  intro m
  symm
  change (-(1 / 6 : ℝ) * Real.log (Z3 3 (m + 1) 1 1 a) +
    (1 / 4 : ℝ) * (Real.log (Z2 3 ((m + 1) + 1) 1 a) +
      Real.log (Z2 3 2 (m + 1) a) + Real.log (Z2 3 (1 + (m + 1)) 1 a))) =
     DDAD.finiteValue (m + 1) a
  rw [DDAD.replica_unscaled _ _ (by omega) ha', DDAD.replica_equals_finiteValue _ _ (by omega) ha']
