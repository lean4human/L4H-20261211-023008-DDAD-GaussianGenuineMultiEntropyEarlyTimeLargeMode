import D5.S3.Quantum.Entanglement.GaussianMultiEntropy.ReplicaThree
import DDADScalar
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace DDAD

open D5.S3.Quantum.Entanglement.GaussianMultiEntropyAsymptotic
open D5.S3.Quantum.Entanglement.GaussianMultiEntropy.ReplicaThree
open D5.S3.Quantum.Entanglement.GaussianMultiEntropy.ReplicaThreeScalar

private theorem partyMatrix_posDef (a : ℝ) (parties : List ℕ)
    (ha : 1 ≤ a) (hN : 3 ≤ parties.sum) :
    (partyMatrix a parties).PosDef := by
  obtain ⟨hα, hε, hε1⟩ := symmetric_parameters a parties.sum ha hN
  rw [partyMatrix_projection_formula a parties (by omega) hα.ne']
  exact (uniform_precision_pos_def _ hε hε1).smul hα

private theorem tripartite_normalization (m : ℕ) (a : ℝ) (hm : 1 ≤ m) (ha : 1 ≤ a) :
    Z3 1 m 1 1 a = 1 := by
  let : Unique (Replica3 1) :=
    { default := (0, 0), uniq := fun x => Subsingleton.elim _ _ }
  exact replica_integral_singleton [m, 1, 1] _
    (partyMatrix_posDef a [m, 1, 1] ha (by simp; omega)) (twists3 1)

private theorem bipartite_normalization (l r : ℕ) (a : ℝ)
    (hN : 3 ≤ l + r) (ha : 1 ≤ a) :
    Z2 1 l r a = 1 := by
  exact replica_integral_singleton [l, r] _
    (partyMatrix_posDef a [l, r] ha (by simpa using hN)) (twists2 1)

theorem replica_unscaled (m : ℕ) (a : ℝ) (hm : 1 ≤ m) (ha : 1 ≤ a) :
    -(1 / 6 : ℝ) * Real.log (Z3 3 m 1 1 a) +
      (1 / 4 : ℝ) * (Real.log (Z2 3 (m + 1) 1 a) +
        Real.log (Z2 3 2 m a) + Real.log (Z2 3 (1 + m) 1 a)) =
      GM3 3 m 1 1 a := by
  have h1 : Z2 1 (m + 1) 1 a = 1 := bipartite_normalization _ _ _ (by omega) ha
  have h2 : Z2 1 2 m a = 1 := bipartite_normalization _ _ _ (by omega) ha
  have h3 : Z2 1 (1 + m) 1 a = 1 := bipartite_normalization _ _ _ (by omega) ha
  simp only [GM3, S3, S2, tripartite_normalization m a hm ha, h1, h2, h3, one_pow, div_one]
  norm_num
  ring

theorem replica_equals_finiteValue (m : ℕ) (a : ℝ) (hm : 1 ≤ m) (ha : 1 ≤ a) :
    GM3 3 m 1 1 a = finiteValue m a := by
  rw [GM3_three_closed m 1 1 a (by omega) (by decide) (by decide) ha]
  simp only [Nat.cast_one]
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let u := squeezeParameter a
  let h := ((m : ℝ) + 1)⁻¹
  let k := kappa ((m : ℝ) + 1 + 1) a
  have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
  have hk : k = u * h := by
    unfold k kappa u squeezeParameter h
    field_simp [hm1]
    ring
  change Real.log ((1 + k * pairSum m 1 1) ^ 2 /
    (cut k m 1 1 * cut k 1 m 1 * cut k 1 m 1)) / 12 =
      Real.log ((1 + 2 * u - u * h) ^ 2 /
        ((1 + u) ^ 2 * (1 + 2 * u - 2 * u * h))) / 12
  have hu : h * ((m : ℝ) + 1) = 1 := inv_mul_cancel₀ hm1
  have hcutA : cut k m 1 1 = 1 + 2 * u - 2 * u * h := by
    rw [cut, hk]
    linear_combination (2 * u) * hu
  have hcutB : cut k 1 m 1 = 1 + u := by
    rw [cut, hk]
    linear_combination u * hu
  have hfull : 1 + k * pairSum m 1 1 = 1 + 2 * u - u * h := by
    rw [pairSum, hk]
    linear_combination (2 * u) * hu
  rw [hcutA, hcutB, hfull]
  apply congrArg (fun x : ℝ => Real.log x / 12)
  ring

end DDAD
