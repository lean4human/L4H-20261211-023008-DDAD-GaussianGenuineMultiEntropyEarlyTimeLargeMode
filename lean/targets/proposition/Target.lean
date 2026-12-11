import Mathlib

def wishpool_target_prop : Prop :=
  let offDiagonal := fun (a : ℝ) (N : ℕ) =>
    let t := a ^ 2 - 1
    (t * ((N : ℝ) - 2) -
      Real.sqrt t * Real.sqrt (t * (N : ℝ) ^ 2 + 4 * ((N : ℝ) - 1))) /
      (2 * a * ((N : ℝ) - 1))
  let Mode := fun (parties : List ℕ) => Σ k : Fin parties.length, Fin (parties.get k)
  let kernel := fun (parties : List ℕ) (a : ℝ) (q qPrime : Mode parties → ℝ) =>
    let precision : Matrix (Mode parties) (Mode parties) ℝ :=
      fun i j => if i = j then a else offDiagonal a parties.sum
    let quadratic := fun (x : Mode parties → ℝ) =>
      Finset.univ.sum (fun i => x i * Matrix.mulVec precision x i)
    Real.sqrt (Matrix.det (Real.pi⁻¹ • precision)) *
      Real.exp (-(quadratic q + quadratic qPrime) / 2)
  let partition := fun (R : Type) [Fintype R] (parties : List ℕ)
      (twist : Fin parties.length → Equiv.Perm R) (a : ℝ) =>
    MeasureTheory.integral MeasureTheory.volume (fun x : R → Mode parties → ℝ =>
      Finset.univ.prod (fun i : R =>
        kernel parties a (x i) (fun p => x (twist p.1 i) p)))
  let tripartite := fun (m : ℕ) (a : ℝ) =>
    partition (Fin 3 × Fin 3) [m, 1, 1]
      (fun k => if k = 0 then Equiv.prodCongr (finRotate 3) (Equiv.refl (Fin 3))
        else if k = 1 then Equiv.prodCongr (Equiv.refl (Fin 3)) (finRotate 3)
        else Equiv.refl _) a
  let bipartite := fun (left right : ℕ) (a : ℝ) =>
    partition (Fin 3) [left, right]
      (fun k => if k = 0 then finRotate 3 else Equiv.refl _) a
  let genuine := fun (m : ℕ) (a : ℝ) =>
    -(1 / 6 : ℝ) * Real.log (tripartite m a) +
      (1 / 4 : ℝ) * (Real.log (bipartite (m + 1) 1 a) +
        Real.log (bipartite 2 m a) + Real.log (bipartite (1 + m) 1 a))
  ∃ (F : ℝ → ℝ) (A δ : ℝ), 1 < A ∧ 0 < δ ∧
    (∀ a : ℝ, (A ≤ a ∨ (1 < a ∧ a < 1 + δ)) →
      Filter.Tendsto (fun m : ℕ => genuine (m + 1) a) Filter.atTop (nhds (F a))) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun a : ℝ => F a - (-(1 / 6 : ℝ) * Real.log a +
        (1 / 12 : ℝ) * Real.log (8 / 3) - 1 / (12 * a ^ 2)))
      (fun a : ℝ => (a ^ 4)⁻¹) ∧
    Asymptotics.IsEquivalent (nhdsWithin (1 : ℝ) (Set.Ioi 1))
      F (fun a : ℝ => -(3 / 16 : ℝ) * (a - 1) ^ 2)
