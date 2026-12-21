import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Asymptotics
open scoped Topology

namespace DDAD

noncomputable def squeezeParameter (a : ℝ) : ℝ := 3 * (a ^ 2 - 1) / 4

noncomputable def limitValue (a : ℝ) : ℝ :=
  Real.log ((1 + 2 * squeezeParameter a) / (1 + squeezeParameter a) ^ 2) / 12

noncomputable def finiteValue (m : ℕ) (a : ℝ) : ℝ :=
  let u := squeezeParameter a
  let h := ((m : ℝ) + 1)⁻¹
  let d := 1 + 2 * u
  Real.log ((d - u * h) ^ 2 / ((1 + u) ^ 2 * (d - 2 * u * h))) / 12

private theorem parameter_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ squeezeParameter a := by
  unfold squeezeParameter
  have h : 0 ≤ (a - 1) * (a + 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem finiteValue_tendsto (a : ℝ) (ha : 1 ≤ a) :
    Tendsto (fun m : ℕ => finiteValue (m + 1) a) atTop (𝓝 (limitValue a)) := by
  let u := squeezeParameter a
  have hu : 0 ≤ u := parameter_nonneg ha
  let f : ℝ → ℝ := fun h =>
    Real.log ((1 + 2 * u - u * h) ^ 2 /
      ((1 + u) ^ 2 * (1 + 2 * u - 2 * u * h))) / 12
  have hf : ContinuousAt f 0 := by
    unfold f
    have h1 : 0 < 1 + u := by positivity
    have h2 : 0 < 1 + 2 * u := by positivity
    have hden : ((1 + u) ^ 2 * (1 + 2 * u - 2 * u * (0 : ℝ))) ≠ 0 := by
      simpa using (mul_pos (pow_pos h1 2) h2).ne'
    have hnum : (1 + 2 * u - u * (0 : ℝ)) ^ 2 ≠ 0 := by
      simpa using (pow_pos h2 2).ne'
    exact ((by fun_prop : ContinuousAt (fun h : ℝ => (1 + 2 * u - u * h) ^ 2) 0).div
      (by fun_prop) hden).log (div_ne_zero hnum hden) |>.div_const 12
  have hcast : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hrecip : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have comp : Tendsto (fun m : ℕ => f (((m : ℝ) + 2)⁻¹)) atTop (𝓝 (f 0)) :=
    hf.tendsto.comp hrecip
  have hlim : f 0 = limitValue a := by
    have hd : 1 + 2 * u ≠ 0 := (show 0 < 1 + 2 * u by positivity).ne'
    have h1 : 1 + u ≠ 0 := (show 0 < 1 + u by positivity).ne'
    change Real.log ((1 + 2 * u - u * 0) ^ 2 /
      ((1 + u) ^ 2 * (1 + 2 * u - 2 * u * 0))) / 12 =
      Real.log ((1 + 2 * u) / (1 + u) ^ 2) / 12
    simp only [mul_zero, sub_zero]
    apply congrArg (fun x : ℝ => Real.log x / 12)
    field_simp [hd, h1]
  rw [hlim] at comp
  apply comp.congr
  intro m
  have he : (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  change f (((m : ℝ) + 2)⁻¹) = finiteValue (m + 1) a
  rw [he]
  rfl

private theorem log_one_add_remainder {x : ℝ} (hx : |x| ≤ 1 / 3) :
    |Real.log (1 + x) - x| ≤ (3 / 2) * x ^ 2 := by
  have hxlow : -(1 / 3 : ℝ) ≤ x := (abs_le.mp hx).1
  have hp : 0 < 1 + x := by linarith
  have hupper := Real.log_le_sub_one_of_pos hp
  have hlower := Real.one_sub_inv_le_log_of_pos hp
  have hrem : x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := by
    calc
      x - Real.log (1 + x) ≤ x - (1 - (1 + x)⁻¹) := sub_le_sub_left hlower x
      _ = x ^ 2 / (1 + x) := by
        field_simp [hp.ne']
        ring
  have hbound : x ^ 2 / (1 + x) ≤ (3 / 2) * x ^ 2 := by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ (3 / 2 : ℝ) * (1 + x) - 1 by linarith)]
  rw [abs_of_nonpos (by linarith : Real.log (1 + x) - x ≤ 0)]
  linarith

private theorem limeq_at_large (a : ℝ) (ha : 1 ≤ a) :
    limitValue a = -(1 / 6 : ℝ) * Real.log a + Real.log (8 / 3) / 12 +
      (Real.log (1 - (3 * a ^ 2)⁻¹) - 2 * Real.log (1 + (3 * a ^ 2)⁻¹)) / 12 := by
  let v : ℝ := (3 * a ^ 2)⁻¹
  have ha0 : 0 < a := by linarith
  have ha2 : 1 ≤ a ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ a + 1 by linarith)]
  have hv : v ≤ 1 / 3 := by
    dsimp [v]
    simp only [← one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hv0 : 0 < v := by dsimp [v]; positivity
  have hm : 0 < 1 - v := by linarith
  have hp : 0 < 1 + v := by linarith
  have he : (1 + 2 * squeezeParameter a) / (1 + squeezeParameter a) ^ 2 =
      (8 / 3 : ℝ) / a ^ 2 * ((1 - v) / (1 + v) ^ 2) := by
    have hq : (1 + squeezeParameter a) ≠ 0 := by
      have := parameter_nonneg ha
      linarith
    unfold squeezeParameter at hq ⊢
    dsimp [v]
    field_simp [ha0.ne', hq, hp.ne']
    ring
  rw [limitValue, he]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by norm_num : (8 / 3 : ℝ) ≠ 0) (pow_ne_zero 2 ha0.ne'),
    Real.log_div hm.ne' (pow_ne_zero 2 hp.ne'), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem limitValue_large :
    IsBigO atTop
      (fun a : ℝ => limitValue a - (-(1 / 6 : ℝ) * Real.log a +
        (1 / 12 : ℝ) * Real.log (8 / 3) - 1 / (12 * a ^ 2)))
      (fun a : ℝ => (a ^ 4)⁻¹) := by
  rw [isBigO_iff]
  use (1 / 24 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  let v : ℝ := (3 * a ^ 2)⁻¹
  have ha0 : 0 < a := by linarith
  have ha2 : 1 ≤ a ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ a + 1 by linarith)]
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv : |v| ≤ 1 / 3 := by
    rw [abs_of_nonneg hv0]
    dsimp [v]
    simp only [← one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  let eMinus := Real.log (1 - v) + v
  let ePlus := Real.log (1 + v) - v
  have heMinus : |eMinus| ≤ (3 / 2) * v ^ 2 := by
    simpa [eMinus, sub_eq_add_neg] using
      (log_one_add_remainder (x := -v) (by simpa only [abs_neg] using hv))
  have hePlus : |ePlus| ≤ (3 / 2) * v ^ 2 := log_one_add_remainder hv
  have hscale : 1 / (12 * a ^ 2) = v / 4 := by
    dsimp [v]
    field_simp [ha0.ne']
    ring
  have hdiff : limitValue a - (-(1 / 6 : ℝ) * Real.log a +
      (1 / 12 : ℝ) * Real.log (8 / 3) - 1 / (12 * a ^ 2)) =
      (eMinus - 2 * ePlus) / 12 := by
    rw [limeq_at_large a ha, hscale]
    change _ + (Real.log (1 - v) - 2 * Real.log (1 + v)) / 12 - _ = _
    unfold eMinus ePlus
    ring
  rw [hdiff, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (a ^ 4)⁻¹ by positivity)]
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 12 by norm_num)]
  have htri : |eMinus - 2 * ePlus| ≤ (9 / 2) * v ^ 2 := by
    have h := abs_sub_le eMinus 0 (2 * ePlus)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at h
    linarith
  have hrhs : (9 / 2 : ℝ) * v ^ 2 / 12 = (1 / 24) * (a ^ 4)⁻¹ := by
    dsimp [v]
    field_simp [ha0.ne']
    ring
  rw [← hrhs]
  exact div_le_div_of_nonneg_right htri (by norm_num)

private noncomputable def weakAmplitude (a : ℝ) : ℝ :=
  (3 * (a + 1) / 4) / (1 + squeezeParameter a)

private noncomputable def weakArgument (a : ℝ) : ℝ :=
  -((a - 1) * weakAmplitude a) ^ 2

theorem limitValue_weak :
    IsEquivalent (nhdsWithin (1 : ℝ) (Set.Ioi 1)) limitValue
      (fun a => -(3 / 16 : ℝ) * (a - 1) ^ 2) := by
  let l := nhdsWithin (1 : ℝ) (Set.Ioi 1)
  have ha : ∀ᶠ a in l, 1 < a := eventually_mem_nhdsWithin
  have hamp : Tendsto weakAmplitude l (𝓝 (3 / 2 : ℝ)) := by
    have h : ContinuousAt weakAmplitude 1 := by
      unfold weakAmplitude
      exact (by fun_prop : ContinuousAt (fun a : ℝ => 3 * (a + 1) / 4) 1).div
        (by unfold squeezeParameter; fun_prop) (by norm_num [squeezeParameter])
    have ht := h.tendsto.mono_left (show l ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
    norm_num [weakAmplitude, squeezeParameter] at ht
    exact ht
  have hid : Tendsto (fun a : ℝ => a - 1) l (𝓝 0) := by
    have h : Tendsto (fun a : ℝ => a) l (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have ht : Tendsto weakArgument l (𝓝 0) := by
    have hu := ((hid.mul hamp).pow 2).neg
    change Tendsto (fun a => -((a - 1) * weakAmplitude a) ^ 2) l (𝓝 0)
    simpa using hu
  have hp : ∀ᶠ a in l, 0 < 1 + weakArgument a := by
    have hu : Tendsto (fun a => 1 + weakArgument a) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht
    exact hu.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hneg : ∀ᶠ a in l, weakArgument a < 0 := ha.mono fun a ha' => by
    have hden : 0 < 1 + squeezeParameter a := by
      linarith [parameter_nonneg ha'.le]
    unfold weakArgument weakAmplitude
    have hm : 0 < (a - 1) * (3 * (a + 1) / 4 / (1 + squeezeParameter a)) :=
      mul_pos (by linarith) (div_pos (by linarith) hden)
    exact neg_neg_of_pos (pow_pos hm 2)
  have hrec : Tendsto (fun a => (1 + weakArgument a)⁻¹) l (𝓝 1) := by
    have hu : Tendsto (fun a => 1 + weakArgument a) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht
    simpa using hu.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog : Tendsto (fun a => Real.log (1 + weakArgument a) / weakArgument a) l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrec
    · filter_upwards [hp, hneg] with a hp' hn
      apply (le_div_iff_of_neg hn).2
      linarith [Real.log_le_sub_one_of_pos hp']
    · filter_upwards [hp, hneg] with a hp' hn
      apply (div_le_iff_of_neg hn).2
      have he : 1 - (1 + weakArgument a)⁻¹ = (1 + weakArgument a)⁻¹ * weakArgument a := by
        field_simp [show 1 + weakArgument a ≠ 0 from hp'.ne']
        ring
      rw [← he]
      exact Real.one_sub_inv_le_log_of_pos hp'
  have hfactor : Tendsto (fun a => (4 / 9 : ℝ) * weakAmplitude a ^ 2) l (𝓝 1) := by
    convert (tendsto_const_nhds (x := (4 / 9 : ℝ))).mul (hamp.pow 2) using 1
    norm_num
  apply isEquivalent_of_tendsto_one
  have hprod : Tendsto (fun a => (Real.log (1 + weakArgument a) / weakArgument a) *
      ((4 / 9 : ℝ) * weakAmplitude a ^ 2)) l (𝓝 1) := by
    simpa only [one_mul] using hlog.mul hfactor
  apply hprod.congr'
  filter_upwards [ha, hneg] with a ha' hn
  have hd : 1 + squeezeParameter a ≠ 0 := by linarith [parameter_nonneg ha'.le]
  have hsq : a - 1 ≠ 0 := (sub_pos.mpr ha').ne'
  have harg : (1 + 2 * squeezeParameter a) / (1 + squeezeParameter a) ^ 2 =
      1 + weakArgument a := by
    unfold weakArgument weakAmplitude
    rw [show (a - 1) * (3 * (a + 1) / 4 / (1 + squeezeParameter a)) =
        squeezeParameter a / (1 + squeezeParameter a) by
      rw [← mul_div_assoc]
      apply congrArg (fun x : ℝ => x / (1 + squeezeParameter a))
      unfold squeezeParameter
      ring]
    field_simp [hd]
    ring
  change (Real.log (1 + weakArgument a) / weakArgument a) *
      ((4 / 9 : ℝ) * weakAmplitude a ^ 2) =
    limitValue a / (-(3 / 16 : ℝ) * (a - 1) ^ 2)
  rw [limitValue, harg]
  field_simp [hn.ne, hsq]
  unfold weakArgument
  ring

end DDAD
