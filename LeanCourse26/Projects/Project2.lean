module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter Topology Function

/--
https://eclass.aueb.gr/modules/document/file.php/MISC249/Sauer%20-%20Numerical%20Analysis%202e.pdf
https://wiki.math.ntnu.no/_media/ma2501/2015v/fixedpoint.pdf
-/
theorem Local_linear_convergence
    {f : ℝ → ℝ} {x_star : ℝ}
    (hx : x_star ∈ fixedPoints f)
    (h1 : ∃ r > 0, ∀ x ∈ Set.Ioo (x_star - r) (x_star + r), ContDiffAt ℝ 1 f x)
    (h2 : |deriv f x_star| < 1):
    ∃ δ > 0, ∀ x ∈ Metric.ball x_star δ,
      Tendsto (fun n => f^[n] x) atTop (𝓝 x_star) ∧
      ((∀ n, f^[n] x ≠ x_star) → deriv f x_star ≠ 0 →
        Tendsto (fun n => |f^[n + 1] x - x_star| / |f^[n] x - x_star|)
        atTop (𝓝 |deriv f x_star|)) := by
    obtain ⟨r, hr, hf⟩ := h1
    have hx1 : f x_star = x_star := by
      exact hx
    set ρ := (|deriv f x_star| + 1) / 2
    have hρ : 0 < ρ ∧ ρ < 1 := by
      constructor
      · simp [ρ]
        have hf : |deriv f x_star| ≥ 0 := by
          exact abs_nonneg (deriv f x_star)
        linarith
      · simp [ρ]
        linarith
    set ε := ρ - |deriv f x_star|
    have hε : ε > 0 := by
      simp [ε, ρ]
      rw [left_lt_add_div_two]
      exact h2
    have h4 : ContinuousAt (deriv f) x_star := by
      have hx2 : x_star ∈ Set.Ioo (x_star - r) (x_star + r) := by
        constructor
        · linarith
        · linarith
      have hx3 : ContDiffAt ℝ 1 f x_star := by
        apply hf
        exact hx2
      have hx4 : ContinuousAt (fderiv ℝ f) x_star := by
        exact hx3.continuousAt_fderiv one_ne_zero
      apply ContinuousAt.clm_apply hx4
      exact continuousAt_const
    have h5 := Metric.continuousAt_iff.mp h4 ε hε
    obtain ⟨δ1, hδ1, hf1⟩ := h5
    set δ := min r δ1
    have hδ : δ > 0 := by
      simp [δ]
      constructor
      · exact hr
      · exact hδ1
    use δ
    constructor
    · exact hδ
    · intro x hx2
      have h5 : ∀ x ∈ Metric.ball x_star δ, |deriv f x| < ρ := by
        intro x hx2
        rw [Metric.mem_ball, Real.dist_eq] at hx2
        have hx3 : |x - x_star| < δ1 := by
          have hδ3 : δ ≤ δ1 := by
            simp [δ]
          linarith
        simp [Real.dist_eq] at hf1
        have hf3 : |deriv f x - deriv f x_star| < ε := by
          apply hf1
          exact hx3
        have hf4 : |deriv f x| ≤ |deriv f x_star| + |deriv f x - deriv f x_star| := by
          have hf5 : |deriv f x| - |deriv f x_star| ≤ |deriv f x - deriv f x_star| := by
            exact IsAbsoluteValue.sub_abv_le_abv_sub abs (deriv f x) (deriv f x_star)
          linarith
        simp [ε] at hf3
        linarith

      have h01 : ∀ t ∈ Metric.ball x_star δ, DifferentiableAt ℝ f t := by
        intro t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht1 : t ∈ Set.Ioo (x_star - r) (x_star + r) := by
          have hδ3 : δ ≤ r := by
            simp [δ]
          have ht1 : |t - x_star| < r := by
            linarith
          rw [abs_lt] at ht1
          constructor
          · linarith
          · linarith
        have hf3 : ContDiffAt ℝ 1 f t := by
          apply hf
          exact ht1
        exact hf3.differentiableAt one_ne_zero
      have h6 : ∀ t ∈ Metric.ball x_star δ, f t ∈ Metric.ball x_star δ ∧
        |f t - x_star| ≤ ρ * |t - x_star| := by
        intro t ht
        have ht2 : |t - x_star| < δ := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          exact ht
        have h7 : ∃ ξ ∈ Metric.ball x_star δ, f t - f x_star = deriv f ξ * (t - x_star) := by
          by_cases ht1 : t = x_star
          · use t
            constructor
            · exact ht
            · rw [ht1]
              ring
          · rcases lt_or_gt_of_ne ht1 with h_l | h_r
            · have hu : ∀ u ∈ Set.Icc t x_star, u ∈ Metric.ball x_star δ := by
                intro u hu1
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                rw [abs_lt] at ht2
                constructor
                · linarith [hu1.1]
                · linarith [hu1.2]
              have hf3 : ContinuousOn f (Set.Icc t x_star) := by
                intro u hu1
                apply ContinuousAt.continuousWithinAt
                apply DifferentiableAt.continuousAt (𝕜 := ℝ)
                apply h01
                exact Metric.mem_ball.mpr (hu u hu1)
              have hf4 : DifferentiableOn ℝ f (Set.Ioo t x_star) := by
                intro u hu1
                apply DifferentiableAt.differentiableWithinAt
                apply h01
                apply hu
                exact Set.mem_Icc_of_Ioo hu1
              have hξ : ∃ ξ ∈ Set.Ioo t x_star, deriv f ξ = (f x_star - f t) / (x_star - t) := by
                apply exists_deriv_eq_slope
                · exact h_l
                · exact hf3
                · exact hf4
              obtain ⟨ξ, hξ1, hξ2⟩ := hξ
              use ξ
              constructor
              · apply hu
                exact Set.mem_Icc_of_Ioo hξ1
              · have ht3 : x_star - t ≠ 0 := by
                  exact sub_ne_zero.mpr (id (Ne.symm ht1))
                rw [eq_div_iff ht3] at hξ2
                linarith
            · have hu : ∀ u ∈ Set.Icc x_star t, u ∈ Metric.ball x_star δ := by
                intro u hu1
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                rw [abs_lt] at ht2
                constructor
                · linarith [hu1.1]
                · linarith [hu1.2]
              have hf3 : ContinuousOn f (Set.Icc x_star t) := by
                intro u hu1
                apply ContinuousAt.continuousWithinAt
                apply DifferentiableAt.continuousAt (𝕜 := ℝ)
                apply h01
                exact Metric.mem_ball.mpr (hu u hu1)
              have hf4 : DifferentiableOn ℝ f (Set.Ioo x_star t) := by
                intro u hu1
                apply DifferentiableAt.differentiableWithinAt
                apply h01
                apply hu
                exact Set.mem_Icc_of_Ioo hu1
              have hξ : ∃ ξ ∈ Set.Ioo x_star t, deriv f ξ = (f t - f x_star) / (t - x_star) := by
                apply exists_deriv_eq_slope
                · exact h_r
                · exact hf3
                · exact hf4
              obtain ⟨ξ, hξ1, hξ2⟩ := hξ
              use ξ
              constructor
              · apply hu
                exact Set.mem_Icc_of_Ioo hξ1
              · have ht3 : t - x_star ≠ 0 := by
                  exact sub_ne_zero.mpr ht1
                rw [eq_div_iff ht3] at hξ2
                linarith
        obtain ⟨ξ, hξ, hf3⟩ := h7
        rw [hx1] at hf3
        have hξ1 : |deriv f ξ| < ρ := by
          apply h5
          exact hξ
        have hf4 : |f t - x_star| = |deriv f ξ| * |t - x_star| := by
          rw [hf3, abs_mul]
        have hf5 : |f t - x_star| ≤ ρ * |t - x_star| := by
          rw [hf4]
          refine MulPosMono.mul_le_mul_of_nonneg_right ?_ ?_
          · exact abs_nonneg (t - x_star)
          · exact Std.le_of_lt (h5 ξ hξ)
        constructor
        · rw [Metric.mem_ball, Real.dist_eq]
          have h7 : ρ * |t - x_star| ≤ |t - x_star| := by
            refine mul_le_of_le_one_left ?_ ?_
            · exact abs_nonneg (t - x_star)
            · apply le_of_lt
              exact hρ.2
          linarith
        · exact hf5
      have h7 : Tendsto (fun n => f^[n] x) atTop (𝓝 x_star) := by
        have h7 : ∀ n : ℕ, f^[n] x ∈ Metric.ball x_star δ ∧
          |f^[n] x - x_star| ≤ ρ ^ n * |x - x_star| := by
          intro n
          induction n with
          | zero => simp [hx2]
          | succ n ih =>
            obtain ⟨hf2, hf3⟩ := ih
            rw [Function.iterate_succ_apply']
            obtain ⟨hf4, hf5⟩ := h6 (f^[n] x) hf2
            constructor
            · exact hf4
            · calc
                |f (f^[n] x) - x_star| ≤ ρ * |f^[n] x - x_star| := by exact hf5
                                     _ ≤ ρ * (ρ ^ n * |x - x_star|) := by gcongr
                                     _ ≤ ρ ^ (n + 1) * |x - x_star| := by
                                      ring_nf
                                      rfl
        rw [tendsto_iff_dist_tendsto_zero]
        apply squeeze_zero (g := fun n => ρ ^ n * |x - x_star|)
        · intro t
          exact dist_nonneg
        · intro t
          rw [Real.dist_eq]
          exact (h7 t).2
        · have hf2 : Tendsto (fun n => ρ ^ n) atTop (𝓝 0) := by
            apply tendsto_pow_atTop_nhds_zero_of_lt_one
            · apply le_of_lt
              exact hρ.1
            · exact hρ.2
          have hf3 : Tendsto (fun n => ρ ^ n * |x - x_star|) atTop (𝓝 (0 * |x - x_star|)) := by
            exact Tendsto.mul_const |x - x_star| hf2
          rw [zero_mul] at hf3
          exact hf3

      constructor
      · exact h7
      · intro hx3 h3
        have hf2 : |deriv f x_star| > 0 := by
          exact abs_pos.mpr h3
        nth_rw 1 [← hx1]
        simp [Function.iterate_succ_apply', ← abs_div]
        apply Tendsto.abs
        have hf3 : Tendsto (fun t => (f (x_star + t) - f x_star) / t)
          (𝓝[≠] 0) (𝓝 (deriv f x_star)) := by
          have h7 : HasDerivAt f (deriv f x_star) x_star := by
            apply DifferentiableAt.hasDerivAt
            apply h01
            exact Metric.mem_ball_self hδ
          have h8 := by
            exact hasDerivAt_iff_tendsto_slope_zero.mp h7
          have h9 : (fun t => t⁻¹ • (f (x_star + t) - f x_star))
            = (fun t => (f (x_star + t) - f x_star) / t) := by
            ext t
            rw [smul_eq_mul, div_eq_inv_mul]
          rw [h9] at h8
          exact h8
        have hf4 : Tendsto (fun n => f^[n] x - x_star) atTop (𝓝[≠] 0) := by
          apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          · have hf5 : Tendsto (fun n => f^[n] x - x_star) atTop (𝓝 (x_star - x_star)) := by
              exact h7.sub_const x_star
            rw [sub_self] at hf5
            exact hf5
          · apply Eventually.of_forall
            intro n
            rw [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero]
            exact hx3 n
        have hf5 := hf3.comp hf4
        simp only [Function.comp_def, add_sub_cancel] at hf5
        exact hf5



theorem Local_order_p_convergence
    {f : ℝ → ℝ} {x_star : ℝ} {p : ℕ}
    (hp : p > 1)
    (hx : x_star ∈ fixedPoints f)
    (h1 : ∃ r > 0, ∀ x ∈ Set.Ioo (x_star - r) (x_star + r), ContDiffAt ℝ p f x)
    (h2 : ∀ k : ℕ, 1 ≤ k → k < p → iteratedDeriv k f x_star = 0)
    (h3 : iteratedDeriv p f x_star ≠ 0):
    ∃ δ > 0, ∀ x ∈ Metric.ball x_star δ,
      Tendsto (fun n => f^[n] x) atTop (𝓝 x_star) ∧
      ((∀ n, f^[n] x ≠ x_star) →
        Tendsto (fun n => |f^[n + 1] x - x_star| / |f^[n] x - x_star| ^ p)
        atTop (𝓝 (|iteratedDeriv p f x_star| / (p.factorial : ℝ)))) := by
    sorry
