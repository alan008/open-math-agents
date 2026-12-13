import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two limits of the discrete Fourier transform

Source: https://mathoverflow.net/questions/497312
Credit: @alan008

Related work: https://mathoverflow.net/a/497452 uses periodization on the
integer side. See also P. Zlatos, https://doi.org/10.4115/jla.2021.13.7,
for a general approximation framework.

The question asks for a rigorous sense of convergence. We use sequential
convergence along every convergent sequence of grid frequencies, and exhibit
such a sequence at every frequency. Frequencies on the torus are represented
by real lifts. Integer indices may be negative or outside the fundamental
domain. We use the positive exponential sign of the question.

The same length-N DFT acts on two different sample vectors. For summable
sequences on the integers, take a centred truncation. For continuous functions
of compact support on the line, sample with spacing 1 / sqrt N and give each
point that mass. Centring keeps both halves of the real line in view.
-/

noncomputable section
open Filter Topology MeasureTheory

namespace OMA.S_mo_497312

/-- N consecutive representatives, including zero when N is positive. -/
def grid (N : ℕ) : Finset ℤ :=
  Finset.Ico (-((N / 2 : ℕ) : ℤ)) ((N : ℤ) - ((N / 2 : ℕ) : ℤ))

def phase (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)

/-- The unnormalized finite Fourier transform, evaluated at the integer mode j. -/
def dft (N : ℕ) (g : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑ k ∈ grid N, g k * phase ((k : ℝ) * ((j : ℝ) / N))

def mesh (N : ℕ) : ℝ := (Real.sqrt N)⁻¹

/-- Convergence on the torus and on the line, including moving frequencies. -/
theorem main :
    (∀ θ : ℝ, ∃ j : ℕ → ℤ, Tendsto (fun N => (j N : ℝ) / N) atTop (𝓝 θ)) ∧
    (∀ g : ℤ → ℂ, Summable g → ∀ (θ : ℝ) (j : ℕ → ℤ),
      Tendsto (fun N => (j N : ℝ) / N) atTop (𝓝 θ) →
      Tendsto (fun N => dft N g (j N)) atTop
        (𝓝 (∑' k : ℤ, g k * phase ((k : ℝ) * θ)))) ∧
    (∀ ξ : ℝ, ∃ j : ℕ → ℤ, Tendsto (fun N => (j N : ℝ) * mesh N) atTop (𝓝 ξ)) ∧
    (∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f → ∀ (ξ : ℝ) (j : ℕ → ℤ),
      Tendsto (fun N => (j N : ℝ) * mesh N) atTop (𝓝 ξ) →
      Tendsto (fun N => mesh N • dft N (fun k => f ((k : ℝ) * mesh N)) (j N)) atTop
        (𝓝 (∫ x : ℝ, f x * phase (x * ξ)))) := by
  sorry

end OMA.S_mo_497312
