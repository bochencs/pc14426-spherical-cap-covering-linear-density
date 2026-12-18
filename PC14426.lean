import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory

/-!
Formal companion for the cap density bound. The conical decomposition,
the divergence theorem on sectors and the polar integration formulas
are supplied in the accompanying proof. The integrated theorem states
explicitly which consequences of these geometric steps are used.
-/

noncomputable section
namespace CapDensity

/-- Along the generating vector both the coordinate and scalar product
increase at unit speed. -/
theorem cubicDerivative (t r : ℝ) :
    HasDerivAt (fun z : ℝ => (t + z) ^ 2 * (r + z)) (2*t*r + t^2) 0 := by
  have ht := (hasDerivAt_id' (0 : ℝ)).const_add t
  have hr := (hasDerivAt_id' (0 : ℝ)).const_add r
  simp only [pow_two]
  convert (ht.mul ht).mul hr using 1
  simp only [Pi.mul_apply]
  ring

theorem zeroSideFlux {m : ℕ} (j : Fin m) (t r normal : Fin m → ℝ)
    (hj : t j = 0) (ht : ∀ i, i ≠ j → normal i = 0) :
    ∑ i, t i ^ 2 * r i * normal i = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = j
  · simp [h, hj]
  · simp [ht i h]

def weight (a b r : ℝ) : ℝ := max 0 (1+b*(r-a))

theorem scalarSupport {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℝ) :
    r + b*a*(r-a) ≤ max 0 r * weight a b r := by
  rcases le_total r 0 with hr | hr
  · rw [max_eq_left hr, zero_mul]
    exact add_nonpos hr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hb ha) (sub_nonpos.mpr (hr.trans ha)))
  · rw [max_eq_right hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 (1+b*(r-a))) hr)
    nlinarith [mul_nonneg hb (sq_nonneg (r-a))]

theorem weightedRepresentation {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t r : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hrep : ∑ i, t i * r i = 1) (hmass : a * ∑ i, t i ≤ 1) :
    1 ≤ ∑ i, t i * max 0 (r i) * weight a b (r i) := by
  calc
    1 ≤ 1 + b*a*(1-a*∑ i, t i) := le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hb ha) (sub_nonneg.mpr hmass))
    _ = ∑ i, (t i * r i + b*a*(t i * r i - a * t i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hrep]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (scalarSupport ha hb (r i)) (ht i)]

theorem pointwise {m : ℕ} {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (t r : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hrep : ∑ i, t i * r i = 1) (hmass : a * ∑ i, t i ≤ 1) :
    2*k ≤ (∑ i, weight a b (r i)^2) + k^2 * ∑ i, (t i * r i)^2 := by
  have h := weightedRepresentation ha hb t r ht hrep hmass
  calc
    2*k ≤ 2*k * ∑ i, t i * max 0 (r i) * weight a b (r i) :=
      le_mul_of_one_le_right (by positivity) h
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rcases le_total (r i) 0 with hi | hi
      · rw [max_eq_left hi, mul_zero, zero_mul, mul_zero]
        positivity
      · rw [max_eq_right hi]
        linarith only [sq_nonneg (weight a b (r i) - k*t i*r i)]

/-- The tangent bound for the logarithm of the marginal density. -/
theorem logTangent {p r a : ℝ} (hp : 0 ≤ p) (hr : 0 < 1-r^2) (ha : 0 < 1-a^2) :
    p * Real.log ((1-r^2)/(1-a^2)) ≤ -(2*p*a/(1-a^2))*(r-a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr ha)
  refine le_trans (mul_le_mul_of_nonneg_left h hp) ?_
  field_simp
  nlinarith [mul_nonneg hp (sq_nonneg (r-a))]

theorem primitive (z : ℝ) :
    HasDerivAt (fun x : ℝ => -(x*x+4*x+5)*Real.exp (-x))
      ((1+z)^2 * Real.exp (-z)) z := by
  have h := hasDerivAt_id' z
  convert ((((h.mul h).add (h.const_mul 4)).add_const 5).neg.mul h.neg.exp) using 1
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply]
  ring


theorem momentReduction {D n B A : ℝ} (hD : 0 < D) (hn : 0 < n)
    (hm : n * B ≤ D) (h : 2*(n/D) ≤ A + (n/D)^2 * B) : n/D ≤ A := by
  have hb : (n/D)^2 * B ≤ n/D := by
    field_simp
    exact hm
  linarith

/-- Aggregate the weighted estimate over any probability space. -/
theorem integrated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {a b D n c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 < D) (hn : 0 < n)
    (t r : Ω → Fin m → ℝ)
    (ht : ∀ u i, 0 ≤ t u i)
    (hrep : ∀ u, ∑ i, t u i * r u i = 1)
    (hmass : ∀ u, a * ∑ i, t u i ≤ 1)
    (hi : ∀ i, Integrable (fun u => weight a b (r u i)^2) μ)
    (hj : Integrable (fun u => ∑ i, (t u i * r u i)^2) μ)
    (hm : n * (∫ u, ∑ i, (t u i * r u i)^2 ∂μ) ≤ D)
    (hc : ∀ i, (∫ u, weight a b (r u i)^2 ∂μ) ≤ c) :
    n/D ≤ (m : ℝ) * c := by
  let f (i : Fin m) (u : Ω) := weight a b (r u i)^2
  have hf : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ => hi i
  have hs := integrable_finsetSum Finset.univ hf
  have hk := hj.const_mul ((n/D)^2)
  have h := integral_mono (integrable_const (μ := μ) (2*(n/D))) (hs.add hk)
    (fun u => pointwise ha hb (div_pos hn hD).le (t u) (r u) (ht u) (hrep u) (hmass u))
  simp only [integral_const, probReal_univ, one_smul, Pi.add_apply] at h
  rw [integral_add hs hk, integral_const_mul, integral_finsetSum Finset.univ hf] at h
  apply le_trans (momentReduction hD hn hm h)
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i))

theorem capRatio {a d F A B : ℝ} (ha : 0 < a) (hd : 4 ≤ d) (hF : 0 < 1-a^2)
    (hu : A ≤ 2*Real.exp 1*F / ((d-3)*a/(1-a^2)))
    (hl : (1-a^2)*F/(d-1) ≤ B) :
    A ≤ 2*Real.exp 1*(d-1)/((d-3)*a) * B := by
  have hp : 0 < d-3 := by linarith
  have hq : 0 < d-1 := by linarith
  refine hu.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity)))
  field_simp

theorem linearBound {a d D density : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hd : 4 ≤ d)
    (h : (d+2)/D ≤ 2*Real.exp 1*(d-1)/((d-3)*a) * density) :
    a / (6*Real.exp 1*D) * d ≤ density := by
  have hp : 0 < d-3 := by linarith
  have hq : 0 < d-1 := by linarith
  have he := Real.exp_pos 1
  have h' : a*(d-3)*(d+2)/(2*Real.exp 1*(d-1)*D) ≤ density := by
    field_simp at h ⊢
    linarith
  refine le_trans ?_ h'
  field_simp
  nlinarith


theorem exponentialIntegral (b : ℝ) :
    (∫ x in (-1 : ℝ)..b, (1+x)^2 * Real.exp (-x)) ≤ 2*Real.exp 1 := by
  have h : Continuous (fun x : ℝ => (1+x)^2 * Real.exp (-x)) :=
    ((continuous_const.add continuous_id').pow 2).mul (Real.continuous_exp.comp continuous_id'.neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive x)
    (h.intervalIntegrable _ _)]
  rw [neg_neg]
  have hn : 0 ≤ b*b+4*b+5 := by nlinarith [sq_nonneg (b+2)]
  linarith only [mul_nonneg hn (Real.exp_pos (-b)).le]

theorem densityTangent {p r a : ℝ} (hp : 0 ≤ p) (hr : 0 < 1-r^2) (ha : 0 < 1-a^2) :
    Real.exp (p*Real.log (1-r^2)) ≤ Real.exp (p*Real.log (1-a^2)) *
      Real.exp (-(2*p*a/(1-a^2))*(r-a)) := by
  have h := logTangent hp hr ha
  rw [Real.log_div hr.ne' ha.ne'] at h
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- Combined conclusion given the sector flux identity, coordinate conditions
and the two one-dimensional marginal estimates. F is the normalized density
at the cap rim and s is the cap measure. -/
theorem densityFromFlux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {a b d F s : ℝ}
    (ha : 0 < a) (hF : 0 < 1-a^2) (hd : 4 ≤ d) (hb : b = (d-3)*a/(1-a^2))
    (t r : Ω → Fin m → ℝ)
    (ht : ∀ u i, 0 ≤ t u i)
    (hrep : ∀ u, ∑ i, t u i * r u i = 1)
    (hmass : ∀ u, a * ∑ i, t u i ≤ 1)
    (hi : ∀ i, Integrable (fun u => weight a b (r u i)^2) μ)
    (hj : Integrable (fun u => ∑ i, (t u i * r u i)^2) μ)
    (htwo : Integrable (fun u => ∑ i, t u i ^ 2) μ)
    (hflux : (d+2) * (∫ u, ∑ i, (t u i * r u i)^2 ∂μ) =
      2 + (∫ u, ∑ i, t u i ^ 2 ∂μ))
    (hu : ∀ i, (∫ u, weight a b (r u i)^2 ∂μ) ≤ 2*Real.exp 1*F / b)
    (hl : (1-a^2)*F/(d-1) ≤ s) :
    a / (6*Real.exp 1*(2+(1/a)^2)) * d ≤ (m : ℝ) * s := by
  have hsq : ∀ u, ∑ i, t u i ^ 2 ≤ (1/a)^2 := by
    intro u
    have htotal : ∑ i, t u i ≤ 1/a := (le_div_iff₀ ha).mpr (by
      rw [mul_comm]
      exact hmass u)
    calc
      _ ≤ ∑ i, t u i * (1/a) := Finset.sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          ((Finset.single_le_sum (f := t u) (fun j _ => ht u j)
            (Finset.mem_univ i)).trans htotal) (ht u i)
      _ ≤ _ := by
        rw [← Finset.sum_mul, sq]
        exact mul_le_mul_of_nonneg_right htotal (by positivity)
  have hbnd := integral_mono htwo (integrable_const (μ := μ) ((1/a)^2)) hsq
  rw [integral_const, probReal_univ, one_smul] at hbnd
  have hm := hflux.le.trans (add_le_add_right hbnd 2)
  have hp : 0 < d-3 := by linarith
  have hn : 0 < d+2 := by linarith
  have hD : 0 < 2+(1/a)^2 := by positivity
  subst b
  have h := integrated μ ha.le (by positivity) hD hn t r ht hrep hmass hi hj hm
    (fun i => capRatio ha hd hF (hu i) hl)
  apply linearBound ha hD hd
  exact h.trans_eq (by ring)

end CapDensity
#print axioms CapDensity.cubicDerivative
#print axioms CapDensity.zeroSideFlux
#print axioms CapDensity.scalarSupport
#print axioms CapDensity.weightedRepresentation
#print axioms CapDensity.pointwise
#print axioms CapDensity.logTangent
#print axioms CapDensity.primitive
#print axioms CapDensity.momentReduction
#print axioms CapDensity.integrated
#print axioms CapDensity.capRatio
#print axioms CapDensity.linearBound
#print axioms CapDensity.exponentialIntegral
#print axioms CapDensity.densityTangent
#print axioms CapDensity.densityFromFlux
