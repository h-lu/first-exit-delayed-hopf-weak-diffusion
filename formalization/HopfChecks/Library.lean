module

import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.Process.HittingTime
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convolution
import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-! Signature and axiom survey. No paper result is used. -/
open MeasureTheory Filter Set
open scoped Real Topology

#check AddCircle.haarAddCircle
#check AddCircle.integral_haarAddCircle
#check AddCircle.volume_eq_smul_haarAddCircle
#check fourier
#check fourier_coe_apply
#check fourierCoeff
#check fourierCoeff_eq_intervalIntegral
#check fourierCoeff_fourier
#check hasSum_sq_fourierCoeff
#check has_pointwise_sum_fourier_series_of_summable
#check hasDerivAt_fourier
#check ContinuousMap.norm_coe_le_norm
#check hittingAfter
#check hittingAfter_def
#check hittingAfter_eq_top_iff
#check hittingAfter_mem_set
#check WithTop.untopD
#check Measure.real
#check IsLeast
#check Filter.liminf
#check Filter.limsup
#check lp
#check Memℓp.summable
#check Real.rpow
#check Complex.exp
#check iteratedDeriv
#check AnalyticOnNhd
#check HasDerivWithinAt
#check IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
#check ODE_solution_unique_of_mem_Icc
#check norm_le_gronwallBound_of_norm_deriv_right_le
#check integral_cexp_quadratic
#check fourierIntegral_gaussian
#check MeasureTheory.Lp.norm_fourier_eq
#check Complex.Gamma_eq_integral
#check DiffContOnCl.circleIntegral_sub_inv_smul
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check AnalyticAt.eventually_eq_zero_or_eventually_ne_zero
#check Real.pi_pos
#check Classical.epsilon
#check Classical.epsilon_spec
#print axioms AddCircle.integral_haarAddCircle
#print axioms fourier_coe_apply
#print axioms hasSum_sq_fourierCoeff
#print axioms hittingAfter_eq_top_iff
#print axioms IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
#print axioms norm_le_gronwallBound_of_norm_deriv_right_le
#print axioms fourierIntegral_gaussian
#print axioms MeasureTheory.Lp.norm_fourier_eq
#check jacobiTheta₂_term
#check summable_jacobiTheta₂_term_iff
#check differentiableAt_jacobiTheta₂_fst
#check jacobiTheta₂_add_left'
#check IsCompact.exists_isLeast
#check intermediate_value_Icc
#print axioms summable_jacobiTheta₂_term_iff
#print axioms jacobiTheta₂_add_left'

#check fourierCoeffOn_of_hasDerivAt_Ioo
#check fourierCoeff_eq_of_hasSum_of_summable_norm
#check fourierCoeff_tsum_fourier_smul
#check fourierCoeff.const_mul
#check hasSum_fourier_series_L2
#check MeasureTheory.Integrable.integrable_convolution
#check MeasureTheory.Integrable.ae_convolution_exists
#check MeasureTheory.integral_tsum
#check MeasureTheory.integral_integral_swap
#check le_gronwallBound_of_liminf_deriv_right_le
#check AnalyticOnNhd.circleAverage_log_norm
#check AnalyticOnNhd.sum_divisor_le
#check TendstoLocallyUniformlyOn.differentiableOn
#check TendstoLocallyUniformlyOn.deriv
#check norm_jacobiTheta₂_term_le
#check jacobiTheta₂_neg_left
#check jacobiTheta₂_conj
#check ContractingWith.fixedPoint
#check ContractingWith.fixedPoint_unique
#print axioms fourierCoeffOn_of_hasDerivAt_Ioo
#print axioms fourierCoeff_tsum_fourier_smul
#print axioms MeasureTheory.Integrable.integrable_convolution
#print axioms MeasureTheory.integral_integral_swap
#print axioms AnalyticOnNhd.circleAverage_log_norm
#print axioms AnalyticOnNhd.sum_divisor_le
#print axioms TendstoLocallyUniformlyOn.deriv
#print axioms ContractingWith.fixedPoint_unique


#check DiscreteConvolution.addRingConvolution
#check DiscreteConvolution.mem_addFiber
#check DiscreteConvolution.AddConvolutionExists
#check DiscreteConvolution.addRingConvolution_comm
#check DiscreteConvolution.addRingConvolution_add
#check DiscreteConvolution.addRingConvolution_apply
#check Complex.norm_exp
#print axioms DiscreteConvolution.addRingConvolution
#print axioms DiscreteConvolution.addRingConvolution_comm
#print axioms DiscreteConvolution.addRingConvolution_add
#print axioms Complex.Gamma_eq_integral
