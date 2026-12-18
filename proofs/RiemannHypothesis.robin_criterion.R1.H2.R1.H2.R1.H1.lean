import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1
import Mathlib

/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
Ported from kimihiro64/Robin1984 at e3697139babfe0f6cc7a76a08bf41a92aa7a2978 under Apache-2.0. -/


/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.NicolasLandau.NicolasLandau. -/
noncomputable section
namespace Robin1984
open Asymptotics Filter MeasureTheory Set

theorem riemannZeta_one_sub_eq_zero_of_nontrivial_zero
    {s : Complex} (hz : riemannZeta s = 0)
    (hNontrivial : Not (Exists fun n : Nat => s = -2 * (n + 1)))
    (hOne : Not (s = 1)) :
    riemannZeta (1 - s) = 0 := by
  have hsZero : Not (s = 0) := by
    intro hs
    subst s
    norm_num [riemannZeta_zero] at hz
  have hCompleted : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hsZero] at hz
    rcases div_eq_zero_iff.mp hz with hCompleted | hGammaFactor
    . exact hCompleted
    . change
        (Real.pi : Complex) ^ (-s / 2) * Complex.Gamma (s / 2) = 0 at hGammaFactor
      rcases mul_eq_zero.mp hGammaFactor with hPiPower | hGamma
      . have hPi : Not ((Real.pi : Complex) = 0) :=
          Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hPi) hPiPower).elim
      . choose m hm using (Complex.Gamma_eq_zero_iff (s / 2)).mp hGamma
        have hsEq : s = -2 * (m : Complex) := by
          calc
            s = 2 * (s / 2) := by ring
            _ = 2 * (-(m : Complex)) := by rw [hm]
            _ = -2 * (m : Complex) := by ring
        cases m with
        | zero => exact (hsZero (by simpa using hsEq)).elim
        | succ n =>
            exact (hNontrivial (Exists.intro n (by
              simpa [Nat.cast_add, Nat.cast_one] using hsEq))).elim
  have hMirrorCompleted : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub]
    exact hCompleted
  have hMirrorNeZero : Not (1 - s = 0) :=
    sub_ne_zero.mpr (Ne.symm hOne)
  rw [riemannZeta_def_of_ne_zero hMirrorNeZero, hMirrorCompleted, zero_div]

/-- Failure of RH supplies a zeta zero strictly to the right of the critical
line and strictly inside the critical strip. -/
theorem exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis
    (hNotRH : Not RiemannHypothesis) :
    Exists fun rho : Complex =>
      And (riemannZeta rho = 0)
        (And ((1 / 2 : Real) < rho.re) (rho.re < 1)) := by
  unfold RiemannHypothesis at hNotRH
  push_neg at hNotRH
  choose z hz hNontrivial hzOne hzOff using hNotRH
  have hNontrivialExists :
      Not (Exists fun n : Nat => z = -2 * (n + 1)) := by
    intro hExists
    choose n hn using hExists
    exact hNontrivial n hn
  have hzLt : z.re < 1 := by
    by_contra hNotLt
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hNotLt) hz
  have hMirrorZero : riemannZeta (1 - z) = 0 :=
    riemannZeta_one_sub_eq_zero_of_nontrivial_zero hz hNontrivialExists hzOne
  have hzPos : 0 < z.re := by
    by_contra hNotPos
    have hMirrorRe : 1 <= (1 - z).re := by
      change 1 <= 1 - z.re
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hMirrorRe hMirrorZero
  by_cases hRight : (1 / 2 : Real) < z.re
  . exact Exists.intro z (And.intro hz (And.intro hRight hzLt))
  . have hzLeft : z.re < (1 / 2 : Real) :=
      lt_of_le_of_ne (le_of_not_gt hRight) hzOff
    refine Exists.intro (1 - z) (And.intro hMirrorZero (And.intro ?_ ?_))
    . change (1 / 2 : Real) < 1 - z.re
      linarith
    . change 1 - z.re < (1 : Real)
      linarith
end Robin1984
end

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1.H1 :=
  Robin1984.exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis
