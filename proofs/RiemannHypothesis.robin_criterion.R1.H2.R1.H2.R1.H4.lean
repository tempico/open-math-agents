import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1
import Mathlib

/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
Ported from kimihiro64/Robin1984 at e3697139babfe0f6cc7a76a08bf41a92aa7a2978 under Apache-2.0. -/


/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Mathlib.NumberTheory.Chebyshev.LcmSupport. -/
noncomputable section
namespace Nat

/-- The prime factorization of `lcmUpto n` is supported exactly on the primes
at most `n`. -/
theorem support_factorization_lcmUpto (n : ℕ) :
    (lcmUpto n).factorization.support = primesLE n := by
  rw [support_factorization, primeFactors_lcmUpto]
end Nat
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Arithmetic.Definitions. -/
noncomputable section
namespace Robin1984.Core

/-- Sum of divisors `sigma(n)`, using Mathlib's arithmetic-function definition. -/
noncomputable def sigmaOneNat (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n

/-- Robin's inequality for a single natural number. -/
noncomputable def NativeRobinInequality (n : Nat) : Prop :=
  (sigmaOneNat n : Real) <
    Real.exp Real.eulerMascheroniConstant * (n : Real) *
      Real.log (Real.log (n : Real))

/-- Robin's inequality for every natural number greater than `5040`. -/
noncomputable def NativeRobinInequalityAll : Prop :=
  forall n : Nat, 5040 < n -> NativeRobinInequality n
end Robin1984.Core
end
noncomputable section
namespace Robin1984

/-- Public sum-of-divisors vocabulary used by the Palomar theorem surface. -/
noncomputable def sigmaOneNat (n : Nat) : Nat :=
  ArithmeticFunction.sigma 1 n
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Mathlib.NumberTheory.Chebyshev.MertensProduct. -/
noncomputable section
namespace Chebyshev

/-- The finite Mertens product over primes not exceeding the real frontier
`x`. -/
def mertensProduct (x : Real) : Real := by
  classical
  exact Finset.prod (Nat.primesLE (Nat.floor x))
    (fun p => 1 - 1 / (p : Real))

/-- The finite Mertens product is unchanged when a real frontier is replaced
by its natural floor. -/
theorem mertensProduct_natFloor (x : Real) :
    mertensProduct (Nat.floor x : Real) = mertensProduct x := by
  unfold mertensProduct
  simp only [Nat.floor_natCast]
end Chebyshev
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.NicolasLandau.NicolasFunction. -/
noncomputable section
namespace Robin1984

/-- Compatibility alias for the upstream-ready finite Mertens product. -/
noncomputable abbrev nicolasMertensProduct : Real -> Real :=
  Chebyshev.mertensProduct

/-- Nicolas's function
`exp(gamma) * log(theta(x)) * product_{p <= x} (1 - 1/p)`. -/
def nicolasFunction (x : Real) : Real :=
  Real.exp Real.eulerMascheroniConstant *
    Real.log (Chebyshev.theta x) * nicolasMertensProduct x

/-- The signed logarithmic term whose two-sided oscillation is the imported
content of Nicolas 1983, Theorem 3(c). -/
def nicolasLogMertensOscillation (x : Real) : Real :=
  Real.log (nicolasFunction x)

/-- The finite Mertens product is unchanged when a real frontier is replaced
by its natural floor. -/
theorem nicolasMertensProduct_natFloor (x : Real) :
    nicolasMertensProduct (Nat.floor x : Real) = nicolasMertensProduct x :=
  Chebyshev.mertensProduct_natFloor x

/-- Nicolas's function is unchanged when a real frontier is replaced by its
natural floor. -/
theorem nicolasFunction_natFloor (x : Real) :
    nicolasFunction (Nat.floor x : Real) = nicolasFunction x := by
  unfold nicolasFunction
  rw [nicolasMertensProduct_natFloor]
  have hTheta :
      Chebyshev.theta (Nat.floor x : Real) = Chebyshev.theta x :=
    (Chebyshev.theta_eq_theta_coe_floor x).symm
  rw [hTheta]

/-- The logarithmic Nicolas oscillation is unchanged when a real frontier is
replaced by its natural floor. -/
theorem nicolasLogMertensOscillation_natFloor (x : Real) :
    nicolasLogMertensOscillation (Nat.floor x : Real) =
      nicolasLogMertensOscillation x := by
  unfold nicolasLogMertensOscillation
  rw [nicolasFunction_natFloor]
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Mathlib.Analysis.Asymptotics.Omega. -/
noncomputable section
namespace Asymptotics
open Asymptotics Filter

/-- `g` has positive excursions of size at least a fixed positive multiple of
`h` arbitrarily far out. -/
def AtTopOmegaPlus (g h : Real -> Real) : Prop :=
  Exists fun c : Real =>
    0 < c /\
      forall X : Real, Exists fun x : Real => X <= x /\ c * h x <= g x

/-- `g` has negative excursions of size at least a fixed positive multiple of
`h` arbitrarily far out. -/
def AtTopOmegaMinus (g h : Real -> Real) : Prop :=
  AtTopOmegaPlus (fun x => -g x) h

/-- Adding an error that is little-o of a positive scale preserves positive
Omega excursions, with half of the original excursion constant. -/
theorem AtTopOmegaPlus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaPlus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaPlus (fun x => g x + e x) h := by
  choose c hc hLarge using hg
  refine Exists.intro (c / 2) (And.intro (half_pos hc) ?_)
  intro X
  have hError : Filter.Eventually
      (fun x => |e x| <= (c / 2) * |h x|) Filter.atTop := by
    simpa only [Real.norm_eq_abs] using he.bound (half_pos hc)
  choose Y hY using Filter.eventually_atTop.mp (hError.and hPos)
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  have hErrorX := (hY x hxY).1
  have hScaleX := (hY x hxY).2
  rw [abs_of_pos hScaleX] at hErrorX
  have hErrorLower : -(c / 2) * h x <= e x := by
    calc
      -(c / 2) * h x <= -|e x| := by linarith
      _ <= e x := neg_abs_le (e x)
  linarith

/-- Adding an error that is little-o of a positive scale preserves negative
Omega excursions, with half of the original excursion constant. -/
theorem AtTopOmegaMinus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaMinus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaMinus (fun x => g x + e x) h := by
  unfold AtTopOmegaMinus at hg
  unfold AtTopOmegaMinus
  choose c hc hLarge using hg
  refine Exists.intro (c / 2) (And.intro (half_pos hc) ?_)
  intro X
  have hError : Filter.Eventually
      (fun x => |e x| <= (c / 2) * |h x|) Filter.atTop := by
    simpa only [Real.norm_eq_abs] using he.bound (half_pos hc)
  choose Y hY using Filter.eventually_atTop.mp (hError.and hPos)
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  have hErrorX := (hY x hxY).1
  have hScaleX := (hY x hxY).2
  rw [abs_of_pos hScaleX] at hErrorX
  have hErrorUpper : e x <= (c / 2) * h x := by
    calc
      e x <= |e x| := le_abs_self (e x)
      _ <= (c / 2) * h x := hErrorX
  dsimp only
  linarith

/-- If `b < 1/2`, then the deterministic square-root scale is little-o of
the Nicolas scale `x^(-b)` at infinity. -/
theorem rpow_neg_oneHalf_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => x ^ (-(1 / 2 : Real)))
      (fun x : Real => x ^ (-b)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hDecay : Filter.Tendsto
      (fun x : Real => x ^ (-((1 / 2 : Real) - b)))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hSmall : Filter.Eventually
      (fun x : Real => x ^ (-((1 / 2 : Real) - b)) < c)
      Filter.atTop := hDecay.eventually_lt_const hc
  filter_upwards [hSmall, Filter.eventually_gt_atTop (0 : Real)] with x hxSmall hxPos
  have hHalfPos : 0 < x ^ (-(1 / 2 : Real)) :=
    Real.rpow_pos_of_pos hxPos _
  have hMainPos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hHalfPos,
    abs_of_pos hMainPos]
  have hFactor :
      x ^ (-(1 / 2 : Real)) =
        x ^ (-b) * x ^ (-((1 / 2 : Real) - b)) := by
    rw [<- Real.rpow_add hxPos]
    congr 1
    ring
  rw [hFactor]
  calc
    x ^ (-b) * x ^ (-((1 / 2 : Real) - b)) <= x ^ (-b) * c :=
      mul_le_mul_of_nonneg_left hxSmall.le hMainPos.le
    _ = c * x ^ (-b) := by ring
end Asymptotics
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Equivalence.OmegaScaleTransfer. -/
noncomputable section
namespace Robin1984
open Asymptotics Filter

/-- Compatibility alias for positive at-top Omega excursions. -/
abbrev AtTopOmegaPlus : (Real -> Real) -> (Real -> Real) -> Prop :=
  Asymptotics.AtTopOmegaPlus

/-- Compatibility alias for negative at-top Omega excursions. -/
abbrev AtTopOmegaMinus : (Real -> Real) -> (Real -> Real) -> Prop :=
  Asymptotics.AtTopOmegaMinus

/-- Compatibility theorem for stability of positive Omega excursions. -/
theorem AtTopOmegaPlus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaPlus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaPlus (fun x => g x + e x) h :=
  Asymptotics.AtTopOmegaPlus.add_isLittleO hg hPos he

/-- Compatibility theorem for stability of negative Omega excursions. -/
theorem AtTopOmegaMinus.add_isLittleO
    {g e h : Real -> Real}
    (hg : AtTopOmegaMinus g h)
    (hPos : Filter.Eventually (fun x => 0 < h x) Filter.atTop)
    (he : Asymptotics.IsLittleO Filter.atTop e h) :
    AtTopOmegaMinus (fun x => g x + e x) h :=
  Asymptotics.AtTopOmegaMinus.add_isLittleO hg hPos he

/-- Compatibility theorem for the square-root/Nicolas scale comparison. -/
theorem rpow_neg_oneHalf_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => x ^ (-(1 / 2 : Real)))
      (fun x : Real => x ^ (-b)) :=
  Asymptotics.rpow_neg_oneHalf_isLittleO_rpow_neg hb
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Helpers.Lyapunov. -/
noncomputable section
namespace Robin1984

/-- Prime numbers up to a bound `P`, represented as a finite filtered range. -/
def primesUpToSet (P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter Nat.Prime
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Arithmetic.RobinBounds. -/
noncomputable section
namespace Robin1984

/-- The abundancy ratio `sigma(n) / n`, regarded as a real number. -/
noncomputable def abundancy (n : Nat) : Real :=
  (Core.sigmaOneNat n : Real) / (n : Real)

/-- The right-hand side of Robin's inequality after division by `n`. -/
noncomputable def robinBoundRatio (n : Nat) : Real :=
  Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : Real))

/-- The Robin comparison ratio is positive above the exceptional cutoff. -/
theorem robinBoundRatio_pos_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    0 < robinBoundRatio n := by
  unfold robinBoundRatio
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  positivity

/-- Logarithmic form of the Robin comparison ratio above the cutoff. -/
theorem log_robinBoundRatio_eq_of_cutoff
    {n : Nat} (hnCut : 5040 < n) :
    Real.log (robinBoundRatio n) =
      Real.eulerMascheroniConstant +
        Real.log (Real.log (Real.log (n : Real))) := by
  unfold robinBoundRatio
  have hnPos : (0 : Real) < (n : Real) := by
    exact_mod_cast (Nat.zero_lt_of_lt hnCut)
  have hlogGtOne : (1 : Real) < Real.log (n : Real) := by
    rw [Real.lt_log_iff_exp_lt hnPos]
    exact lt_trans Real.exp_one_lt_three
      (by exact_mod_cast (by omega : 3 < n))
  have hloglogPos : 0 < Real.log (Real.log (n : Real)) :=
    Real.log_pos hlogGtOne
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hloglogPos), Real.log_exp]

/-- Robin's inequality rewritten after division by the positive integer `n`. -/
theorem nativeRobinInequality_iff_abundancy_lt_bound
    {n : Nat} (hn : 0 < n) :
    Core.NativeRobinInequality n <-> abundancy n < robinBoundRatio n := by
  unfold Core.NativeRobinInequality abundancy robinBoundRatio
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  constructor
  . intro h
    have hdiv := div_lt_div_of_pos_right h hnReal
    have hright :
        (Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real))) / (n : Real) =
          Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real)) := by
      field_simp [hnReal.ne']
    simpa [abundancy, robinBoundRatio, hright] using hdiv
  . intro h
    have hmul := mul_lt_mul_of_pos_right h hnReal
    have hleft :
        ((Core.sigmaOneNat n : Real) / (n : Real)) * (n : Real) =
          (Core.sigmaOneNat n : Real) := by
      field_simp [hnReal.ne']
    have hright :
        (Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (n : Real))) * (n : Real) =
          Real.exp Real.eulerMascheroniConstant * (n : Real) *
            Real.log (Real.log (n : Real)) := by
      ring
    simpa [abundancy, robinBoundRatio, hleft, hright] using hmul

/-- The divisor sum is positive for every positive integer. -/
theorem sigmaOneNat_pos {n : Nat} (hn : 0 < n) :
    0 < Core.sigmaOneNat n := by
  unfold Core.sigmaOneNat
  exact ArithmeticFunction.sigma_pos 1 n (Nat.ne_of_gt hn)

/-- The abundancy ratio is positive for every positive integer. -/
theorem abundancy_pos {n : Nat} (hn : 0 < n) :
    0 < abundancy n := by
  unfold abundancy
  exact div_pos
    (by exact_mod_cast sigmaOneNat_pos hn)
    (by exact_mod_cast hn)
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Helpers.LCMPrimeSupport. -/
noncomputable section
namespace Robin1984

theorem factorization_lcmUpto_support_eq_primesUpToSet (P : Nat) :
    (Nat.lcmUpto P).factorization.support = Robin1984.primesUpToSet P := by
  rw [Nat.support_factorization_lcmUpto]
  ext p
  simp [Robin1984.primesUpToSet, Nat.mem_primesLE]
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.ColossallyAbundant.CAProfile. -/
noncomputable section
namespace Robin1984

/-- Finite Euler-factor correction attached to the top exponent of one prime. -/
noncomputable def primeTowerTopCorrection (p j : Nat) : Real :=
  - Real.log (1 - (p : Real) ^ (-(j + 1 : Int)))

/-- For a base above `1`, the Euler-factor term at a positive layer has a
strictly positive logarithm argument. -/
theorem one_sub_prime_zpow_neg_pos
    {p : Nat} (hp : 1 < (p : Real)) {j : Nat} (hj : 0 < j) :
    0 < 1 - (p : Real) ^ (-(j : Int)) := by
  have hp_nonneg : 0 <= (p : Real) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : Real) ^ j := by
    exact (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : Real) ^ j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one

/-- The endpoint correction drop is the local prime-power abundancy factor. -/
theorem primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
    {p k : Nat} (hp : 1 < (p : Real)) :
    primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
      Real.log
        (((Finset.range (k + 1)).sum (fun i => (p : Real) ^ i)) /
          ((p : Real) ^ k)) := by
  have hA : 0 < 1 - (p : Real) ^ (-(k + 1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := k + 1)
        (Nat.succ_pos k)
  have hB : 0 < 1 - (p : Real) ^ (-(1 : Int)) := by
    simpa using
      one_sub_prime_zpow_neg_pos (p := p) hp (j := 1)
        (by norm_num : 0 < 1)
  have hlog :
      primeTowerTopCorrection p 0 - primeTowerTopCorrection p k =
        Real.log
          (((1 - (p : Real) ^ (-(k + 1 : Int))) /
            (1 - (p : Real) ^ (-(1 : Int))))) := by
    dsimp [primeTowerTopCorrection]
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]
    ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : Real) := lt_trans zero_lt_one hp
  have hp0 : (p : Real) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : Real) ≠ 1 := ne_of_gt hp
  have hz : (p : Real) ^ ((k : Int) + 1) = (p : Real) ^ (k + 1) := by
    simpa using zpow_natCast (p : Real) (k + 1)
  rw [geom_sum_eq hp1]
  rw [zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring

/-- The factorization endpoint-correction product is exactly
`log (sigma(n) / n)`. -/
theorem factorization_primeTowerTopCorrection_sum_eq_log_abundancy
    {n : Nat} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
      Real.log (abundancy n) := by
  classical
  let localGain : Nat → Real := fun p =>
    ((Finset.range (n.factorization p + 1)).sum
        (fun i => (p : Real) ^ i)) /
      ((p : Real) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            primeTowerTopCorrection p 0 - primeTowerTopCorrection p k) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hpReal : 1 < (p : Real) := by exact_mod_cast hpPrime.one_lt
    simp [localGain,
      primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
        (p := p) (k := n.factorization p) hpReal]
  have hlocal_ne :
      ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by
        simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hden : (p : Real) ^ n.factorization p ≠ 0 :=
      pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos :
        0 <
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
      refine Finset.sum_pos (fun i _hi => pow_pos hp_pos i) ?_
      exact ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  have hprod_log :
      (∑ p ∈ n.factorization.support, Real.log (localGain p)) =
        Real.log (∏ p ∈ n.factorization.support, localGain p) :=
    (Real.log_prod hlocal_ne).symm
  rw [hsum, hprod_log]
  apply congrArg Real.log
  unfold abundancy
  have hsigma :
      (Robin1984.Core.sigmaOneNat n : Real) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum
            (fun i => (p : Real) ^ i) := by
    have h :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) (n := n) hn
    unfold Robin1984.Core.sigmaOneNat
    rw [h]
    simp [Nat.support_factorization]
  have hnprod :
      (n : Real) =
        ∏ p ∈ n.factorization.support,
          (p : Real) ^ n.factorization p := by
    have hNat :
        (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.Analytic.FactorizationEulerReserve. -/
noncomputable section
namespace Robin1984

/-- Full Euler-factor potential of the prime support of `n`. -/
def factorizationEulerSaturation (n : Nat) : Real :=
  n.factorization.sum (fun p _ => primeTowerTopCorrection p 0)

/-- Unspent Euler-factor tail above the current exponent of each prime in `n`. -/
def factorizationTowerReserve (n : Nat) : Real :=
  n.factorization.sum (fun p k => primeTowerTopCorrection p k)

/-- The saturated Euler potential splits exactly into current log-abundancy
and the remaining higher-layer tower reserve. -/
theorem factorizationEulerSaturation_eq_log_abundancy_add_reserve
    {n : Nat} (hn : n ≠ 0) :
    factorizationEulerSaturation n =
      Real.log (abundancy n) + factorizationTowerReserve n := by
  have hAbundancy :=
    factorization_primeTowerTopCorrection_sum_eq_log_abundancy (n := n) hn
  unfold factorizationEulerSaturation factorizationTowerReserve
  rw [← hAbundancy]
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- Every prime tower has nonnegative unspent Euler reserve. -/
theorem primeTowerTopCorrection_nonneg
    {p k : Nat} (hpPrime : Nat.Prime p) :
    0 ≤ primeTowerTopCorrection p k := by
  have hpReal : 1 < (p : Real) := by
    exact_mod_cast hpPrime.one_lt
  have hArgPos :
      0 < 1 - (p : Real) ^ (-(k + 1 : Int)) :=
    one_sub_prime_zpow_neg_pos (p := p) hpReal
      (j := k + 1) (Nat.succ_pos k)
  have hPowNonneg :
      0 ≤ (p : Real) ^ (-(k + 1 : Int)) :=
    zpow_nonneg (by exact_mod_cast hpPrime.pos.le) _
  unfold primeTowerTopCorrection
  exact neg_nonneg.mpr
    (Real.log_nonpos (le_of_lt hArgPos) (sub_le_self 1 hPowNonneg))

/-- The total unspent tower reserve of a nonzero integer is nonnegative. -/
theorem factorizationTowerReserve_nonneg (n : Nat) :
    0 ≤ factorizationTowerReserve n := by
  unfold factorizationTowerReserve
  apply Finsupp.sum_nonneg
  intro p hp
  have hpPrime : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by
      simpa [Nat.support_factorization] using hp)
  exact primeTowerTopCorrection_nonneg hpPrime
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.ColossallyAbundant.LCMPrimeTowerBounds. -/
noncomputable section
namespace Robin1984
open MeasureTheory

/-- An `lcmUpto P` prime tower has retired at most layer one exactly when its
square lies strictly beyond `P`. -/
theorem factorization_lcmUpto_le_one_iff_lt_sq
    {P p : Nat} (hp : Nat.Prime p) :
    (Nat.lcmUpto P).factorization p <= 1 ↔ P < p ^ 2 := by
  rw [Nat.factorization_lcmUpto P hp]
  constructor
  · intro hLog
    have hTop := Nat.lt_pow_succ_log_self hp.one_lt P
    exact lt_of_lt_of_le hTop
      (pow_le_pow_right' hp.one_lt.le (by omega))
  · intro hSq
    have hLog : p.log P < 2 :=
      Nat.log_lt_of_lt_pow' (by norm_num) hSq
    omega

/-- Elementary logarithmic envelope used uniformly for every retired tower
depth. -/
theorem neg_log_one_sub_le_two_mul
    {z : Real} (hzNonneg : 0 <= z) (hzHalf : z <= 1 / 2) :
    -Real.log (1 - z) <= 2 * z := by
  have hDenPos : 0 < 1 - z := by linarith
  have hLog :
      Real.log ((1 - z)⁻¹) <= (1 - z)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hDenPos)
  have hLogEq : Real.log ((1 - z)⁻¹) = -Real.log (1 - z) := by
    rw [Real.log_inv]
  have hFrac : (1 - z)⁻¹ - 1 = z / (1 - z) := by
    field_simp [ne_of_gt hDenPos]
    ring
  have hTwoDen : 1 <= 2 * (1 - z) := by linarith
  have hScaled : z <= z * (2 * (1 - z)) := by
    simpa using mul_le_mul_of_nonneg_left hTwoDen hzNonneg
  have hRatio : z / (1 - z) <= 2 * z := by
    apply (div_le_iff₀ hDenPos).2
    nlinarith
  rw [hLogEq, hFrac] at hLog
  exact hLog.trans hRatio

/-- Every prime-tower top correction is at most twice its first omitted
geometric term. -/
theorem primeTowerTopCorrection_le_two_inv_pow_succ
    {p k : Nat} (hp : Nat.Prime p) :
    primeTowerTopCorrection p k <=
      2 * ((p : Real)⁻¹) ^ (k + 1) := by
  let x : Real := (p : Real)⁻¹
  let z : Real := x ^ (k + 1)
  have hpReal : 2 <= (p : Real) := by exact_mod_cast hp.two_le
  have hpPos : 0 < (p : Real) := by positivity
  have hxNonneg : 0 <= x := by dsimp [x]; positivity
  have hxHalf : x <= 1 / 2 := by
    dsimp [x]
    simpa [one_div] using (inv_le_inv₀ hpPos (by norm_num)).2 hpReal
  have hxOne : x <= 1 := hxHalf.trans (by norm_num)
  have hzNonneg : 0 <= z := by dsimp [z]; positivity
  have hzLeX : z <= x := by
    dsimp [z]
    simpa using
      (pow_le_pow_of_le_one hxNonneg hxOne (by omega : 1 <= k + 1))
  have hzHalf : z <= 1 / 2 := hzLeX.trans hxHalf
  have hLog := neg_log_one_sub_le_two_mul hzNonneg hzHalf
  unfold primeTowerTopCorrection
  have hExp : -((k : Int) + 1) = -((k + 1 : Nat) : Int) := by omega
  rw [hExp, zpow_neg, zpow_natCast]
  simpa [z, x, inv_pow] using hLog

/-- At the `lcmUpto P` retirement depth, the omitted geometric term is below
the reciprocal frontier. -/
theorem primeTowerTopCorrection_lcm_le_two_div_frontier
    {P p : Nat} (hP : 0 < P) (hp : Nat.Prime p) :
    primeTowerTopCorrection p ((Nat.lcmUpto P).factorization p) <=
      2 / (P : Real) := by
  let k := p.log P
  have hGeneric :=
    primeTowerTopCorrection_le_two_inv_pow_succ (p := p) (k := k) hp
  have hTop : P < p ^ (k + 1) := by
    simpa [k] using Nat.lt_pow_succ_log_self hp.one_lt P
  have hPRealPos : 0 < (P : Real) := by exact_mod_cast hP
  have hPowCast :
      ((p : Real)⁻¹) ^ (k + 1) =
        (((p ^ (k + 1) : Nat) : Real))⁻¹ := by
    rw [inv_pow]
    norm_cast
  have hInv :
      (((p ^ (k + 1) : Nat) : Real))⁻¹ <= (P : Real)⁻¹ :=
    inv_anti₀ hPRealPos (by exact_mod_cast hTop.le)
  rw [Nat.factorization_lcmUpto P hp]
  dsimp [k] at hGeneric hPowCast ⊢
  rw [hPowCast] at hGeneric
  exact hGeneric.trans (by simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : Real) <= 2))
end Robin1984
end

/- Vendored verbatim from kimihiro64/Robin1984 at e3697139babf (Apache-2.0),
module Robin1984.NicolasLandau.LcmTransfer. -/
noncomputable section
namespace Robin1984
open Asymptotics Filter

/-- The complete tower correction of `lcmUpto P` is bounded by a square-root
split with no prime-counting estimate. -/
theorem factorizationTowerReserve_lcmUpto_le_natSqrt_split
    {P : Nat} (hP : 0 < P) (hSqrt : 0 < Nat.sqrt P) :
    factorizationTowerReserve (Nat.lcmUpto P) <=
      (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real)) +
        2 * (1 / (Nat.sqrt P : Real))) := by
  classical
  let d := (Nat.lcmUpto P).factorization.support
  let deep := d.filter (fun p => 2 <= (Nat.lcmUpto P).factorization p)
  let shallow := d.filter (fun p =>
    Not (2 <= (Nat.lcmUpto P).factorization p))
  let term := fun p => primeTowerTopCorrection p
    ((Nat.lcmUpto P).factorization p)
  have hReserve :
      factorizationTowerReserve (Nat.lcmUpto P) = d.sum term := by
    unfold factorizationTowerReserve
    rw [Finsupp.sum]
  have hSplit : d.sum term = deep.sum term + shallow.sum term := by
    dsimp [deep, shallow]
    simpa only using
      (Finset.sum_filter_add_sum_filter_not d
        (fun p => 2 <= (Nat.lcmUpto P).factorization p) term).symm
  have hDeepPoint : forall p, Membership.mem deep p ->
      term p <= 2 / (P : Real) := by
    intro p hpDeep
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpDeep).1
    have hpPrime : Nat.Prime p := by
      have hpSet : Membership.mem (Robin1984.primesUpToSet P) p := by
        rw [<- factorization_lcmUpto_support_eq_primesUpToSet P]
        exact hpSupport
      exact (Finset.mem_filter.mp hpSet).2
    exact primeTowerTopCorrection_lcm_le_two_div_frontier hP hpPrime
  have hDeepRaw : deep.sum term <=
      (deep.card : Real) * (2 / (P : Real)) := by
    calc
      deep.sum term <= deep.sum (fun _p => 2 / (P : Real)) :=
        Finset.sum_le_sum hDeepPoint
      _ = (deep.card : Real) * (2 / (P : Real)) := by simp
  have hDeepSubset : forall p, Membership.mem deep p ->
      Membership.mem (Finset.range (Nat.sqrt P + 1)) p := by
    intro p hpDeep
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpDeep).1
    have hpDepth : 2 <= (Nat.lcmUpto P).factorization p :=
      (Finset.mem_filter.mp hpDeep).2
    have hpPrime : Nat.Prime p := by
      have hpSet : Membership.mem (Robin1984.primesUpToSet P) p := by
        rw [<- factorization_lcmUpto_support_eq_primesUpToSet P]
        exact hpSupport
      exact (Finset.mem_filter.mp hpSet).2
    have hpSq : p * p <= P := by
      apply Nat.not_lt.mp
      intro hPSq
      have hpOne := (factorization_lcmUpto_le_one_iff_lt_sq hpPrime).2
        (by simpa [pow_two] using hPSq)
      omega
    have hpRoot : p <= Nat.sqrt P := (Nat.le_sqrt).2 hpSq
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hpRoot)
  have hDeepCard : deep.card <= Nat.sqrt P + 1 := by
    simpa using Finset.card_le_card hDeepSubset
  have hDeep : deep.sum term <=
      (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real))) := by
    have hCardReal : (deep.card : Real) <=
        ((Nat.sqrt P + 1 : Nat) : Real) := by
      exact_mod_cast hDeepCard
    exact hDeepRaw.trans
      (mul_le_mul_of_nonneg_right hCardReal (by positivity))
  have hShallowPoint : forall p, Membership.mem shallow p ->
      term p <= 2 * (1 / (p : Real)) ^ 2 := by
    intro p hpShallow
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpShallow).1
    have hpNotDeep := (Finset.mem_filter.mp hpShallow).2
    have hpPrime : Nat.Prime p := by
      have hpSet : Membership.mem (Robin1984.primesUpToSet P) p := by
        rw [<- factorization_lcmUpto_support_eq_primesUpToSet P]
        exact hpSupport
      exact (Finset.mem_filter.mp hpSet).2
    have hpNonzero : Not ((Nat.lcmUpto P).factorization p = 0) :=
      Finsupp.mem_support_iff.mp hpSupport
    have hpOne : (Nat.lcmUpto P).factorization p = 1 := by omega
    dsimp [term]
    rw [hpOne]
    simpa [one_div] using
      (primeTowerTopCorrection_le_two_inv_pow_succ (p := p) (k := 1) hpPrime)
  have hShallowSubset : forall p, Membership.mem shallow p ->
      Membership.mem (Finset.Ioc (Nat.sqrt P) P) p := by
    intro p hpShallow
    have hpSupport : Membership.mem d p := (Finset.mem_filter.mp hpShallow).1
    have hpNotDeep := (Finset.mem_filter.mp hpShallow).2
    have hpSet : Membership.mem (Robin1984.primesUpToSet P) p := by
      rw [<- factorization_lcmUpto_support_eq_primesUpToSet P]
      exact hpSupport
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hpSet).2
    have hpLeP : p <= P := by
      have hpRange := (Finset.mem_filter.mp hpSet).1
      exact Nat.le_of_lt_succ (by simpa using hpRange)
    have hpOne : (Nat.lcmUpto P).factorization p <= 1 := by omega
    have hPSq : P < p ^ 2 :=
      (factorization_lcmUpto_le_one_iff_lt_sq hpPrime).1 hpOne
    have hpRootLt : Nat.sqrt P < p := by
      by_contra hNot
      have hpLeRoot : p <= Nat.sqrt P := Nat.le_of_not_gt hNot
      have hpSqLe : p ^ 2 <= (Nat.sqrt P) ^ 2 :=
        pow_le_pow_left' hpLeRoot 2
      exact (not_lt_of_ge (hpSqLe.trans (Nat.sqrt_le' P))) hPSq
    exact Finset.mem_Ioc.mpr (And.intro hpRootLt hpLeP)
  have hShallowRaw : shallow.sum term <=
      2 * (Finset.Ioc (Nat.sqrt P) P).sum
        (fun p => 1 / ((p : Real) ^ 2)) := by
    calc
      shallow.sum term <= shallow.sum (fun p => 2 * (1 / (p : Real)) ^ 2) :=
        Finset.sum_le_sum hShallowPoint
      _ = 2 * shallow.sum (fun p => 1 / ((p : Real) ^ 2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _hp
        simp only [one_div, inv_pow]
      _ <= 2 * (Finset.Ioc (Nat.sqrt P) P).sum
          (fun p => 1 / ((p : Real) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hShallowSubset
          (by intro p _hp _hNot; positivity)
  have hRootLeP : Nat.sqrt P <= P := by
    exact (Nat.sqrt_le_self P)
  have hSquareTail :
      (Finset.Ioc (Nat.sqrt P) P).sum
          (fun p => 1 / ((p : Real) ^ 2)) <=
        1 / (Nat.sqrt P : Real) - 1 / (P : Real) :=
    by
      have hRaw :
          (Finset.Ioc (Nat.sqrt P) P).sum
              (fun p => Inv.inv ((p : Real) ^ 2)) <=
            Inv.inv (Nat.sqrt P : Real) - Inv.inv (P : Real) :=
        sum_Ioc_inv_sq_le_sub hSqrt.ne' hRootLeP
      simpa only [one_div] using hRaw
  have hShallow : shallow.sum term <=
      2 * (1 / (Nat.sqrt P : Real)) := by
    calc
      shallow.sum term <=
          2 * (1 / (Nat.sqrt P : Real) - 1 / (P : Real)) :=
        hShallowRaw.trans
          (mul_le_mul_of_nonneg_left hSquareTail (by norm_num))
      _ <= 2 * (1 / (Nat.sqrt P : Real)) := by
        have hPInvNonneg : 0 <= 1 / (P : Real) := by positivity
        linarith
  rw [hReserve, hSplit]
  exact add_le_add hDeep hShallow

/-- A uniform square-root bound for the complete `lcmUpto` tower correction. -/
theorem factorizationTowerReserve_lcmUpto_le_eight_mul_rpow
    {P : Nat} (hP : 4 <= P) :
    factorizationTowerReserve (Nat.lcmUpto P) <=
      8 * (P : Real) ^ (-(1 / 2 : Real)) := by
  have hPPos : 0 < P := by omega
  have hRootPosNat : 0 < Nat.sqrt P := Nat.sqrt_pos.2 (by omega)
  have hSplit := factorizationTowerReserve_lcmUpto_le_natSqrt_split
    hPPos hRootPosNat
  let c : Real := (Nat.sqrt P : Real)
  let s : Real := Real.sqrt (P : Real)
  have hcPos : 0 < c := by
    dsimp [c]
    exact_mod_cast hRootPosNat
  have hcOne : 1 <= c := by
    dsimp [c]
    exact_mod_cast hRootPosNat
  have hPRealPos : 0 < (P : Real) := by exact_mod_cast hPPos
  have hsPos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hPRealPos
  have hcLeS : c <= s := by
    apply Real.le_sqrt_of_sq_le
    dsimp [c]
    exact_mod_cast Nat.sqrt_le' P
  have hsLtCOne : s < c + 1 := by
    apply (Real.sqrt_lt' (by positivity : 0 < c + 1)).2
    dsimp [c, s]
    exact_mod_cast Nat.lt_succ_sqrt' P
  have hcOneLeTwoS : c + 1 <= 2 * s := by
    nlinarith
  have hsLeTwoC : s <= 2 * c := by
    nlinarith
  have hPEq : (P : Real) = s ^ 2 := by
    dsimp [s]
    exact (Real.sq_sqrt hPRealPos.le).symm
  have hFirst :
      (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real))) <=
        4 / s := by
    have hCast : ((Nat.sqrt P + 1 : Nat) : Real) = c + 1 := by
      simp [c]
    rw [hCast]
    calc
      (c + 1) * (2 / (P : Real)) = (2 * (c + 1)) / (P : Real) := by ring
      _ <= 4 / s := by
        have hMul := mul_le_mul_of_nonneg_right hcOneLeTwoS hsPos.le
        have hCross : 2 * (c + 1) * s <= 4 * (P : Real) := by
          rw [hPEq]
          nlinarith
        have hDenPos : 0 < (P : Real) * s := mul_pos hPRealPos hsPos
        calc
          (2 * (c + 1)) / (P : Real) =
              (2 * (c + 1) * s) / ((P : Real) * s) := by
            field_simp [ne_of_gt hPRealPos, ne_of_gt hsPos]
          _ <= (4 * (P : Real)) / ((P : Real) * s) :=
            (div_le_div_iff_of_pos_right hDenPos).2 hCross
          _ = 4 / s := by
            field_simp [ne_of_gt hPRealPos, ne_of_gt hsPos]
  have hSecond : 2 * (1 / (Nat.sqrt P : Real)) <= 4 / s := by
    change 2 * (1 / c) <= 4 / s
    have hTwoDiv : 2 * (1 / c) = 2 / c := by ring
    rw [hTwoDiv]
    have hCross : 2 * s <= 4 * c := by nlinarith
    have hDenPos : 0 < c * s := mul_pos hcPos hsPos
    calc
      2 / c = (2 * s) / (c * s) := by
        field_simp [ne_of_gt hcPos, ne_of_gt hsPos]
      _ <= (4 * c) / (c * s) :=
        (div_le_div_iff_of_pos_right hDenPos).2 hCross
      _ = 4 / s := by
        field_simp [ne_of_gt hcPos, ne_of_gt hsPos]
  have hEightSqrt : factorizationTowerReserve (Nat.lcmUpto P) <= 8 / s := by
    calc
      factorizationTowerReserve (Nat.lcmUpto P) <=
          (((Nat.sqrt P + 1 : Nat) : Real) * (2 / (P : Real)) +
            2 * (1 / (Nat.sqrt P : Real))) := hSplit
      _ <= 4 / s + 4 / s := add_le_add hFirst hSecond
      _ = 8 / s := by ring
  have hScale : 8 / s = 8 * (P : Real) ^ (-(1 / 2 : Real)) := by
    dsimp [s]
    rw [Real.sqrt_eq_rpow]
    rw [Real.rpow_neg hPRealPos.le]
    simp only [div_eq_mul_inv]
  rw [hScale] at hEightSqrt
  exact hEightSqrt

/-- On natural frontiers, the complete `lcmUpto` tower correction is
`O(P^(-1/2))`. -/
theorem factorizationTowerReserve_lcmUpto_isBigO_rpow_neg_oneHalf :
    Asymptotics.IsBigO (Filter.atTop : Filter Nat)
      (fun P : Nat => factorizationTowerReserve (Nat.lcmUpto P))
      (fun P : Nat => (P : Real) ^ (-(1 / 2 : Real))) := by
  apply Asymptotics.IsBigO.of_bound 8
  filter_upwards [Filter.eventually_atTop.2 (Exists.intro 4 (fun _ h => h))]
    with P hP
  have hBound := factorizationTowerReserve_lcmUpto_le_eight_mul_rpow hP
  have hReserveNonneg := factorizationTowerReserve_nonneg (Nat.lcmUpto P)
  have hPPos : 0 < P := by omega
  have hScalePos : 0 < (P : Real) ^ (-(1 / 2 : Real)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hPPos) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hReserveNonneg,
    abs_of_pos hScalePos] using hBound

/-- The unconditional elementary Chebyshev lower bound gives an eventual
positive linear lower bound for `theta` on natural frontiers. -/
theorem eventually_log_two_div_two_mul_le_chebyshevTheta_nat :
    Filter.Eventually
      (fun P : Nat =>
        (Real.log 2 / 2) * (P : Real) <= Chebyshev.theta (P : Real))
      Filter.atTop := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEpsPos : 0 < Real.log 2 / 8 := div_pos hLogTwoPos (by norm_num)
  have hLogLinear := Real.isLittleO_log_id_atTop.natCast_atTop.bound hEpsPos
  have hLogSqrt :=
    (isLittleO_log_rpow_atTop
      (by norm_num : (0 : Real) < 1 / 2)).natCast_atTop.bound hEpsPos
  filter_upwards [hLogLinear, hLogSqrt,
    Filter.eventually_atTop.2 (Exists.intro 8 (fun _ h => h))]
      with P hLinear hSqrt hPEight
  have hPPos : 0 < P := by omega
  have hPRealPos : 0 < (P : Real) := by exact_mod_cast hPPos
  have hPOne : (1 : Real) <= (P : Real) := by exact_mod_cast hPPos
  have hLogPNonneg : 0 <= Real.log (P : Real) := Real.log_nonneg hPOne
  have hSqrtPPos : 0 < Real.sqrt (P : Real) := Real.sqrt_pos.2 hPRealPos
  have hLinear' :
      Real.log (P : Real) <= (Real.log 2 / 8) * (P : Real) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hLogPNonneg,
      abs_of_pos hPRealPos, id_eq] using hLinear
  have hSqrt' :
      Real.log (P : Real) <=
        (Real.log 2 / 8) * Real.sqrt (P : Real) := by
    have hRpowPos : 0 < (P : Real) ^ (1 / 2 : Real) :=
      Real.rpow_pos_of_pos hPRealPos _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hLogPNonneg,
      abs_of_pos hRpowPos, Real.sqrt_eq_rpow] using hSqrt
  have hPPlusLe : ((P + 1 : Nat) : Real) <= 2 * (P : Real) := by
    exact_mod_cast (by omega : P + 1 <= 2 * P)
  have hLogPPlus :
      Real.log ((P + 1 : Nat) : Real) <=
        Real.log 2 + Real.log (P : Real) := by
    calc
      Real.log ((P + 1 : Nat) : Real) <= Real.log (2 * (P : Real)) :=
        Real.log_le_log (by positivity) hPPlusLe
      _ = Real.log 2 + Real.log (P : Real) := by
        rw [Real.log_mul (by norm_num : Not ((2 : Real) = 0)) hPRealPos.ne']
  have hConst : Real.log 2 <= (Real.log 2 / 8) * (P : Real) := by
    have hEightReal : (8 : Real) <= (P : Real) := by exact_mod_cast hPEight
    nlinarith
  have hLogPPlusQuarter :
      Real.log ((P + 1 : Nat) : Real) <=
        (Real.log 2 / 4) * (P : Real) := by
    linarith
  have hSqrtLogQuarter :
      2 * Real.sqrt (P : Real) * Real.log (P : Real) <=
        (Real.log 2 / 4) * (P : Real) := by
    have hMul := mul_le_mul_of_nonneg_left hSqrt'
      (mul_nonneg (by norm_num : (0 : Real) <= 2) hSqrtPPos.le)
    have hSq : (Real.sqrt (P : Real)) ^ 2 = (P : Real) :=
      Real.sq_sqrt hPRealPos.le
    nlinarith
  have hTheta := Chebyshev.theta_ge P
  rw [Nat.cast_add, Nat.cast_one] at hLogPPlusQuarter
  nlinarith

/-- The exact logarithmic height loss incurred when `log (lcmUpto P)` is
`psi(P)` rather than `theta(P)`. -/
def lcmHeightLoss (P : Nat) : Real :=
  Real.log (Real.log (Chebyshev.psi (P : Real))) -
    Real.log (Real.log (Chebyshev.theta (P : Real)))

/-- Eventually the complete lcm height loss is nonnegative and bounded by the
elementary `log(P)/sqrt(P)` scale. -/
theorem eventually_lcmHeightLoss_nonneg_and_le_log_mul_rpow :
    Filter.Eventually
      (fun P : Nat =>
        0 <= lcmHeightLoss P /\
          lcmHeightLoss P <=
            (4 / Real.log 2) * Real.log (P : Real) *
              (P : Real) ^ (-(1 / 2 : Real)))
      Filter.atTop := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoeffPos : 0 < Real.log 2 / 2 := div_pos hLogTwoPos (by norm_num)
  have hLinearTendsto : Filter.Tendsto
      (fun P : Nat => (Real.log 2 / 2) * (P : Real))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hCoeffPos
  have hAboveExp : Filter.Eventually
      (fun P : Nat => Real.exp 1 < (Real.log 2 / 2) * (P : Real))
      Filter.atTop := hLinearTendsto.eventually_gt_atTop (Real.exp 1)
  filter_upwards [eventually_log_two_div_two_mul_le_chebyshevTheta_nat,
    hAboveExp, Filter.eventually_atTop.2 (Exists.intro 1 (fun _ h => h))]
      with P hThetaLinear hCoeffAbove hPOne
  let th : Real := Chebyshev.theta (P : Real)
  let ps : Real := Chebyshev.psi (P : Real)
  have hPRealOne : (1 : Real) <= (P : Real) := by exact_mod_cast hPOne
  have hPRealPos : 0 < (P : Real) := lt_of_lt_of_le zero_lt_one hPRealOne
  have hLogPNonneg : 0 <= Real.log (P : Real) := Real.log_nonneg hPRealOne
  have hThetaLower : (Real.log 2 / 2) * (P : Real) <= th := by
    exact hThetaLinear
  have hThetaExp : Real.exp 1 < th := lt_of_lt_of_le hCoeffAbove hThetaLower
  have hThetaPos : 0 < th := lt_trans (Real.exp_pos 1) hThetaExp
  have hLogThetaOne : 1 < Real.log th :=
    (Real.lt_log_iff_exp_lt hThetaPos).2 hThetaExp
  have hLogThetaPos : 0 < Real.log th := lt_trans zero_lt_one hLogThetaOne
  have hThetaPsi : th <= ps := by
    exact Chebyshev.theta_le_psi (P : Real)
  have hPsiPos : 0 < ps := lt_of_lt_of_le hThetaPos hThetaPsi
  have hLogThetaPsi : Real.log th <= Real.log ps :=
    Real.log_le_log hThetaPos hThetaPsi
  have hLogPsiPos : 0 < Real.log ps := lt_of_lt_of_le hLogThetaPos hLogThetaPsi
  have hHeightNonneg : 0 <= lcmHeightLoss P := by
    unfold lcmHeightLoss
    exact sub_nonneg.mpr (Real.log_le_log hLogThetaPos hLogThetaPsi)
  have hOuterRatioPos : 0 < Real.log ps / Real.log th :=
    div_pos hLogPsiPos hLogThetaPos
  have hOuter := Real.log_le_sub_one_of_pos hOuterRatioPos
  have hOuterLogEq :
      Real.log (Real.log ps / Real.log th) = lcmHeightLoss P := by
    rw [Real.log_div hLogPsiPos.ne' hLogThetaPos.ne']
    rfl
  have hOuterSubEq :
      Real.log ps / Real.log th - 1 =
        (Real.log ps - Real.log th) / Real.log th := by
    field_simp [hLogThetaPos.ne']
  rw [hOuterLogEq, hOuterSubEq] at hOuter
  have hLogDiffNonneg : 0 <= Real.log ps - Real.log th :=
    sub_nonneg.mpr hLogThetaPsi
  have hHeightLeLogDiff :
      lcmHeightLoss P <= Real.log ps - Real.log th :=
    hOuter.trans (div_le_self hLogDiffNonneg hLogThetaOne.le)
  have hInnerRatioPos : 0 < ps / th := div_pos hPsiPos hThetaPos
  have hInner := Real.log_le_sub_one_of_pos hInnerRatioPos
  have hInnerLogEq : Real.log (ps / th) = Real.log ps - Real.log th := by
    rw [Real.log_div hPsiPos.ne' hThetaPos.ne']
  have hInnerSubEq : ps / th - 1 = (ps - th) / th := by
    field_simp [hThetaPos.ne']
  rw [hInnerLogEq, hInnerSubEq] at hInner
  have hHeightLeGap : lcmHeightLoss P <= (ps - th) / th :=
    hHeightLeLogDiff.trans hInner
  have hPsiThetaBound : ps - th <=
      2 * Real.sqrt (P : Real) * Real.log (P : Real) := by
    exact Chebyshev.psi_sub_theta_le hPRealOne
  have hGapNumerator : 0 <= ps - th := sub_nonneg.mpr hThetaPsi
  have hKernelNumerator :
      0 <= 2 * Real.sqrt (P : Real) * Real.log (P : Real) := by positivity
  have hNumeratorStep : (ps - th) / th <=
      (2 * Real.sqrt (P : Real) * Real.log (P : Real)) / th :=
    div_le_div_of_nonneg_right hPsiThetaBound hThetaPos.le
  have hDenominatorStep :
      (2 * Real.sqrt (P : Real) * Real.log (P : Real)) / th <=
        (2 * Real.sqrt (P : Real) * Real.log (P : Real)) /
          ((Real.log 2 / 2) * (P : Real)) := by
    have hLowerDenPos : 0 < (Real.log 2 / 2) * (P : Real) :=
      mul_pos hCoeffPos hPRealPos
    exact div_le_div_of_nonneg_left hKernelNumerator hLowerDenPos hThetaLower
  have hSqrtPos : 0 < Real.sqrt (P : Real) := Real.sqrt_pos.2 hPRealPos
  have hKernelEq :
      (2 * Real.sqrt (P : Real) * Real.log (P : Real)) /
          ((Real.log 2 / 2) * (P : Real)) =
        (4 / Real.log 2) * Real.log (P : Real) *
          (P : Real) ^ (-(1 / 2 : Real)) := by
    rw [Real.rpow_neg hPRealPos.le, <- Real.sqrt_eq_rpow]
    have hSq : (Real.sqrt (P : Real)) ^ 2 = (P : Real) :=
      Real.sq_sqrt hPRealPos.le
    field_simp [hLogTwoPos.ne', hPRealPos.ne', hSqrtPos.ne']
    nlinarith
  refine And.intro hHeightNonneg ?_
  calc
    lcmHeightLoss P <= (ps - th) / th := hHeightLeGap
    _ <= (2 * Real.sqrt (P : Real) * Real.log (P : Real)) / th :=
      hNumeratorStep
    _ <= (2 * Real.sqrt (P : Real) * Real.log (P : Real)) /
        ((Real.log 2 / 2) * (P : Real)) := hDenominatorStep
    _ = (4 / Real.log 2) * Real.log (P : Real) *
        (P : Real) ^ (-(1 / 2 : Real)) := hKernelEq

/-- The elementary height kernel is little-o of every Nicolas scale with
exponent below one half. -/
theorem log_mul_rpow_neg_oneHalf_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat =>
        Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real)))
      (fun P : Nat => (P : Real) ^ (-b)) := by
  let d : Real := 1 / 2 - b
  have hd : 0 < d := by dsimp [d]; linarith
  have hLog : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat => Real.log (P : Real))
      (fun P : Nat => (P : Real) ^ d) :=
    (isLittleO_log_rpow_atTop hd).natCast_atTop
  have hProduct : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat =>
        Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real)))
      (fun P : Nat =>
        (P : Real) ^ d * (P : Real) ^ (-(1 / 2 : Real))) := by
    exact hLog.mul_isBigO
      (isBigO_refl (fun P : Nat =>
        (P : Real) ^ (-(1 / 2 : Real))) Filter.atTop)
  have hRightEq : Filter.Eventually
      (fun P : Nat =>
        (P : Real) ^ d * (P : Real) ^ (-(1 / 2 : Real)) =
          (P : Real) ^ (-b)) Filter.atTop := by
    filter_upwards [Filter.eventually_atTop.2
      (Exists.intro 1 (fun _ h => h))] with P hPOne
    have hPPos : 0 < (P : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hPOne)
    rw [<- Real.rpow_add hPPos]
    congr 1
    dsimp [d]
    ring
  exact hProduct.congr' (Filter.Eventually.of_forall (fun _ => rfl)) hRightEq

/-- The complete lcm height loss is negligible relative to every Nicolas
oscillation scale `P^(-b)` with `b < 1/2`. -/
theorem lcmHeightLoss_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      lcmHeightLoss (fun P : Nat => (P : Real) ^ (-b)) := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoeffPos : 0 < 4 / Real.log 2 := div_pos (by norm_num) hLogTwoPos
  have hBigO : Asymptotics.IsBigO (Filter.atTop : Filter Nat)
      lcmHeightLoss
      (fun P : Nat =>
        Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real))) := by
    apply Asymptotics.IsBigO.of_bound (4 / Real.log 2)
    filter_upwards [eventually_lcmHeightLoss_nonneg_and_le_log_mul_rpow,
      Filter.eventually_atTop.2 (Exists.intro 1 (fun _ h => h))]
        with P hHeight hPOne
    have hPRealOne : (1 : Real) <= (P : Real) := by exact_mod_cast hPOne
    have hPRealPos : 0 < (P : Real) := lt_of_lt_of_le zero_lt_one hPRealOne
    have hLogPNonneg : 0 <= Real.log (P : Real) := Real.log_nonneg hPRealOne
    have hRpowPos : 0 < (P : Real) ^ (-(1 / 2 : Real)) :=
      Real.rpow_pos_of_pos hPRealPos _
    have hKernelNonneg :
        0 <= Real.log (P : Real) * (P : Real) ^ (-(1 / 2 : Real)) :=
      mul_nonneg hLogPNonneg hRpowPos.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg hHeight.1,
      abs_of_nonneg hKernelNonneg, mul_assoc] using hHeight.2
  exact hBigO.trans_isLittleO
    (log_mul_rpow_neg_oneHalf_isLittleO_rpow_neg hb)

/-- The repository's finite prime set agrees with Mathlib's `primesLE`. -/
theorem primesUpToSet_eq_primesLE (P : Nat) :
    Robin1984.primesUpToSet P = Nat.primesLE P := by
  ext p
  simp [Robin1984.primesUpToSet, Nat.mem_primesLE]

/-- Every finite Nicolas Mertens product at a natural frontier is positive. -/
theorem nicolasMertensProduct_natCast_pos (P : Nat) :
    0 < nicolasMertensProduct (P : Real) := by
  unfold nicolasMertensProduct Chebyshev.mertensProduct
  simp only [Nat.floor_natCast]
  apply Finset.prod_pos
  intro p hp
  have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
  have hpRealPos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
  have hpRealOne : (1 : Real) < (p : Real) := by exact_mod_cast hpPrime.one_lt
  exact sub_pos.mpr ((div_lt_one hpRealPos).2 hpRealOne)

/-- The saturated Euler potential of `lcmUpto P` is exactly the negative
logarithm of Nicolas's finite Mertens product. -/
theorem factorizationEulerSaturation_lcmUpto_eq_neg_log_nicolasMertensProduct
    (P : Nat) :
    factorizationEulerSaturation (Nat.lcmUpto P) =
      -Real.log (nicolasMertensProduct (P : Real)) := by
  classical
  have hFactorNonzero : forall p, Membership.mem (Nat.primesLE P) p ->
      Not ((1 - 1 / (p : Real)) = 0) := by
    intro p hp
    have hpPrime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
    have hpRealPos : 0 < (p : Real) := by exact_mod_cast hpPrime.pos
    have hpRealOne : (1 : Real) < (p : Real) := by exact_mod_cast hpPrime.one_lt
    exact (sub_pos.mpr ((div_lt_one hpRealPos).2 hpRealOne)).ne'
  unfold factorizationEulerSaturation
  rw [Finsupp.sum, factorization_lcmUpto_support_eq_primesUpToSet,
    primesUpToSet_eq_primesLE]
  unfold nicolasMertensProduct Chebyshev.mertensProduct
  simp only [Nat.floor_natCast]
  rw [Real.log_prod hFactorNonzero]
  unfold primeTowerTopCorrection
  rw [Finset.sum_neg_distrib]
  apply congrArg (fun z : Real => -z)
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Nat.cast_zero, zero_add, zpow_neg, zpow_one, one_div]

/-- On the positive natural-frontier domain, Nicolas's logarithm expands into
Euler's constant, the theta height, and the finite Mertens product exactly. -/
theorem nicolasLogMertensOscillation_natCast_eq_expanded
    (P : Nat) (hTheta : 1 < Chebyshev.theta (P : Real)) :
    nicolasLogMertensOscillation (P : Real) =
      Real.eulerMascheroniConstant +
        Real.log (Real.log (Chebyshev.theta (P : Real))) +
          Real.log (nicolasMertensProduct (P : Real)) := by
  have hLogThetaPos : 0 < Real.log (Chebyshev.theta (P : Real)) :=
    Real.log_pos hTheta
  have hProductPos := nicolasMertensProduct_natCast_pos P
  unfold nicolasLogMertensOscillation nicolasFunction
  rw [Real.log_mul
    (mul_ne_zero (Real.exp_ne_zero _) hLogThetaPos.ne') hProductPos.ne']
  rw [Real.log_mul (Real.exp_ne_zero _) hLogThetaPos.ne']
  rw [Real.log_exp]

/-- The logarithmic Robin margin of the complete `lcmUpto P` packet. -/
def lcmRobinLogMargin (P : Nat) : Real :=
  Real.log (abundancy (Nat.lcmUpto P)) - Real.eulerMascheroniConstant -
    Real.log (Real.log (Real.log (Nat.lcmUpto P : Real)))

/-- Exact signed Nicolas-to-Robin identity for `lcmUpto P`.  The two terms
besides `-nicolasLogMertensOscillation` are precisely the complete height and
prime-power losses estimated above. -/
theorem lcmRobinLogMargin_eq_neg_nicolasLog_sub_height_sub_tower
    (P : Nat) (hTheta : 1 < Chebyshev.theta (P : Real)) :
    lcmRobinLogMargin P =
      -nicolasLogMertensOscillation (P : Real) - lcmHeightLoss P -
        factorizationTowerReserve (Nat.lcmUpto P) := by
  have hDecomp := factorizationEulerSaturation_eq_log_abundancy_add_reserve
    (Nat.lcmUpto_ne_zero P)
  have hSaturation :=
    factorizationEulerSaturation_lcmUpto_eq_neg_log_nicolasMertensProduct P
  rw [hSaturation] at hDecomp
  have hLogAbundancy :
      Real.log (abundancy (Nat.lcmUpto P)) =
        -Real.log (nicolasMertensProduct (P : Real)) -
          factorizationTowerReserve (Nat.lcmUpto P) := by
    linarith
  have hNicolas :=
    nicolasLogMertensOscillation_natCast_eq_expanded P hTheta
  unfold lcmRobinLogMargin lcmHeightLoss
  rw [hLogAbundancy, hNicolas]
  rw [<- Chebyshev.psi_eq_log_lcmUpto P]
  ring

/-- The complete lower-order loss in the exact lcm transfer identity. -/
def lcmTransferLoss (P : Nat) : Real :=
  lcmHeightLoss P + factorizationTowerReserve (Nat.lcmUpto P)

/-- The combined height and prime-power loss is negligible relative to every
Nicolas scale below exponent one half. -/
theorem lcmTransferLoss_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      lcmTransferLoss (fun P : Nat => (P : Real) ^ (-b)) := by
  have hTowerScale : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat => (P : Real) ^ (-(1 / 2 : Real)))
      (fun P : Nat => (P : Real) ^ (-b)) :=
    (rpow_neg_oneHalf_isLittleO_rpow_neg hb).natCast_atTop
  have hTower : Asymptotics.IsLittleO (Filter.atTop : Filter Nat)
      (fun P : Nat => factorizationTowerReserve (Nat.lcmUpto P))
      (fun P : Nat => (P : Real) ^ (-b)) :=
    factorizationTowerReserve_lcmUpto_isBigO_rpow_neg_oneHalf.trans_isLittleO
      hTowerScale
  unfold lcmTransferLoss
  exact (lcmHeightLoss_isLittleO_rpow_neg hb).add hTower

/-- The logarithmic lcm Robin margin sampled at the natural floor of a real
frontier. -/
def lcmRobinLogMarginFloor (x : Real) : Real :=
  lcmRobinLogMargin (Nat.floor x)

/-- The complete natural lcm transfer loss remains little-o after sampling at
the floor of a real frontier. -/
theorem lcmTransferLoss_natFloor_isLittleO_rpow_neg
    {b : Real} (hb : b < 1 / 2) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => lcmTransferLoss (Nat.floor x))
      (fun x : Real => x ^ (-b)) := by
  have hComposed : Asymptotics.IsLittleO Filter.atTop
      (fun x : Real => lcmTransferLoss (Nat.floor x))
      (fun x : Real => (Nat.floor x : Real) ^ (-b)) :=
    (lcmTransferLoss_isLittleO_rpow_neg (b := b) hb).comp_tendsto
      tendsto_nat_floor_atTop
  have hFloorNonneg : Filter.Eventually
      (fun x : Real => 0 <= (Nat.floor x : Real)) Filter.atTop :=
    Filter.Eventually.of_forall (fun _ => by positivity)
  have hRealNonneg : Filter.Eventually (fun x : Real => 0 <= x) Filter.atTop :=
    Filter.eventually_ge_atTop 0
  have hScaleTheta : Asymptotics.IsTheta Filter.atTop
      (fun x : Real => (Nat.floor x : Real) ^ (-b))
      (fun x : Real => x ^ (-b)) :=
    Asymptotics.isEquivalent_nat_floor.isTheta.rpow hFloorNonneg hRealNonneg
  exact hComposed.trans_isBigO hScaleTheta.1

/-- Positive Omega excursions are invariant under eventual equality. -/
theorem AtTopOmegaPlus.congr_eventually
    {g1 g2 h : Real -> Real}
    (hg : AtTopOmegaPlus g1 h)
    (hEq : Filter.Eventually (fun x => g1 x = g2 x) Filter.atTop) :
    AtTopOmegaPlus g2 h := by
  choose c hc hLarge using hg
  refine Exists.intro c (And.intro hc ?_)
  intro X
  choose Y hY using Filter.eventually_atTop.mp hEq
  choose x hx hMain using hLarge (max X Y)
  refine Exists.intro x (And.intro (le_trans (le_max_left X Y) hx) ?_)
  have hxY : Y <= x := le_trans (le_max_right X Y) hx
  rw [<- hY x hxY]
  exact hMain

/-- Eventually the floor-sampled lcm Robin margin is exactly Nicolas's
negative logarithmic oscillation minus the complete transfer loss. -/
theorem eventually_lcmRobinLogMarginFloor_eq_neg_nicolasLog_sub_loss :
    Filter.Eventually
      (fun x : Real =>
        lcmRobinLogMarginFloor x =
          -nicolasLogMertensOscillation x - lcmTransferLoss (Nat.floor x))
      Filter.atTop := by
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoeffPos : 0 < Real.log 2 / 2 := div_pos hLogTwoPos (by norm_num)
  have hLinearTendsto : Filter.Tendsto
      (fun P : Nat => (Real.log 2 / 2) * (P : Real))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hCoeffPos
  have hCoeffAboveOne : Filter.Eventually
      (fun P : Nat => 1 < (Real.log 2 / 2) * (P : Real)) Filter.atTop :=
    hLinearTendsto.eventually_gt_atTop 1
  have hThetaNat : Filter.Eventually
      (fun P : Nat => 1 < Chebyshev.theta (P : Real)) Filter.atTop := by
    filter_upwards [eventually_log_two_div_two_mul_le_chebyshevTheta_nat,
      hCoeffAboveOne] with P hTheta hCoeff
    exact lt_of_lt_of_le hCoeff hTheta
  have hThetaFloor : Filter.Eventually
      (fun x : Real => 1 < Chebyshev.theta (Nat.floor x : Real)) Filter.atTop :=
    tendsto_nat_floor_atTop.eventually hThetaNat
  filter_upwards [hThetaFloor] with x hTheta
  have hIdentity :=
    lcmRobinLogMargin_eq_neg_nicolasLog_sub_height_sub_tower
      (Nat.floor x) hTheta
  unfold lcmRobinLogMarginFloor lcmTransferLoss
  rw [hIdentity, nicolasLogMertensOscillation_natFloor]
  ring

/-- Negative Nicolas excursions survive both complete lcm transfer losses and
become positive excursions of the exact lcm Robin logarithmic margin. -/
theorem lcmRobinLogMarginFloor_atTopOmegaPlus_of_nicolasOmegaMinus
    {b : Real} (hb : b < 1 / 2)
    (hOmega : AtTopOmegaMinus nicolasLogMertensOscillation
      (fun x : Real => x ^ (-b))) :
    AtTopOmegaPlus lcmRobinLogMarginFloor
      (fun x : Real => x ^ (-b)) := by
  unfold AtTopOmegaMinus Asymptotics.AtTopOmegaMinus at hOmega
  have hScalePos : Filter.Eventually
      (fun x : Real => 0 < x ^ (-b)) Filter.atTop := by
    filter_upwards [Filter.eventually_gt_atTop (0 : Real)] with x hx
    exact Real.rpow_pos_of_pos hx _
  have hLoss := lcmTransferLoss_natFloor_isLittleO_rpow_neg (b := b) hb
  have hCombined := hOmega.add_isLittleO hScalePos hLoss.neg_left
  apply AtTopOmegaPlus.congr_eventually hCombined
  filter_upwards [eventually_lcmRobinLogMarginFloor_eq_neg_nicolasLog_sub_loss]
    with x hIdentity
  rw [hIdentity]
  ring

/-- Positive excursions of the floor-sampled lcm margin yield arbitrarily
large natural frontiers with positive exact lcm Robin logarithmic margin. -/
theorem arbitrarilyLarge_nat_lcmRobinLogMargin_pos_of_atTopOmegaPlus
    {b : Real}
    (hOmega : AtTopOmegaPlus lcmRobinLogMarginFloor
      (fun x : Real => x ^ (-b))) :
    forall N : Nat, Exists fun P : Nat =>
      N <= P /\ 0 < lcmRobinLogMargin P := by
  choose c hc hLarge using hOmega
  intro N
  choose x hx hExcursion using hLarge (max (N : Real) 1)
  have hxN : (N : Real) <= x := le_trans (le_max_left _ _) hx
  have hxOne : (1 : Real) <= x := le_trans (le_max_right _ _) hx
  have hxPos : 0 < x := lt_of_lt_of_le zero_lt_one hxOne
  let P := Nat.floor x
  have hNP : N <= P := (Nat.le_floor_iff hxPos.le).2 hxN
  have hScalePos : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  have hMarginFloor : 0 < lcmRobinLogMarginFloor x :=
    lt_of_lt_of_le (mul_pos hc hScalePos) hExcursion
  refine Exists.intro P (And.intro hNP ?_)
  exact hMarginFloor

/-- Every positive frontier is bounded by its complete `lcmUpto` packet. -/
theorem frontier_le_lcmUpto {P : Nat} (hP : 1 <= P) :
    P <= Nat.lcmUpto P := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos P)
  unfold Nat.lcmUpto
  simpa only [id_eq] using
    (Finset.dvd_lcm (s := Finset.Icc 1 P) (f := id)
      (Finset.mem_Icc.mpr (And.intro hP le_rfl)))

/-- Positivity of the exact lcm logarithmic margin is a literal failure of
Robin's inequality once the lcm packet lies above the cutoff. -/
theorem not_nativeRobinInequality_lcmUpto_of_logMargin_pos
    {P : Nat} (hCut : 5040 < Nat.lcmUpto P)
    (hMargin : 0 < lcmRobinLogMargin P) :
    Not (Robin1984.Core.NativeRobinInequality (Nat.lcmUpto P)) := by
  let n := Nat.lcmUpto P
  have hnPos : 0 < n := Nat.lcmUpto_pos P
  have hBoundPos : 0 < robinBoundRatio n := robinBoundRatio_pos_of_cutoff hCut
  have hAbundancyPos : 0 < abundancy n := abundancy_pos hnPos
  have hLogBound := log_robinBoundRatio_eq_of_cutoff hCut
  have hLogLt : Real.log (robinBoundRatio n) < Real.log (abundancy n) := by
    unfold lcmRobinLogMargin at hMargin
    dsimp [n] at hBoundPos hAbundancyPos hLogBound
    rw [hLogBound]
    linarith
  have hExpLt := Real.exp_lt_exp.mpr hLogLt
  have hBoundLt : robinBoundRatio n < abundancy n := by
    rw [Real.exp_log hBoundPos, Real.exp_log hAbundancyPos] at hExpLt
    exact hExpLt
  intro hRobin
  have hRobinRatio :=
    (nativeRobinInequality_iff_abundancy_lt_bound hnPos).mp hRobin
  exact (not_lt_of_ge hBoundLt.le) hRobinRatio

/-- Negative Nicolas Omega excursions below exponent one half force actual
Robin counterexamples at arbitrarily large `lcmUpto` packets. -/
theorem arbitrarilyLarge_lcmUpto_robinCounterexample_of_nicolasOmegaMinus
    {b : Real} (hb : b < 1 / 2)
    (hOmega : AtTopOmegaMinus nicolasLogMertensOscillation
      (fun x : Real => x ^ (-b))) :
    forall N : Nat, Exists fun P : Nat =>
      N <= P /\ 5040 < Nat.lcmUpto P /\
        Not (Robin1984.Core.NativeRobinInequality (Nat.lcmUpto P)) := by
  have hMarginOmega :=
    lcmRobinLogMarginFloor_atTopOmegaPlus_of_nicolasOmegaMinus hb hOmega
  intro N
  choose P hNP hMargin using
    arbitrarilyLarge_nat_lcmRobinLogMargin_pos_of_atTopOmegaPlus hMarginOmega
      (max N 5041)
  have hNLe : N <= P := le_trans (le_max_left N 5041) hNP
  have hPMin : 5041 <= P := le_trans (le_max_right N 5041) hNP
  have hPPositive : 1 <= P := by omega
  have hPLcm : P <= Nat.lcmUpto P := frontier_le_lcmUpto hPPositive
  have hCut : 5040 < Nat.lcmUpto P := by omega
  exact Exists.intro P (And.intro hNLe (And.intro hCut
    (not_nativeRobinInequality_lcmUpto_of_logMargin_pos hCut hMargin)))

/-- Conditional arithmetic half of Robin's source theorem: Nicolas's negative
oscillation conclusion contradicts `NativeRobinInequalityAll`. -/
theorem not_nativeRobinInequalityAll_of_nicolasOmegaMinus
    {b : Real} (hb : b < 1 / 2)
    (hOmega : AtTopOmegaMinus nicolasLogMertensOscillation
      (fun x : Real => x ^ (-b))) :
    Not Robin1984.Core.NativeRobinInequalityAll := by
  intro hAll
  choose P _hP hCut hNot using
    arbitrarilyLarge_lcmUpto_robinCounterexample_of_nicolasOmegaMinus
      hb hOmega 0
  exact hNot (hAll (Nat.lcmUpto P) hCut)
end Robin1984
end

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1.H4 := by
  intro b hbPos hbHalf hyp
  exact Robin1984.not_nativeRobinInequalityAll_of_nicolasOmegaMinus hbHalf hyp
