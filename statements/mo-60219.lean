import Mathlib

/-!
# Lower bounds on sums of S-units

Source: https://mathoverflow.net/questions/60219 (Francesco Sica, 2011-03-31)
Credit: @tempico

The question, in full: let `S` be a fixed finite set of valuations on `ℚ`
containing the archimedean one. An `S`-unit is `x ∈ ℚ` such that `|x|_v = 1` for
all `v ∉ S`. For `S`-units `x₀, …, xₙ` set

* `N = N(x₀, …, xₙ) = ∏_{v ∈ S} |x₀ + … + xₙ|_v`,
* `H = H(x₀, …, xₙ) = ∏_{v ∈ S} max {|x₀|_v, …, |xₙ|_v}`.

The source records that it is known that whenever the subsums of
`x₀ + … + xₙ` do not vanish, then for any `ε > 0` one has `N > c * H ^ (1 - ε)`
for some `c > 0` depending only on `ε` and `n` (with `S` fixed, its dependence
is not tracked), and asks whether there is a lower bound with an explicit
dependence on `n`; in particular, whether there is a lower bound of the form
`N > C ^ (-n ^ k) * H ^ (1 - δ)` for some absolute constants `C, k, δ > 0`.

`main` below pins the positive answer to that question: there are absolute real
constants `C > 0`, `k > 0` and `δ` with `0 < δ < 1` such that for every finite
set `S` of primes (the non-archimedean valuations; the archimedean one belongs
to `S` by hypothesis), every `n ≥ 1` and every `n+1`-tuple of `S`-units all of
whose nonempty subsums are nonzero, the bound `N > C ^ (-(n ^ k)) * H ^ (1 - δ)`
holds. Absolute means: `C`, `k`, `δ` do not depend on `S`, on `n` or on the
tuple, which is the reading of the source (the constants of the known bound
are allowed to depend on `S`; the asked-for constants are absolute).

Translation notes, stated so a reviewer can check faithfulness against the
source question:

* a finite set of valuations of `ℚ` containing the archimedean one is rendered
  by the finite set `S` of primes carrying the non-archimedean valuations; the
  archimedean valuation is always present, so the products `N` and `H` run over
  the archimedean place together with the primes of `S`;
* `|x|_p` is the `p`-adic norm `padicNorm p x` (with `|0|_p = 0`, the `Mathlib`
  convention; the non-degeneracy hypothesis excludes zero summands anyway);
  `|x|_∞` is the usual absolute value;
* `S`-unit means: `|x|_q = 1` for every prime `q ∉ S` (no condition at the
  archimedean place, which lies in `S`);
* the non-degeneracy condition is read as: every subsum over a nonempty set of
  indices is nonzero, including the full sum (this is the reading under which
  the known lower bounds are stated, and it also forces every `x i` to be
  nonzero);
* the constant is read as `C ^ (-(n ^ k))` with real exponentiation; the tuple
  `x₀, …, xₙ` of the source is indexed by `Fin (n + 1)`.

Degenerate-parameter sweep:

* `n = 0` (a single `S`-unit) is excluded, and the claim starts at `n ≥ 1` (at
  least two units). For `n = 0` the product formula for the `S`-unit `x₀` gives
  `N = |x₀|_∞ * ∏_{p ∈ S} |x₀|_p = 1` and `H = 1` identically, so the strict
  inequality `1 > C ^ 0 * 1 ^ (1 - δ) = 1` fails for every choice of constants:
  including `n = 0` would falsify the claim for a reason unrelated to the
  question asked, which is about the dependence on the number of summands.
* `S = ∅` is allowed (only the archimedean valuation): then the `S`-units are
  `±1`, no p-adic factors appear in `N` or `H`, and the claim is a statement
  about ordinary integers; e.g. for `x₀ = x₁ = 1` it reads
  `C ^ (-1) * 1 ^ (1 - δ) < 2`, true for every `C > 0`, `δ ∈ (0, 1)`.
* `δ` is constrained to `(0, 1)`, and the constraint is load-bearing. By the
  product formula the total sum `x = Σ x i` is nonzero (the full subsum does
  not vanish) and satisfies `|x|_q ≤ max_i |x i|_q = 1` for primes `q ∉ S`
  (the summands are `S`-units and the `q`-adic norm is non-archimedean), so
  `N = |x|_∞ * ∏_{p ∈ S} |x|_p = 1 / ∏_{q ∉ S} |x|_q ≥ 1`; likewise each `x i`
  has `|x i|_∞ * ∏_{p ∈ S} |x i|_p = 1` (product formula, `S`-unit), and a
  maximum of products is at most the product of the maxima, so `H ≥ 1`.
  Allowing `δ ≥ 1` would therefore make the bound
  `C ^ (-(n ^ k)) * H ^ (1 - δ) ≤ C ^ (-(n ^ k)) < 1 ≤ N` hold for, say,
  `C = 2`, `k = 1`, `δ = 1` with no number theory at all: the unconstrained
  reading is vacuously satisfiable and would not answer the source. The
  constraint keeps the pin the contentful reading of the source's
  `H ^ (1 - δ)`, the same shape as the known Evertse-type bounds
  (`N > c * H ^ (1 - ε)` with `ε ∈ (0, 1)`).
-/

namespace OMA.S_mo_60219

/-- `SumNoVanish x`: every subsum of the tuple `x` over a nonempty set of
indices is nonzero, including the full sum. This is the non-degeneracy
condition of the source (`whenever subsums of `x₀ + … + xₙ` do not vanish`);
it implies every `x i` is nonzero. -/
def SumNoVanish {n : ℕ} (x : Fin (n + 1) → ℚ) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → (∑ i ∈ I, x i) ≠ 0

/-- `IsSUnit S x`: `x` is an `S`-unit, where `S` is the finite set of primes
carrying the non-archimedean valuations of the source (the archimedean place
belongs to `S` by hypothesis): every valuation outside `S` and the
archimedean place takes the value `1` on `x`. -/
def IsSUnit (S : Finset ℕ) (x : ℚ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∉ S → padicNorm q x = 1

/-- `SumNorm S x`: the quantity `N` of the source, the product over the
valuations in `S` (together with the archimedean one) of the norm of the total
sum `x₀ + … + xₙ`. -/
def SumNorm (S : Finset ℕ) {n : ℕ} (x : Fin (n + 1) → ℚ) : ℝ :=
  |(∑ i ∈ Finset.univ, x i)| * ∏ p ∈ S, (padicNorm p (∑ i ∈ Finset.univ, x i) : ℝ)

/-- `Height S x`: the quantity `H` of the source, the product over the
valuations in `S` (together with the archimedean one) of the largest norm of a
single summand. -/
def Height (S : Finset ℕ) {n : ℕ} (x : Fin (n + 1) → ℚ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i => |(x i : ℝ)|) *
    ∏ p ∈ S, (Finset.univ.sup' Finset.univ_nonempty fun i => (padicNorm p (x i) : ℝ))

/-- **Lower bounds on sums of S-units.** There are absolute constants
`C > 0`, `k > 0` and `δ` with `0 < δ < 1` such that: for every finite set `S` of
primes, every `n ≥ 1` and every `n + 1`-tuple `x` of `S`-units all of whose
nonempty subsums are nonzero, `N > C ^ (-(n ^ k)) * H ^ (1 - δ)`, where `N =
SumNorm` and `H = Height`. This is the positive answer to the source question:
a lower bound for the product of the norms of a non-degenerate sum of S-units
with explicit, absolute dependence on the number of summands. (The constraint
`δ < 1` is part of the content: `N ≥ 1` and `H ≥ 1` always hold by the product
formula, so an unconstrained `δ` would make the bound trivially satisfiable;
see the degenerate-parameter sweep above.) -/
theorem main :
    ∃ C k δ : ℝ, 0 < C ∧ 0 < k ∧ 0 < δ ∧ δ < 1 ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        ∀ n : ℕ, 1 ≤ n → ∀ x : Fin (n + 1) → ℚ,
          SumNoVanish x → (∀ i, IsSUnit S (x i)) →
            C ^ (-((n : ℝ) ^ k)) * Height S x ^ (1 - δ) < SumNorm S x := by
  sorry

end OMA.S_mo_60219
