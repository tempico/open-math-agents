import Mathlib

/-!
# At what rates can creatures in a conservative cellular automaton expand?

Source: https://mathoverflow.net/questions/283819 (Joseph Van Name, 2017-10-19)
Credit: @tempico

The source's setup. An alphabet is a finite set with a distinguished
letter `0` and a weight `w a` for each letter, with `w 0 = 0` and
`w a > 0` for `a ≠ 0`. Configurations are elements of `A^ℤ` with the
product topology (A discrete). A one-dimensional cellular automaton is
a continuous `φ : A^ℤ → A^ℤ` commuting with the shift
`τ(x)_n = x_{n-1}`. `φ` is conservative (for the weights `w`) when it
preserves the total weight `Σ(x) = ∑_n w (x_n)` of every configuration.
For a configuration of finite total weight the width
`W(x) = max {m - n | x_m ≠ 0, x_n ≠ 0}` is the diameter of its
(nonzero) support, and the growth of a configuration under `φ` is
`G(φ, x)(n) = W(φⁿ(x))`. Two functions `f, g : ℕ → ℕ` are coarsely
equivalent, `f ≃ g`, when there are positive integer constants
`c, d` with `f n ≤ c * g (c * n)` and `g n ≤ d * f (d * n)` for all
`n`. The reference family is `f_r(n) = ⌊1 + n^r⌋` for `r ∈ [0, 1]`.

The source's question ("easier question", the one answered claim here):
the real numbers `r ∈ [0, 1]` such that `f_r ≃ G(φ, x)` for some
conservative `φ` and some `x` with `Σ(x) < ∞` are precisely the
rational numbers. `main` pins exactly that claim as a set equality.

Translation notes, stated so a reviewer can check them:

* Alphabet: the source's "finite set of cardinality at least two" is a
  `Type` (universe 0; every finite type is equivalent, as a finite
  discrete type, to one in `Type 0`, and continuity, conservation and
  growth all transport along such an equivalence, so nothing is lost)
  carrying `[Fintype A]`, `Nontrivial A` (cardinality ≥ 2), a
  `TopologicalSpace A` structure with `DiscreteTopology A` (the source
  gives `A` the discrete topology), the zero letter and the weights.
* Total weight: `totalWeight w x` is the supremum over all finite sets
  of sites of the sum of the weights of the letters there — an element
  of `ℕ∞`, finite exactly when only finitely many sites carry a
  nonzero letter. This is the source's `Σ`, without needing a
  topology on the naturals: weights are nonnegative, so the supremum
  over finite partial sums is the honest total.
* Cellular automaton (Hedlund): `IsCA φ` = continuity + commuting with
  the shift `shift x n = x (n - 1)` (the source's `τ`).
* Conservation: for every configuration, total weight is preserved.
* Width: the source defines `W(x) = max {m - n | x_m ≠ 0, x_n ≠ 0}`
  for configurations of finite total weight (its `{x_m ≠ 0, y_n ≠ 0}`
  is a typo for `x_n`; the two indices range over the nonzero
  support). `width zero x` computes exactly this diameter
  (`Finset.max' - Finset.min'` of the finite support) whenever the
  support is finite, and `0` when the support is empty or a single
  site (then the source's max is `0`). The `0` completion for the
  empty support is immaterial for the claim: an all-zero `x` has
  constant-`0` growth, which is never coarsely equivalent to any
  `f_r` (each `f_r n ≥ 1`).
* Growth: `growth zero φ x n = width zero (φ^[n] x)` — the source's
  `G(φ, x)`. For a conservative `φ` and `Σ(x) < ∞` every iterate again
  has finite total weight, so all the values of `G` are honest
  widths of finite-support configurations.
* `f_r`: `fOf r n = ⌊1 + n^r⌋` with the natural number `n` cast to a
  real; `⌊·⌋ ≥ 1` always, so `Int.toNat` truncation is exact.
* `≃`: positive integer constants `c, d` (the source's `r, s`,
  renamed here to avoid clashing with the exponent); the products
  `c * g (c * n)` are natural-number products, so the constants are
  naturals by construction of the source's display, and positivity is
  the meaningful reading (`c = 0` would force `f ≡ 0`).
* The claim itself: the set of `r ∈ [0, 1]` achievable by some
  conservative automaton from some finite-weight configuration
  equals the set of `r ∈ [0, 1]` that are rational.
-/

namespace OMA.S_mo_283819

/-- The left shift on configurations: `(shift x) n = x (n - 1)`, the
source's `τ`. -/
def shift {A : Type} (x : ℤ → A) : ℤ → A :=
  fun n => x (n - 1)

/-- `totalWeight w x`: the total weight of a configuration — the
supremum over finite sets of sites of the sum of the weights there
(the source's `Σ(x)`); finite exactly when only finitely many sites
carry a nonzero letter. -/
noncomputable def totalWeight {A : Type} (w : A → ℕ) (x : ℤ → A) : ℕ∞ :=
  ⨆ s : Finset ℤ, (s.sum (fun n => w (x n)) : ℕ∞)

/-- `IsCA φ`: `φ` is a one-dimensional cellular automaton over the
alphabet `A` — a continuous self-map of `A^ℤ` (product topology on
the alphabet) that commutes with the shift (Hedlund's
characterization, and the source's definition). -/
def IsCA {A : Type} [TopologicalSpace A] (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  Continuous φ ∧ ∀ x : ℤ → A, φ (shift x) = shift (φ x)

/-- `IsConservative w φ`: `φ` preserves the total weight of every
configuration. -/
def IsConservative {A : Type} (w : A → ℕ) (φ : (ℤ → A) → (ℤ → A)) : Prop :=
  ∀ x : ℤ → A, totalWeight w (φ x) = totalWeight w x

open scoped Classical in
/-- `width zero x`: the diameter of the nonzero support of a
configuration — the source's `W(x) = max {m - n | x_m ≠ 0, x_n ≠ 0}`
(read on the source's own typo) whenever the support is finite;
`0` when the support has at most one site. -/
noncomputable def width {A : Type} (zero : A) (x : ℤ → A) : ℕ :=
  if h : {n : ℤ | x n ≠ zero}.Finite then
    let s : Finset ℤ := h.toFinset
    if hn : s.Nonempty then (s.max' hn - s.min' hn).toNat else 0
  else 0

/-- `growth zero φ x`: the growth of the width of the orbit of `x`
under `φ` — the source's `G(φ, x)`. -/
noncomputable def growth {A : Type} (zero : A) (φ : (ℤ → A) → (ℤ → A))
    (x : ℤ → A) : ℕ → ℕ :=
  fun n => width zero (φ^[n] x)

/-- `fOf r n = ⌊1 + n^r⌋`: the source's reference family `f_r`. -/
noncomputable def fOf (r : ℝ) : ℕ → ℕ :=
  fun n => (Int.floor (1 + (n : ℝ) ^ r)).toNat

/-- `GrowthEquiv f g`: coarse equivalence of growth rates — the
source's `f ≃ g` (positive integer constants, renamed `c, d` to keep
`r` for the exponent). -/
def GrowthEquiv (f g : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
    ∀ n : ℕ, f n ≤ c * g (c * n) ∧ g n ≤ d * f (d * n)

/-- `achievable r`: the exponent `r` is realized by some conservative
cellular automaton — there is an alphabet (a finite discrete type of
cardinality ≥ 2) with a zero letter and weights, a cellular automaton
`φ` conservative for those weights, and a configuration of finite
total weight whose growth under `φ` is coarsely equivalent to
`f_r`. (The topological structure is bound explicitly, since the
existential quantifier carries no instance binders; the discrete
topology is the source's own choice for the alphabet.) -/
def achievable (r : ℝ) : Prop :=
  ∃ (A : Type) (T : TopologicalSpace A) (_D : @DiscreteTopology A T)
    (_F : Fintype A) (_N : Nontrivial A) (zero : A) (w : A → ℕ),
    w zero = 0 ∧ (∀ a : A, a ≠ zero → 0 < w a) ∧
    ∃ (φ : (ℤ → A) → (ℤ → A)), @IsCA A T φ ∧ IsConservative w φ ∧
      ∃ x : ℤ → A, totalWeight w x < ⊤ ∧ GrowthEquiv (fOf r) (growth zero φ x)

/-- **Conservative cellular automaton growth rates are exactly the
rational exponents (source: MathOverflow 283819).** The real numbers
`r` in `[0, 1]` for which some conservative one-dimensional cellular
automaton has some finite-weight configuration growing coarsely like
`⌊1 + n^r⌋` are precisely the rationals in `[0, 1]`. -/
theorem main :
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ achievable r} =
      {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, r = (q : ℝ)} := by
  sorry

end OMA.S_mo_283819
