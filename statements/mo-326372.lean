import Mathlib

/-!
# Asymptotically discrete ultrafilters in ZFC

Source: https://mathoverflow.net/questions/326372 (Taras Banakh, 2019-03-07)
Credit: @tempico

The source's question. An ultrafilter `𝒰` on `ω` is *discrete*
(Definition 1 of the source) when for every injective map `f : ω → ℝ`
some `U ∈ 𝒰` has `f(U)` a discrete subspace of the real line, and
*nowhere dense* when some `U ∈ 𝒰` has `f(U)` nowhere dense. Every p-point
is discrete and every discrete ultrafilter is nowhere dense; by a result
of Shelah there are models of ZFC with no nowhere dense ultrafilters at
all. The source asks for asymptotic counterparts of these notions on the
integers:

* A subset `D` of a metric space `(X, d)` is *asymptotically discrete*
  when for every `r ∈ ℕ` there is a bounded set `B ⊆ X` with
  `d(x,y) ≥ r` for all distinct `x, y ∈ D \ B`. The source then
  specializes: a subset `D ⊆ ℤ` is asymptotically discrete iff for every
  `n ∈ ω` there is a **finite** `B ⊆ ℤ` with `|x − y| ≥ n` for all
  distinct `x, y ∈ D \ B` (bounded subsets of `ℤ` are finite). This
  `ℤ`-version is the one used below.

* An ultrafilter `𝒰` on `ω` is *asymptotically discrete* (Definition 2,
  verbatim) when **for every injective map `f : ω → ℤ` there exists a
  set `U ∈ 𝒰` whose image `f(U)` is asymptotically discrete in the
  metric space `ℤ` endowed with the standard Euclidean metric.**

Petrenko and Protasov proved that every p-point and every q-point is
asymptotically discrete, and that under CH there are asymptotically
discrete ultrafilters which are neither. The question the file pins is
the source's Problem 1:

  **Problem 1. Does an asymptotically discrete ultrafilter exist in
  ZFC?**

`main` states the positive reading: such an ultrafilter exists.

Translation notes, stated so a reviewer can check them:

* "Exists in ZFC" is pinned as plain existence in Lean's foundation
  (a ZFC-provable example proves the Lean statement; this is the
  platform's standing convention for "in ZFC" questions).

* The ultrafilter is required to be **free** (non-principal). The
  source quantifies over ultrafilters on `ω` in a context (p-points,
  q-points, Shelah's models) where only free ultrafilters are at issue:
  its Remark 1 says a model of ZFC *without* asymptotically discrete
  ultrafilters would have no p-points and no q-points, which is only a
  coherent statement for free ultrafilters (principal ultrafilters
  exist in every model and are trivially asymptotically discrete — for
  a principal `𝒰` at `n`, take `U = {n}`, whose image is a one-point,
  hence asymptotically discrete, set). Free is expressed the standard
  Mathlib way: `(𝒰 : Filter ℕ) ≤ Filter.cofinite`, i.e. every cofinite
  subset of `ω` belongs to `𝒰` (for an ultrafilter on `ω` this is
  equivalent to `𝒰 ≠ pure n` for every `n`).

* "Injective" is `Function.Injective f`, and `U ∈ 𝒰` is membership in
  the ultrafilter (Mathlib's `Ultrafilter ℕ` carries it). The image
  `f '' U` is the set-theoretic image.

* The Euclidean distance on `ℤ` is `(x - y).natAbs`, so
  `r ≤ (x - y).natAbs` reads `|x − y| ≥ r`; `r` ranges over all of `ω`
  (`∀ r : ℕ`), as in the source's Definition (for `r = 0` the condition
  is vacuous).

* `IsAsymptoticallyDiscrete` is stated with `B : Set ℤ` and `B.Finite`,
  the source's own `ℤ`-specialization ("for every `n ∈ ω` there exists
  a finite set `B ⊂ ℤ` …"); it is equivalent to the metric-space
  Definition with bounded `B`, since the bounded subsets of `ℤ` are
  exactly the finite ones.
-/

namespace OMA.S_mo_326372

/-- `IsAsymptoticallyDiscrete D`: the source's metric notion,
specialized to `ℤ` as the source itself states it — for every `r ∈ ω`
there is a finite `B ⊆ ℤ` such that any two distinct points of `D`
outside `B` are at Euclidean distance at least `r`. -/
def IsAsymptoticallyDiscrete (D : Set ℤ) : Prop :=
  ∀ r : ℕ, ∃ B : Set ℤ, B.Finite ∧
    ∀ x ∈ D \ B, ∀ y ∈ D \ B, x ≠ y → r ≤ (x - y).natAbs

/-- `IsAsymptoticallyDiscreteUltrafilter 𝒰`: the source's Definition 2,
verbatim — every injective enumeration `f : ω → ℤ` of the integers has
some `U ∈ 𝒰` whose image `f(U)` is an asymptotically discrete subset
of `ℤ`. -/
def IsAsymptoticallyDiscreteUltrafilter (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ f : ℕ → ℤ, Function.Injective f → ∃ U ∈ 𝒰, IsAsymptoticallyDiscrete (f '' U)

/-- **Problem 1 of MathOverflow 326372 (Banakh).** There exists a free
ultrafilter on `ω` that is asymptotically discrete in the sense of the
source's Definition 2: for every injective `f : ω → ℤ`, some member of
the ultrafilter has asymptotically discrete image. Whether such an
ultrafilter is provable in ZFC is the source's open Problem 1; Petrenko
and Protasov showed every p-point and q-point is one. -/
theorem main :
    ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      IsAsymptoticallyDiscreteUltrafilter 𝒰 := by
  sorry

end OMA.S_mo_326372
