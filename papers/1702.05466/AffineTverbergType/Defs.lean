module

public import TopComb.Prescribable.Exact
public import TopComb.Prescribable.Inputs
public import TopComb.Por.Defs

@[expose] public section

/-!
# Definitions of arXiv:1702.05466, §2

The paper prescribes faces of exact dimensions `dim σᵢ = dᵢ`. The exact notions
`TopPrescribableEq` ("Tverberg prescribable") and `AffPrescribableEq` ("affinely Tverberg
prescribable") are in the library (`TopComb/Prescribable/Exact.lean`), with their equivalence to
the `≤`-forms `TopPrescribable`, `AffPrescribable`. Here:

* `TvAdmissible r d dd`: *Tverberg admissible*, `⌊d/2⌋ ≤ d₁ ≤ ⋯ ≤ d_r ≤ d` and
  `∑ dᵢ = (r-1)d`.
* `APConj`: Conjecture 2.1 (the AP conjecture, `r` a prime power), with exact dimensions.
* `AffAPConjEq`: Conjecture 2.2 (the affine AP conjecture), with exact dimensions.
* `TopOccurs c f` and `TopBLN r d`: the continuous relaxation of the first half of
  Conjecture 2.3 (Bukh–Loh–Nivasch): every colorful partition (`TopComb.Colorful`) occurs as a
  Tverberg partition for every continuous map `Δ_N → ℝ^d`, `N` large. The affine first half,
  for generic point sequences, is `TopComb.PorStatement` (Pór's theorem, proved:
  `exists_dense_occurs_of_colorful`).
* `Conjecture_2_3 r d`: Conjecture 2.3 (Bukh–Loh–Nivasch), both halves, for generic sequences:
  sequences whose lift `(1, xᵢ)` is in general position (`TopComb.GP`, `TopComb.lift`).
* `Problem_2_6 r d dd`: the question of Problem 2.6 for one tuple.
* `tup123 r = (1, 2, 3, …, 3)`: the tuple of Corollary 2.9.
-/

noncomputable section

open Finset

namespace AffineTverbergType
open TopComb

variable {r d : ℕ}

/-- `(d₁, …, d_r)` is *Tverberg admissible* for `r` and `d` (§2): `∑ dᵢ = (r-1)d` and
`⌊d/2⌋ ≤ d₁ ≤ d₂ ≤ ⋯ ≤ d_r ≤ d`. -/
def TvAdmissible (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  Monotone dd ∧ (∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) ∧ ∑ i, dd i = (r - 1) * d

/-- **Conjecture 2.1** (the AP conjecture): for `r` a prime power and `d ≥ 1`, every Tverberg
admissible `r`-tuple is Tverberg prescribable (exact dimensions). Refuted: `not_APConj`. -/
def APConj : Prop :=
  ∀ (r d : ℕ) (dd : Fin r → ℕ), IsPrimePow r → 1 ≤ d → TvAdmissible r d dd →
    TopPrescribableEq r d dd

/-- **Conjecture 2.2** (the affine AP conjecture): for `r ≥ 2` and `d ≥ 1`, every Tverberg
admissible `r`-tuple is affinely Tverberg prescribable (exact dimensions). Proved:
`affAPConjEq`. -/
def AffAPConjEq : Prop :=
  ∀ (r d : ℕ) (dd : Fin r → ℕ), 2 ≤ r → 1 ≤ d → TvAdmissible r d dd →
    AffPrescribableEq r d dd

/-- The partition of `{0, …, n-1}` with classes `c⁻¹(j)` *occurs* as a Tverberg partition for
the continuous map `f : Δ_N → ℝ^d`: for some order embedding `e : Fin n ↪o Fin (N + 1)`, the faces
spanned by the vertex sets `e(c⁻¹(j))` have images with a common point. For an affine map this is
`TopComb.Occurs` for the sequence of vertex images (`topOccurs_affMap_iff`). -/
def TopOccurs {n N : ℕ} (c : Fin n → Fin r) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ∃ e : Fin n ↪o Fin (N + 1),
    ImagesMeet f fun j => (univ.filter fun k => c k = j).map e.toEmbedding

/-- The continuous relaxation of the first half of **Conjecture 2.3** (Bukh–Loh–Nivasch): every
colorful partition of `{0, …, (r-1)(d+1)}` into `r` classes occurs as a Tverberg partition for
every continuous map `Δ_N → ℝ^d`, for `N` large enough. Refuted for `r ≥ 3`, `d = 3`
(`corollary_2_9_not_topBLN`). -/
def TopBLN (r d : ℕ) : Prop :=
  ∀ c : Fin ((r - 1) * (d + 1) + 1) → Fin r, Colorful r d c →
    ∃ N : ℕ, ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) → TopOccurs c f

/-- **Conjecture 2.3** (Bukh–Loh–Nivasch, arXiv:1702.05466): every colorful partition of
`{0, …, (r-1)(d+1)}` into `r` classes occurs as a Tverberg partition in every sufficiently long
sequence of generic points of `ℝ^d`; for every other partition there are arbitrarily long generic
sequences in which it does not occur. A sequence `x` is generic if its lift `(1, xᵢ)` is in
general position (`TopComb.GP`). Proved by Pór: `conjecture_2_3`. -/
def Conjecture_2_3 (r d : ℕ) : Prop :=
  ∀ c : Fin ((r - 1) * (d + 1) + 1) → Fin r,
    (Colorful r d c → ∃ M, ∀ N ≥ M, ∀ x : Fin N → Fin d → ℝ,
        (∀ p ≤ d + 1, GP p (lift x)) → Occurs c x) ∧
      (¬ Colorful r d c → ∀ M, ∃ N ≥ M, ∃ x : Fin N → Fin d → ℝ,
        (∀ p ≤ d + 1, GP p (lift x)) ∧ ¬ Occurs c x)

/-- **Problem 2.6** (arXiv:1702.05466), for one tuple: every sequence of `(r-1)(d+2)+1` points
of `ℝ^d` has pairwise disjoint index sets `Xᵢ` with `|Xᵢ| = dᵢ + 1` whose convex hulls share a
point. The paper asks whether this holds for every Tverberg admissible tuple. Points may repeat
(`affPrescribableEqAt_iff_points` gives the point-set form). -/
def Problem_2_6 (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  AffPrescribableEqAt r d ((r - 1) * (d + 2)) dd

/-- The tuple `(1, 2, 3, …, 3)` of Corollary 2.9. -/
def tup123 (r : ℕ) (i : Fin r) : ℕ :=
  if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 2 else 3

/-- Tverberg admissible tuples are admissible in the sense of `TopComb.Admissible`
(which asks for `∑ dᵢ ≥ (r-1)d`). -/
theorem TvAdmissible.admissible {dd : Fin r → ℕ} (h : TvAdmissible r d dd) :
    Admissible r d dd :=
  ⟨h.1, h.2.1, h.2.2.ge⟩

end AffineTverbergType

end
