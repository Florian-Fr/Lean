module

public import TopComb.PLTop.PLVocab

@[expose] public section

/-!
# The PL inputs C4′ and C5 of Thm 6.1

The PL proof of `GlobalDisjunctionStmt` ([paper, Thm. 6.1] in point form; for the route and the
steps of the printed argument for which it supplies more detail, see `docs/routes.tex`) uses five PL results C1–C5.
Each is stated as a `Prop` in the vocabulary of `PLTop/PLVocab.lean`. Some intermediate theorems
take them as hypotheses; none is an axiom, and all are proved.

* C1, surgery of intersection ([paper, Lemma 6.2 (i)] = [AMSW21, Lem. 2.1(a)], strengthened). The
  form used in the middle steps of Thm 6.1 is C1♭, `SurgeryCone d` (`PLTop/Surgery/Statement.lean`),
  proved: `surgeryCone` (`PLTop/Surgery/SAsm.lean`). Its clause 3♭ gives general position only on
  a polyhedron; the use site completes it to relative general position with C5
  (`StepPre.exists_adapt`, `PLTop/DisjSurgery.lean`).
* C2, the Whitney trick ([paper, Lemma 6.2 (ii)] = [AMSW21, Lem. 2.1(b)]). The form used in the
  last step of Thm 6.1 is C2♭, `WhitneyCone d` (`PLTop/Whitney/Statement.lean`), proved:
  `whitneyCone` (`PLTop/Whitney/Proof.lean`).
* C3, tubes and regular neighbourhoods. C3(a), tubes around two-segment paths, is `exists_tube`
  (`PLTop/Tube.lean`). For C3(b), regular neighbourhoods: the disks that occur are cones from a
  generic apex over a closed polygon, and C3(b) for such disks, `RegNbhdConeStatement d`
  (`PLTop/ConeNbhdInput.lean`), is proved: `exists_regNbhd_of_isConeDisk` (`RegNbhd/Input.lean`).
* C4′, `GPExtendStatement d`: extension of a PL map from a subpolyhedron into a PL ball, taking
  the rest into the interior, in general position whenever the fixed part is
  (Rourke–Sanderson [RS72, Ch. 5]; extension into a ball and relative general position).
  Proved: `exists_pl_extension_into_ball`.
* C5, `GPApproxRelStatement d`: relative general-position approximation [RS72, Ch. 5]: a PL map in
  general position and non-degenerate on a subpolyhedron `A` is approximated, fixed on `A`, by
  one in general position. Proved: `exists_gpOn_approx_rel`.

C4′ and C5 assume the fixed map non-degenerate on `A` (`IsPieceInjOn`), as the relative
general-position theorems do. Dimension counts with cell dimensions alone would not suffice: a map
that collapses a segment of `A` collapses it in every simplex containing that segment, whatever
the perturbation off `A`.
-/

noncomputable section

open Set Filter Topology Module

namespace TopComb

/-- **C4′: extension into a ball, in general position** ([RS72, Ch. 5]: extension into a ball and
relative general position). Proved: `exists_pl_extension_into_ball`.

Let `C i` be finitely many cells of dimension `≤ n i` in `ℝ^M`, `A ⊆ P ⊆ ⋃ C i` polyhedra, and
`h` PL on the fixed part `(⋃ C i) \ (P \ A)` with `h(A) ⊆ U` for a PL `d`-ball `U`. (The values
of `h` on `P \ A` are replaced, so `h` need not be PL, or continuous, there.) Then `h|_A` extends
to a PL map `g` on `P` (with `g = h` off `P \ A`) that maps `P` into `U` and `P \ A` into
`int U`. If `h` is in general position on the fixed part and non-degenerate on `A`, then `g` can
be chosen in general position. -/
def GPExtendStatement (d : ℕ) : Prop :=
  ∀ (M : ℕ) (ι : Type) [Finite ι] (C : ι → Set (Fin M → ℝ)) (n : ι → ℕ),
    (∀ i, IsPolytopeLE (C i) (n i)) →
  ∀ (P A : Set (Fin M → ℝ)), IsPolyhedron P → IsPolyhedron A → A ⊆ P → P ⊆ ⋃ i, C i →
  ∀ (h : (Fin M → ℝ) → Fin d → ℝ), TauCeti.IsPiecewiseAffineOn h ((⋃ i, C i) \ (P \ A)) →
  ∀ (U : Set (Fin d → ℝ)), IsPLBall d U → MapsTo h A U →
  ∃ g : (Fin M → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn g P ∧
    EqOn g h ((⋃ i, C i) \ (P \ A)) ∧ MapsTo g P U ∧ MapsTo g (P \ A) (interior U) ∧
    (GPOn C n h ((⋃ i, C i) \ (P \ A)) → IsPieceInjOn h A → GPOn C n g univ)

@[deprecated (since := "2026-12-13")] alias GPExtendInput := GPExtendStatement

/-- **C5: relative general-position approximation** ([RS72, Ch. 5]). Proved:
`exists_gpOn_approx_rel`. `PLApproxStatement` is the absolute case.

Let `C i` be finitely many cells of dimension `≤ n i` in `ℝ^M` and `h` PL on `⋃ C i`, in general
position and non-degenerate on a polyhedron `A`. For every `ε > 0` there is a PL `g`, equal to
`h` on `A` and within `ε` of `h` on `⋃ C i`, in general position. -/
def GPApproxRelStatement (d : ℕ) : Prop :=
  ∀ (M : ℕ) (ι : Type) [Finite ι] (C : ι → Set (Fin M → ℝ)) (n : ι → ℕ),
    (∀ i, IsPolytopeLE (C i) (n i)) →
  ∀ (h : (Fin M → ℝ) → Fin d → ℝ), TauCeti.IsPiecewiseAffineOn h (⋃ i, C i) →
  ∀ (A : Set (Fin M → ℝ)), IsPolyhedron A → GPOn C n h A → IsPieceInjOn h A →
  ∀ ε : ℝ, 0 < ε → ∃ g : (Fin M → ℝ) → Fin d → ℝ, TauCeti.IsPiecewiseAffineOn g (⋃ i, C i) ∧
    EqOn g h A ∧ (∀ z ∈ ⋃ i, C i, dist (g z) (h z) < ε) ∧ GPOn C n g univ

@[deprecated (since := "2026-12-13")] alias GPApproxRelInput := GPApproxRelStatement

end TopComb
