module

public import UnitSphereFib.LinkingDegree

@[expose] public section

/-!
# Lemma 2.1: linking of unit spheres

For disjoint unit `n`-spheres `S₁`, `S₂` in `ℝ^d`, `n + 2 ≤ d ≤ 2n + 1`, `S₁` is linked with
`S₂` (some, equivalently every, parametrization of `S₁` is not null-homotopic in `ℝ^d ∖ S₂`) iff
`S₂` meets the plane of `S₁` exactly once inside and exactly once outside `S₁`; interlacing
forces `d = 2n + 1`.

* `UnitSphere.nullhomotopicIn_of_not_isInterlaced` (unlinked direction) and
  `UnitSphere.not_nullhomotopicIn_of_isInterlaced` (linked direction) give `lemma_2_1`;
* `lemma_2_1_dim`: the subspaces of interlaced spheres meet in a line, so they span a space of
  dimension `2n + 1`.
-/

namespace UnitSphereFib

variable {d n : ℕ}

/-- **Lemma 2.1 of arXiv:2210.13981.** Two disjoint unit `n`-spheres `S₁`, `S₂` in `ℝ^d`,
`n + 2 ≤ d ≤ 2n + 1`, are linked (a parametrization of `S₁` by the unit sphere of `ℝ^{n+1}` is not
null-homotopic in `ℝ^d ∖ S₂`) iff `S₂` meets the plane of `S₁` exactly once inside and exactly
once outside `S₁`. -/
theorem lemma_2_1 {S₁ S₂ : UnitSphere d n} (h1 : n + 2 ≤ d) (h2 : d ≤ 2 * n + 1)
    (hdisj : Disjoint S₁.carrier S₂.carrier) : Linked S₁ S₂ ↔ IsInterlaced S₁ S₂ := by
  refine ⟨UnitSphere.isInterlaced_of_linked h1, fun hI => ?_⟩
  obtain ⟨e, he⟩ := S₁.exists_isParam
  exact ⟨hdisj, e, he, UnitSphere.not_nullhomotopicIn_of_isInterlaced h2 hdisj hI he⟩

/-- **Lemma 2.1 of arXiv:2210.13981, last sentence.** Disjoint interlaced unit `n`-spheres in
`ℝ^d`, `d ≤ 2n + 1`, live in dimension `d = 2n + 1`; so two unit `n`-spheres can only be linked
in dimension `2n + 1`. -/
theorem lemma_2_1_dim {S₁ S₂ : UnitSphere d n} (h2 : d ≤ 2 * n + 1)
    (hdisj : Disjoint S₁.carrier S₂.carrier) (h : IsInterlaced S₁ S₂) : d = 2 * n + 1 :=
  le_antisymm h2 (UnitSphere.two_mul_add_one_le_of_isInterlaced hdisj h)

/-- Linked unit `n`-spheres in `ℝ^d`, `n + 2 ≤ d ≤ 2n + 1`, live in dimension `d = 2n + 1`. -/
theorem eq_of_linked {S₁ S₂ : UnitSphere d n} (h1 : n + 2 ≤ d) (h2 : d ≤ 2 * n + 1)
    (h : Linked S₁ S₂) : d = 2 * n + 1 :=
  lemma_2_1_dim h2 h.1 ((lemma_2_1 h1 h2 h.1).1 h)

/-- For disjoint interlaced unit spheres, `d ≤ 2n + 1`, no parametrization of `S₁` is
null-homotopic in `ℝ^d ∖ S₂`; for not interlaced ones, `n + 2 ≤ d`, every parametrization is.
So linking does not depend on the parametrization. -/
theorem linked_iff_forall {S₁ S₂ : UnitSphere d n} (h1 : n + 2 ≤ d) (h2 : d ≤ 2 * n + 1)
    (hdisj : Disjoint S₁.carrier S₂.carrier) :
    Linked S₁ S₂ ↔ ∀ e, S₁.IsParam e → ¬ NullhomotopicIn (S₁.param e) S₂.carrier := by
  refine ⟨fun h e he => UnitSphere.not_nullhomotopicIn_of_isInterlaced h2 hdisj
    ((lemma_2_1 h1 h2 hdisj).1 h) he, fun h => ?_⟩
  obtain ⟨e, he⟩ := S₁.exists_isParam
  exact ⟨hdisj, e, he, h e he⟩

end UnitSphereFib
