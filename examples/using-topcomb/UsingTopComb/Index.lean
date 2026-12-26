import TopComb.Index.Relations

/-!
# The index of a space with an involution

Let the group `ℤˣ = {1, -1}` act on a space `X`, that is, let `x ↦ (-1) • x` be an involution of
`X`. Three numbers compare `X` with the spheres `Sⁿ` with the antipodal action:

* the index `ind X`, the least `n` with an equivariant map `X → Sⁿ`;
* the coindex `coind X`, the largest `n` with an equivariant map `Sⁿ → X`;
* the height `ht X`, for free actions on Hausdorff spaces: the largest `n` for which the `n`-th
  power of the first Stiefel–Whitney class of the double cover `X → X/±1` is not zero.

They satisfy `coind X ≤ ht X ≤ ind X`, and all three are `n` for `Sⁿ`. The values are in
`WithBot ℕ∞`: `⊥` for the empty space, `⊤` if there is no bound. `Sphere n` is the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`, and `EquivariantMap ℤˣ X Y` the type of continuous equivariant
maps.
-/

open TopComb TopComb.Examples TopComb.Z2

/-- The index does not decrease along equivariant maps, so there is no continuous map `Sᵐ → Sⁿ` with
`g (-x) = -g x` for `n < m`. -/
example {m n : ℕ} (hmn : n < m) (g : C(Sphere m, Sphere n)) : ¬ ∀ x, g (-x) = -g x := by
  intro hg
  let G : EquivariantMap ℤˣ (Sphere m) (Sphere n) := ⟨g, fun ε x => by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [one_smul]
    · simpa only [TauCeti.Sphere.neg_one_smul] using hg x⟩
  have h : ind (Sphere m) ≤ ind (Sphere n) := ind_le_of_equivariantMap G
  rw [ind_sphere, ind_sphere] at h
  exact hmn.not_ge (by exact_mod_cast h)

/-- The product `Sᵐ × Sⁿ` with the involution `(x, y) ↦ (-x, -y)` has index `min m n`: the
projections bound the index from above, and the diagonal map of the smaller sphere bounds the
coindex from below. -/
example (m n : ℕ) : ind (Sphere m × Sphere n) = min (m : WithBot ℕ∞) n := by
  apply le_antisymm
  · simpa only [ind_sphere] using ind_prod_le (X := Sphere m) (Y := Sphere n)
  · have h := min_coind_le_coind_prod (X := Sphere m) (Y := Sphere n)
    rw [coind_sphere, coind_sphere] at h
    exact h.trans coind_le_ind

/-- If a free action on a Hausdorff space `X` has coindex and index `n`, then its height is `n` as
well. -/
example {X : Type} [TopologicalSpace X] [T2Space X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]
    [IsCancelSMul ℤˣ X] {n : ℕ} (h₁ : coind X = n) (h₂ : ind X = n) : ht X = n :=
  le_antisymm (h₂ ▸ ht_le_ind) (h₁ ▸ coind_le_ht)
