module

public import TopComb.TransformationGroups.InfiniteSphereJoinAction

/-!
# Section III.7: the involutions on `S^∞ * K` and `(S^∞ * K) × Sⁿ`

The remark at the end of Section III.7 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 148: `remark_III_7_15_join`, `remark_III_7_15_join_prod` and
`remark_III_7_15_join_finitistic`. The infinite sphere itself is in
`ChapterIII/FreeInvolutions.lean`.

`S^∞` is `TopComb.Cech.infiniteSphere`, the unit vectors of `ℓ²(ℕ)` with finitely many nonzero
coordinates, with the metric topology and the antipodal action of `ℤ₂ = {1, -1}`. The join `S^∞ * K`
is `TopComb.LeftJoin S^∞ K`: the points `((1 - t) x, t y)` with the coarsest topology for which `t`,
`x` (where `t < 1`) and `y` (where `t > 0`) are continuous. The space `K` is arbitrary in the first
statement and metrizable where Čech cohomology is used; `X` is a homology `n`-sphere if
`Ȟ*(X; ℤ) ≅ Ȟ*(Sⁿ; ℤ)` (`TopComb.Cech.IsIntCohomologySphere`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction TopComb

namespace CompactTransformationGroups

/-- **The remark on `S^∞ * K`** (Bredon, *Introduction to Compact Transformation Groups*, p. 148).
The infinite sphere `S^∞` is contractible and carries a free involution, the antipodal map; and for
every space `K`, the join `S^∞ * K` is contractible, and the involution
`((1 - t) x, t y) ↦ ((1 - t) (-x), t y)` of `S^∞ * K` has fixed set `K`, the set `t = 1`, and orbit
space `P^∞ * K`, where `P^∞ = S^∞/{1, -1}`. -/
theorem remark_III_7_15_join (K : Type) [TopologicalSpace K] :
    (ContractibleSpace Cech.infiniteSphere ∧
      ∀ (c : ℤˣ) (x : Cech.infiniteSphere), c • x = x → c = 1) ∧
    ContractibleSpace (LeftJoin Cech.infiniteSphere K) ∧
    (∃ φ : K ≃ₜ fixedPoints ℤˣ (LeftJoin Cech.infiniteSphere K), ∀ y,
      (φ y : LeftJoin Cech.infiniteSphere K).weight = 1 ∧
        ∀ h, (φ y : LeftJoin Cech.infiniteSphere K).snd h = y) ∧
    ∃ ψ : orbitRel.Quotient ℤˣ (LeftJoin Cech.infiniteSphere K) ≃ₜ
        LeftJoin (orbitRel.Quotient ℤˣ Cech.infiniteSphere) K,
      ∀ z, (ψ (Quotient.mk _ z)).weight = z.weight ∧
        (∀ h h', (ψ (Quotient.mk _ z)).fst h = Quotient.mk _ (z.fst h')) ∧
        ∀ h h', (ψ (Quotient.mk _ z)).snd h = z.snd h' :=
  ⟨⟨inferInstance, fun _ _ => Cech.eq_one_of_smul_infiniteSphere_eq⟩, inferInstance,
    ⟨LeftJoin.fixedHomeomorph Cech.fixedPoints_infiniteSphere, fun _ => ⟨rfl, fun _ => rfl⟩⟩,
    LeftJoin.orbitHomeomorph, fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- **The remark on `(S^∞ * K) × Sⁿ`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 148). For every metrizable space `K` and every `n`, the space `(S^∞ * K) × Sⁿ` is a homology
`n`-sphere, and even homotopy equivalent to `Sⁿ`; the involution `(z, v) ↦ (-z, v)`, where
`z ↦ -z` is the involution of `S^∞ * K`, has the fixed set `K × Sⁿ`. -/
theorem remark_III_7_15_join_prod (K : Type) [TopologicalSpace K]
    [TopologicalSpace.MetrizableSpace K] (n : ℕ) :
    Cech.IsIntCohomologySphere
      (LeftJoin Cech.infiniteSphere K × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n ∧
    Nonempty (ContinuousMap.HomotopyEquiv
      (LeftJoin Cech.infiniteSphere K × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ∧
    ∃ J : (LeftJoin Cech.infiniteSphere K × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
        (LeftJoin Cech.infiniteSphere K × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (∀ p, J p = ((-1 : ℤˣ) • p.1, p.2)) ∧ Function.Involutive J ∧
        Nonempty (K × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ {p | J p = p}) :=
  ⟨LeftJoin.isIntCohomologySphere_prod n, ⟨LeftJoin.prodHomotopyEquiv _⟩,
    (Homeomorph.smul (-1 : ℤˣ)).prodCongr (Homeomorph.refl _), fun _ => rfl,
    fun p => Prod.ext (by
      change (-1 : ℤˣ) • (-1 : ℤˣ) • p.1 = p.1
      rw [smul_smul, neg_one_mul, neg_neg, one_smul]) rfl,
    ⟨LeftJoin.prodFixedHomeomorph (g := (-1 : ℤˣ)) fun x hx =>
      absurd (Cech.eq_one_of_smul_infiniteSphere_eq hx) (by decide)⟩⟩

/-- **The remark on `S^∞ * K`: the spaces are not finitistic** (Bredon, *Introduction to Compact
Transformation Groups*, p. 148). Neither `S^∞ * K` nor `(S^∞ * K) × Sⁿ` is finitistic. So the
fixed sets `K` and `K × Sⁿ` of `remark_III_7_15_join` and `remark_III_7_15_join_prod`, for an
arbitrary metrizable space `K`, show that Theorems III.7.9–III.7.12 need the assumption that the spaces are
finitistic. -/
theorem remark_III_7_15_join_finitistic (K : Type) [TopologicalSpace K] (n : ℕ) :
    ¬ Cech.Finitistic (LeftJoin Cech.infiniteSphere K) ∧
      ¬ Cech.Finitistic
        (LeftJoin Cech.infiniteSphere K × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact ⟨LeftJoin.not_finitistic Cech.not_finitistic_infiniteSphere,
    LeftJoin.not_finitistic_prod Cech.not_finitistic_infiniteSphere _⟩

end CompactTransformationGroups
