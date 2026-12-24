module

public import TopComb.GCW.HopfTheorem.CochainNorm

/-!
# The forgetful map from equivariant cohomology in the top degree

Let a finite group `W` act on a relative `W`-complex `(U, B)` with free `n`-cells, and let `M` be a
`ℤW`-module with a homomorphism `e : M → N` of its underlying group. Suppose that `W` acts on `N`
(through `e`) and on `Hⁿ(Uₙ; N)` by the same signs. We compute the composition

`𝔥ⁿ_W(U, B; M) → Hⁿ(Uₙ, B; M) → Hⁿ(Uₙ; N)`

(`TopComb.RelGCWComplex.absoluteComparison`) as in the proof of T. tom Dieck, *Transformation
Groups*, Proposition II(4.9). The group acts trivially on the target, so the class of a norm `N a`
is `|W|` times the class of `a`. Since every equivariant cochain is a norm:

* `TopComb.RelGCWComplex.SameSigns.absoluteComparison_dvd`: the image consists of multiples of
  `|W|`;
* `TopComb.RelGCWComplex.SameSigns.exists_absoluteComparison_eq`: every multiple of `|W|` occurs, if
  `Hⁿ(B; N) = 0` and there are no `(n + 1)`-cells;
* `TopComb.RelGCWComplex.SameSigns.absoluteComparison_injective_of_free`: the map is injective if
  `Hⁿ⁻¹(B; N) = 0`, the coefficient map is an isomorphism, and `Hⁿ(Uₙ; N)` has no `|W|`-torsion. If
  the class of `N a` is zero, so is that of `a`; then `a` is a coboundary `b ∂` and `N a = N(b) ∂`.

The statements for cochains (`TopComb.RelGCWComplex.SameSigns.equivariantClass_dvd`,
`exists_equivariantClass_eq`, `exists_boundary_of_equivariantClass_eq_zero`) hold in all degrees
`n = m + 1 ≥ 1`; those for `absoluteComparison` are in degrees `n = m + 2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb.RelGCWComplex

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} (K : RelGCWComplex.{0, 0} G C D) {M : Rep.{0} ℤ G} {N : ModuleCat.{0} ℤ}
  (e : ModuleCat.of ℤ M ⟶ N) {m : ℕ}

/-- The class in `Hⁿ(Xₙ; N)`, `n = m + 1`, of an equivariant cochain of degree `n`. -/
def equivariantClass (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    letI := K.toRelCWComplex
    (skeletonObj C (m + 2)).singularCohomology Z ℤ N (m + 1) :=
  letI := K.toRelCWComplex
  skeletalClass C Z N m (K.forgetCochain φ ≫ e)

theorem equivariantClass_sub (φ ψ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    K.equivariantClass e (φ - ψ) = K.equivariantClass e φ - K.equivariantClass e ψ := by
  unfold equivariantClass
  rw [K.forgetCochain_sub, Preadditive.sub_comp, map_sub]

/-- The absolute class of an equivariant cohomology class is that of any representing cocycle. -/
theorem absoluteComparison_π (z : (K.cellularCochains ℤ M).cycles (m + 2)) :
    K.absoluteComparison e m ((K.cellularCochains ℤ M).homologyπ (m + 2) z) =
      K.equivariantClass (m := m + 1) e ((K.cellularCochains ℤ M).iCycles (m + 2) z) := by
  let := K.toRelCWComplex
  unfold absoluteComparison
  erw [K.cellularComparison_apply]
  rfl

/-- `G` acts on the coefficients `N` and on the cohomology `Hⁿ(Xₙ; N)`, `n = m + 1`, by the same
signs. -/
structure SameSigns (ε : G →* ℤˣ) (m : ℕ) : Prop where
  coefficient : ∀ g : G, ModuleCat.ofHom (M.ρ g) ≫ e = ((ε g : ℤˣ) : ℤ) • e
  cohomology : letI := K.toRelCWComplex
    ∀ (g : G) (u : (skeletonObj C (m + 2)).singularCohomology Z ℤ N (m + 1)),
      TopCat.singularCohomologyMap (skeletonMap C C (K.isCellular_smulHom g) (m + 2)) (m + 1) u =
        ((ε g : ℤˣ) : ℤ) • u

namespace SameSigns

variable {K e} {ε : G →* ℤˣ}

/-- Conjugation of a cochain does not change its class. -/
theorem skeletalClass_conj (hε : K.SameSigns e ε m) (g : G)
    (a : letI := K.toRelCWComplex
      cellularChainGroup C Z (m + 1) ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    skeletalClass C Z N m (K.conjCochain g a ≫ e) = skeletalClass C Z N m (a ≫ e) := by
  let := K.toRelCWComplex
  unfold conjCochain
  rw [Category.assoc, Category.assoc, hε.coefficient, skeletalClass_map]
  refine (hε.cohomology _ _).trans ?_
  rw [Preadditive.comp_zsmul, map_zsmul, smul_smul, ← Units.val_mul, ← map_mul,
    inv_mul_cancel, map_one, Units.val_one, one_smul]

variable [Fintype G]

/-- **The composition `N t` is multiplication by `|W|`** (tom Dieck, p. 124), on absolute classes:
the class of a norm `N a` is `|W|` times the class of `a`. -/
theorem equivariantClass_norm (hε : K.SameSigns e ε m)
    (a : letI := K.toRelCWComplex
      cellularChainGroup C Z (m + 1) ⟶ ModuleCat.of ℤ M) :
    letI := K.toRelCWComplex
    K.equivariantClass e (K.cochainNorm a) =
      (Fintype.card G : ℤ) • skeletalClass C Z N m (a ≫ e) := by
  let := K.toRelCWComplex
  unfold equivariantClass
  rw [K.forgetCochain_cochainNorm, Preadditive.sum_comp, map_sum]
  simp only [hε.skeletalClass_conj, Finset.sum_const, Finset.card_univ]
  rw [natCast_zsmul]

/-- **Proposition II(4.9)(i) for cochains, divisibility.** The absolute class of an equivariant
cochain of top degree is a multiple of the group order. -/
theorem equivariantClass_dvd (hε : K.SameSigns e ε m) (hfree : ∀ j, K.isotropy (m + 1) j = ⊥)
    (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) :
    ∃ u, K.equivariantClass e φ = (Fintype.card G : ℤ) • u := by
  obtain ⟨a, rfl⟩ := K.cochainNorm_surjective hfree φ
  exact ⟨_, hε.equivariantClass_norm a⟩

/-- **Proposition II(4.9)(i) for cochains, realization.** If `Hⁿ(B; N) = 0`, every multiple of the
group order is the absolute class of an equivariant cochain. -/
theorem exists_equivariantClass_eq (hε : K.SameSigns e ε m) [IsIso e]
    (hD : letI := K.toRelCWComplex
      IsZero ((skeletonObj C 0).singularCohomology Z ℤ N (m + 1)))
    (u : letI := K.toRelCWComplex
      (skeletonObj C (m + 2)).singularCohomology Z ℤ N (m + 1)) :
    ∃ φ : (K.cellularChains ℤ).X (m + 1) ⟶ M,
      K.equivariantClass e φ = (Fintype.card G : ℤ) • u := by
  let := K.toRelCWComplex
  obtain ⟨a, rfl⟩ := skeletalClass_surjective C Z N m hD u
  refine ⟨K.cochainNorm (M := M) (a ≫ inv e), ?_⟩
  rw [hε.equivariantClass_norm, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Proposition II(4.9)(ii) for cochains, injectivity.** If `Hⁿ⁻¹(B; N) = 0`, an equivariant
cochain of top degree with zero absolute class is an equivariant coboundary. -/
theorem exists_boundary_of_equivariantClass_eq_zero (hε : K.SameSigns e ε m)
    (hfree : ∀ j, K.isotropy (m + 1) j = ⊥) [IsIso e]
    (hD : letI := K.toRelCWComplex
      IsZero ((skeletonObj C 0).singularCohomology Z ℤ N m))
    (htors : letI := K.toRelCWComplex
      ∀ u : (skeletonObj C (m + 2)).singularCohomology Z ℤ N (m + 1),
        (Fintype.card G : ℤ) • u = 0 → u = 0)
    (φ : (K.cellularChains ℤ).X (m + 1) ⟶ M) (hφ : K.equivariantClass e φ = 0) :
    ∃ b : (K.cellularChains ℤ).X m ⟶ M, (K.cellularChains ℤ).d (m + 1) m ≫ b = φ := by
  let := K.toRelCWComplex
  obtain ⟨a, rfl⟩ := K.cochainNorm_surjective hfree φ
  rw [hε.equivariantClass_norm] at hφ
  obtain ⟨b, hb⟩ := exists_boundary_of_skeletalClass_eq_zero C Z N m hD _ (htors _ hφ)
  have hb' : cellularDifferential C Z m ≫ (b ≫ inv e) = a := by
    rw [← Category.assoc, hb, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact ⟨K.cochainNorm (M := M) (b ≫ inv e),
    (K.cochainNorm_boundary (M := M) (b ≫ inv e)).symm.trans (congrArg K.cochainNorm hb')⟩

variable (hε : K.SameSigns e ε (m + 1))

include hε

/-- **Proposition II(4.9)(i), divisibility**, for `n = m + 2`. -/
theorem absoluteComparison_dvd (hfree : ∀ j, K.isotropy (m + 2) j = ⊥)
    (v : K.cellularCohomology ℤ M (m + 2)) :
    ∃ u, K.absoluteComparison e m v = (Fintype.card G : ℤ) • u := by
  obtain ⟨z, rfl⟩ := (K.cellularCochains ℤ M).moduleCat_homologyπ_surjective (m + 2) v
  rw [K.absoluteComparison_π]
  exact hε.equivariantClass_dvd hfree _

/-- **Proposition II(4.9)(i), realization**, for `n = m + 2`. If `Hⁿ(B; N) = 0`, every multiple of
the group order is the absolute class of an equivariant cohomology class. -/
theorem exists_absoluteComparison_eq [IsIso e] [IsEmpty (K.cell (m + 3))]
    (hD : letI := K.toRelCWComplex
      IsZero ((skeletonObj C 0).singularCohomology Z ℤ N (m + 2)))
    (u : letI := K.toRelCWComplex
      (skeletonObj C (m + 3)).singularCohomology Z ℤ N (m + 2)) :
    ∃ v : K.cellularCohomology ℤ M (m + 2),
      K.absoluteComparison e m v = (Fintype.card G : ℤ) • u := by
  obtain ⟨φ, hφ⟩ := hε.exists_equivariantClass_eq hD u
  let L := K.cellularCochains ℤ M
  have h0 : (K.cellularChains ℤ).d (m + 3) (m + 2) ≫ φ = 0 :=
    (K.isZero_cellularChains_X_of_isEmpty ℤ (m + 3)).eq_of_src _ _
  let z := L.moduleCatCyclesMk (n := m + 2) φ (m + 3) (by simp) h0
  have hz : L.iCycles (m + 2) z = φ := L.iCycles_moduleCatCyclesMk _ _ _ _ _
  refine ⟨L.homologyπ (m + 2) z, (K.absoluteComparison_π e z).trans ?_⟩
  exact (congrArg (K.equivariantClass (m := m + 1) e) hz).trans hφ

/-- **Proposition II(4.9)(ii), injectivity**, for `n = m + 2`. If `Hⁿ⁻¹(B; N) = 0`, an equivariant
cohomology class of top degree is determined by its absolute class. -/
theorem absoluteComparison_injective_of_free (hfree : ∀ j, K.isotropy (m + 2) j = ⊥) [IsIso e]
    (hD : letI := K.toRelCWComplex
      IsZero ((skeletonObj C 0).singularCohomology Z ℤ N (m + 1)))
    (htors : letI := K.toRelCWComplex
      ∀ u : (skeletonObj C (m + 3)).singularCohomology Z ℤ N (m + 2),
        (Fintype.card G : ℤ) • u = 0 → u = 0) :
    Function.Injective (K.absoluteComparison e m) := by
  intro v w h
  let L := K.cellularCochains ℤ M
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (m + 2) v
  obtain ⟨y, rfl⟩ := L.moduleCat_homologyπ_surjective (m + 2) w
  rw [K.absoluteComparison_π, K.absoluteComparison_π] at h
  let ζ : (K.cellularChains ℤ).X (m + 2) ⟶ M := L.iCycles (m + 2) z
  let η : (K.cellularChains ℤ).X (m + 2) ⟶ M := L.iCycles (m + 2) y
  have h' : K.equivariantClass (m := m + 1) e ζ = K.equivariantClass (m := m + 1) e η := h
  obtain ⟨b, hb⟩ := hε.exists_boundary_of_equivariantClass_eq_zero hfree hD htors (ζ - η) (by
    rw [K.equivariantClass_sub, h', sub_self])
  exact (L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ (m + 1)) z y).2 ⟨b, hb⟩

end SameSigns

end TopComb.RelGCWComplex
