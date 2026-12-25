module

public import TopComb.WreathSquare.ElementaryAbelianRegular
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

@[expose] public section

/-!
# The mod-2 group cohomology of symmetric groups and iterated wreath products

The statements on the cohomology of the classifying spaces `BG` in
`TopComb.WreathSquare.InfiniteTower`, `TopComb.WreathSquare.ElementaryAbelianDetection` and
`TopComb.WreathSquare.ElementaryAbelianRegular`, for the group cohomology `Hⁿ(G; 𝔽₂)` of Mathlib,
`cohomologyTwo G n = groupCohomology (Rep.trivial 𝔽₂ G 𝔽₂) n`, and the restriction
`cohomologyTwoRes φ n` along a homomorphism `φ`.

* `cohomologyTwoRes_sylowHom_injective`: **Theorem 4.1 of arXiv:2004.12350 for `d = ∞`**, the
  restriction `H*(Sym(2^m); 𝔽₂) → H*(𝒮_m; 𝔽₂)` to the Sylow 2-subgroup is injective.
* `eq_zero_of_cohomologyTwoRes_iteratedWreath`, `eq_zero_of_cohomologyTwoRes_perm`: a class of the
  iterated wreath product `𝒮_m`, or of a symmetric group, whose restrictions to all elementary
  abelian 2-subgroups are zero is zero (Theorem 7.21).
* `eq_zero_of_cohomologyTwoRes_perm_two_pow`: Theorem 7.20 (1) for `p = 2`.
* `groupRes_normalizer`: the restriction to a subgroup `S` is invariant under the normalizer of `S`
  (Lemma 7.23, for the coefficients `𝔽₂`).

The reference is P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open CategoryTheory TauCeti

namespace TopComb.GroupCohomologyTwo

open Height WreathTower

variable {G K : Type} [Group G] [Group K]

/-- The group cohomology `Hⁿ(G; 𝔽₂)`. -/
abbrev cohomologyTwo (G : Type) [Group G] (n : ℕ) : ModuleCat.{0} F :=
  groupCohomology (Rep.trivial F G F) n

/-- The restriction `Hⁿ(G; 𝔽₂) → Hⁿ(K; 𝔽₂)` along a homomorphism `φ : K → G`. -/
abbrev cohomologyTwoRes (φ : K →* G) (n : ℕ) : cohomologyTwo G n ⟶ cohomologyTwo K n :=
  groupCohomology.map φ (A := Rep.trivial F G F) (B := Rep.trivial F K F)
    (𝟙 (Rep.trivial F K F)) n

/-- The isomorphism `Hⁿ(BG; 𝔽₂) ≅ Hⁿ(G; 𝔽₂)`. -/
def cohomologyTwoEquiv (G : Type) [Group G] (n : ℕ) :
    H (classifyingSpace G) n ≃ₗ[F] cohomologyTwo G n :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology F G F n).toLinearEquiv

/-- The isomorphisms `Hⁿ(BG; 𝔽₂) ≅ Hⁿ(G; 𝔽₂)` are natural. -/
theorem cohomologyTwoEquiv_groupRes (φ : K →* G) (n : ℕ) (x : H (classifyingSpace G) n) :
    cohomologyTwoEquiv K n (groupRes φ n x) =
      cohomologyTwoRes φ n (cohomologyTwoEquiv G n x) :=
  ConcreteCategory.congr_hom
    (φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality F F n) x

theorem cohomologyTwoRes_eq_zero_iff (φ : K →* G) (n : ℕ) (x : H (classifyingSpace G) n) :
    cohomologyTwoRes φ n (cohomologyTwoEquiv G n x) = 0 ↔ groupRes φ n x = 0 := by
  rw [← cohomologyTwoEquiv_groupRes]
  exact (cohomologyTwoEquiv K n).map_eq_zero_iff

theorem cohomologyTwoRes_injective {φ : K →* G} {n : ℕ} (h : Function.Injective (groupRes φ n)) :
    Function.Injective (cohomologyTwoRes φ n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := (cohomologyTwoEquiv G n).surjective x
  rw [h (((cohomologyTwoRes_eq_zero_iff φ n x).mp hx).trans (map_zero _).symm), map_zero]

/-- **Restriction to a Sylow 2-subgroup** of a finite group is injective in mod-2 cohomology. -/
theorem cohomologyTwoRes_sylow_injective [Finite G] (P : Sylow 2 G) (n : ℕ) :
    Function.Injective (cohomologyTwoRes P.toSubgroup.subtype n) :=
  cohomologyTwoRes_injective (groupRes_sylow_injective P n)

/-- **Theorem 4.1 of arXiv:2004.12350 for `d = ∞`**, for group cohomology: the restriction
`Hⁿ(Sym(2^m); 𝔽₂) → Hⁿ(𝒮_m; 𝔽₂)` to the iterated wreath product `𝒮_m` of `ℤ/2` is injective. -/
theorem cohomologyTwoRes_sylowHom_injective (m n : ℕ) :
    Function.Injective (cohomologyTwoRes (sylowHom m) n) :=
  cohomologyTwoRes_injective (groupRes_sylowHom_injective m n)

/-- If `G` is detected by its elementary abelian 2-subgroups, then a class of `Hⁿ(G; 𝔽₂)` with
trivial restrictions to these subgroups is zero. -/
theorem DetectedByElementaryAbelian.eq_zero_of_cohomologyTwoRes (hG : DetectedByElementaryAbelian G)
    {n : ℕ} {x : cohomologyTwo G n} (hx : ∀ A : Subgroup G, (∀ a ∈ A, a * a = 1) →
      cohomologyTwoRes A.subtype n x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (cohomologyTwoEquiv G n).surjective x
  rw [hG n x fun A hA ↦ (cohomologyTwoRes_eq_zero_iff _ n x).mp (hx A hA), map_zero]

/-- **Detection for the iterated wreath products**, for group cohomology: a class of `Hⁿ(𝒮_m; 𝔽₂)`
is zero if its restrictions to all elementary abelian 2-subgroups of `𝒮_m` are zero. -/
theorem eq_zero_of_cohomologyTwoRes_iteratedWreath {m n : ℕ}
    {x : cohomologyTwo (IteratedWreath m) n}
    (hx : ∀ A : Subgroup (IteratedWreath m), (∀ a ∈ A, a * a = 1) →
      cohomologyTwoRes A.subtype n x = 0) : x = 0 :=
  (detected_iteratedWreath m).eq_zero_of_cohomologyTwoRes hx

/-- **Detection for the symmetric groups**, for group cohomology: a class of `Hⁿ(Sym(α); 𝔽₂)` is
zero if its restrictions to all elementary abelian 2-subgroups are zero. This is Theorem 7.21 of
arXiv:2004.12350 for `p = 2`. -/
theorem eq_zero_of_cohomologyTwoRes_perm {α : Type} [Finite α] {n : ℕ}
    {x : cohomologyTwo (Equiv.Perm α) n}
    (hx : ∀ A : Subgroup (Equiv.Perm α), (∀ a ∈ A, a * a = 1) →
      cohomologyTwoRes A.subtype n x = 0) : x = 0 :=
  (detected_perm_of_finite α).eq_zero_of_cohomologyTwoRes hx

/-- **Detection on the regular subgroup and on two blocks**, for group cohomology: a class of
`Hⁿ(Sym(2^{m+1}); 𝔽₂)` that restricts to zero on the regular elementary abelian subgroup `E_{m+1}`
and on `Sym(2^m) × Sym(2^m)` is zero. This is Theorem 7.20 (1) of arXiv:2004.12350 for `p = 2`. -/
theorem eq_zero_of_cohomologyTwoRes_perm_two_pow {m n : ℕ}
    {x : cohomologyTwo (Equiv.Perm (Fin (2 ^ (m + 1)))) n}
    (h₁ : cohomologyTwoRes (regularHom (m + 1)) n x = 0)
    (h₂ : cohomologyTwoRes (permPair m) n x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := (cohomologyTwoEquiv _ n).surjective x
  rw [eq_zero_of_groupRes_perm_two_pow m ((cohomologyTwoRes_eq_zero_iff _ n x).mp h₁)
    ((cohomologyTwoRes_eq_zero_iff _ n x).mp h₂), map_zero]

/-! ### The action of the normalizer -/

/-- **The image of a restriction is invariant under the normalizer.** For a subgroup `S` of `G` and
an element `a` of the normalizer of `S`, the automorphism `s ↦ a s a⁻¹` of `S` fixes the
restrictions of the classes of `G`. This is Lemma 7.23 of arXiv:2004.12350, for the coefficients
`𝔽₂`. -/
theorem groupRes_normalizer (S : Subgroup G) (a : Subgroup.normalizer (S : Set G)) (n : ℕ)
    (x : H (classifyingSpace G) n) :
    groupRes (S.normalizerMonoidHom a : S →* S) n (groupRes S.subtype n x) =
      groupRes S.subtype n x := by
  rw [← groupRes_comp, groupRes_eq_of_conj (φ := S.subtype) (a : G) fun _ ↦ rfl]

end TopComb.GroupCohomologyTwo
