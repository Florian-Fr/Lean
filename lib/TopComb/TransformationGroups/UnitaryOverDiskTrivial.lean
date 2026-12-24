module

public import TopComb.TransformationGroups.PlumbingOneTangent
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.TransformationGroups.OrbitTypeSets

/-!
# `G`-spaces with one orbit type over a contractible space

A `G`-space `W` over a contractible space `R` with a single orbit type `G/H` is the product
`G/H × R`: by the covering homotopy theorem (Bredon, *Introduction to Compact Transformation
Groups*, Theorem II.7.4 (p. 98)) the pull-back of `W → W/G ≅ R` along a contraction of `R` is
trivial. The product is written as the pull-back `c*(G/H)` of the constant map `c : R → (G/H)/G`.

* `TopComb.productSpaceOver H R`: `G/H × R` as a `G`-space over `R` with orbit type `G/H`.
* `TopComb.SpaceOver.exists_section_of_contractibleSpace`: a section `R → W` through points with
  isotropy group exactly `H`.
* `TopComb.SpaceOver.equivalent_productSpaceOver`: `W ≈ G/H × R` over `R`, with the product
  structure `TopComb.productSpaceOverOf`.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G)

/-! ### The product `G/H × R` -/

/-- The point `(G/H)` of `(G/H)/G`, the orbit of the coset `H`. -/
def unitaryCosetPoint : orbitRel.Quotient G (G ⧸ H) :=
  Quotient.mk _ ((1 : G) : G ⧸ H)

variable (R : Type v) [TopologicalSpace R]

/-- **The product `G/H × R`**, as the pull-back of the constant map `R → (G/H)/G`. -/
abbrev ProductOver : Type _ :=
  Pullback (ContinuousMap.const R (unitaryCosetPoint H))

omit [TopologicalSpace G] in
theorem unitaryCosetPoint_eq (q : G ⧸ H) :
    unitaryCosetPoint H = Quotient.mk (orbitRel G (G ⧸ H)) q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    refine Quotient.sound (orbitRel_apply.2 ⟨g⁻¹, ?_⟩)
    change g⁻¹ • ((g : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]

variable {R} in
/-- The point `(q, r)` of `G/H × R`. -/
def ProductOver.mk (r : R) (q : G ⧸ H) : ProductOver H R :=
  Pullback.mk r q (unitaryCosetPoint_eq H q)

@[simp]
theorem ProductOver.fst_mk (r : R) (q : G ⧸ H) :
    Pullback.fst _ (ProductOver.mk H r q) = r :=
  rfl

@[simp]
theorem ProductOver.snd_mk (r : R) (q : G ⧸ H) :
    Pullback.snd _ (ProductOver.mk H r q) = q :=
  rfl

theorem ProductOver.mk_fst_snd (p : ProductOver H R) :
    ProductOver.mk H (Pullback.fst _ p) (Pullback.snd _ p) = p :=
  Pullback.ext rfl rfl

theorem ProductOver.smul_mk (g : G) (r : R) (q : G ⧸ H) :
    g • ProductOver.mk H r q = ProductOver.mk H r (g • q) :=
  rfl

theorem ProductOver.continuous_mk : Continuous fun p : R × (G ⧸ H) => ProductOver.mk H p.1 p.2 :=
  continuous_id.subtype_mk _

/-- **The product `G/H × R` as a `G`-space over `R`**, with orbit type `G/H` everywhere. -/
def productSpaceOver [IsTopologicalGroup G] :
    SpaceOver (fun _ : R => OrbitType.mk H) (ProductOver H R) :=
  ⟨Pullback.orbitHomeomorph _, fun q => by
    rw [Pullback.orbitStructure_eq, ContinuousMap.const_apply, unitaryCosetPoint, orbitStructure_mk,
      orbitTypeOf, MulAction.stabilizer_quotient]⟩

@[simp]
theorem productSpaceOver_proj [IsTopologicalGroup G] (p : ProductOver H R) :
    (productSpaceOver H R).proj p = Pullback.fst _ p :=
  rfl

variable {H R} in
/-- `G/H × R` as a `G`-space over `R`, for an orbit structure `τ` with `τ ≡ G/H`. -/
def productSpaceOverOf [IsTopologicalGroup G] {τ : R → OrbitType G}
    (hτ : ∀ r, τ r = OrbitType.mk H) : SpaceOver τ (ProductOver H R) :=
  ⟨(productSpaceOver H R).homeo, fun q => by
    rw [hτ, ← (productSpaceOver H R).orbitStructure_homeo]⟩

@[simp]
theorem productSpaceOverOf_proj [IsTopologicalGroup G] {τ : R → OrbitType G}
    (hτ : ∀ r, τ r = OrbitType.mk H) (p : ProductOver H R) :
    (productSpaceOverOf hτ).proj p = Pullback.fst _ p :=
  rfl

theorem stabilizer_productOver_mk (r : R) :
    stabilizer G (ProductOver.mk H r ((1 : G) : G ⧸ H)) = H := by
  rw [Pullback.stabilizer_eq, ProductOver.snd_mk, MulAction.stabilizer_quotient]

/-! ### Sections over a contractible space -/

variable {H R}

/-- In a `G`-space with one orbit type `G/H`, `G` compact, some point of each orbit has isotropy
group exactly `H`. -/
theorem exists_smul_stabilizer_eq [IsTopologicalGroup G] [CompactSpace G] {W : Type w}
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
    (hW : ∀ w : W, orbitTypeOf G w = OrbitType.mk H) (w : W) :
    ∃ g : G, stabilizer G (g • w) = H := by
  have hX : ∀ x : W, IsOrbitOfType (orbit G x) H := fun x =>
    orbitTypeOf_eq_mk_iff_isOrbitOfType.1 (hW x)
  obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hX w
  exact ⟨g, stabilizer_eq_of_mem_fixedSubMulAction hX hg⟩

namespace SpaceOver

variable [IsTopologicalGroup G] [CompactSpace G] {W : Type w} [TopologicalSpace W]
  [MulAction G W] [ContinuousSMul G W] [T2Space W] {τ : R → OrbitType G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G W]
  [T2Space W] in
theorem orbitTypeOf_eq_of_forall (s : SpaceOver τ W) (hτ : ∀ r, τ r = OrbitType.mk H) (w : W) :
    orbitTypeOf G w = OrbitType.mk H := by
  rw [s.orbitTypeOf_eq, hτ]

/-- **Sections over a contractible space.** Let `G` be a compact Lie group and `W` a Hausdorff
`G`-space over a contractible Hausdorff hereditarily paracompact space `R`, with orbit type `G/H`
everywhere. Then there is a section `R → W` of the projection through points with isotropy group
exactly `H`. The proof applies the covering homotopy theorem (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.7.4 (p. 98)) to a contraction of `R`. -/
theorem exists_section_of_contractibleSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    [T2Space R] [ContractibleSpace R] (hR : HereditarilyParacompact R) (s : SpaceOver τ W)
    (hτ : ∀ r, τ r = OrbitType.mk H) :
    ∃ σ : C(R, W), ∀ r, s.proj (σ r) = r ∧ stabilizer G (σ r) = H := by
  let h₀ : C(R, orbitRel.Quotient G W) := ⟨s.homeo.symm, s.homeo.symm.continuous⟩
  obtain ⟨θ, hθ⟩ := Pullback.exists_equivariantHomeomorph_lift (h := h₀) s.homeo
    (EquivariantMap.id G W) (fun w => s.homeo.symm_apply_apply _) (fun _ => le_rfl)
  obtain ⟨y, hy⟩ := (id_nullhomotopic R).comp_right h₀
  rw [ContinuousMap.comp_id] at hy
  let F := hy.some
  have hF : ∀ t r, orbitStructure G (F (t, r)) = OrbitType.mk H := fun t r => by
    rw [← s.orbitStructure_homeo, hτ]
  obtain ⟨Θ, hΘ⟩ := exists_equivariantHomeomorph_pullback_of_homotopy hG hR
    (fun _ => OrbitType.mk H) F hF
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨g, hg⟩ := exists_smul_stabilizer_eq (s.orbitTypeOf_eq_of_forall hτ) w
  have hw : ∀ r, ContinuousMap.const R (Quotient.mk (orbitRel G W) w) r =
      Quotient.mk (orbitRel G W) (g • w) := fun _ => (quotient_mk_orbitRel_smul g w).symm
  let m : C(R, Pullback (ContinuousMap.const R (Quotient.mk (orbitRel G W) w))) :=
    ⟨fun r => Pullback.mk r (g • w) (hw r), (continuous_id.prodMk continuous_const).subtype_mk _⟩
  refine ⟨⟨fun r => θ.symm (Θ.symm (m r)), θ.symm.continuous.comp
    (Θ.symm.continuous.comp m.continuous)⟩, fun r => ⟨?_, ?_⟩⟩
  · change s.proj (θ.symm (Θ.symm (m r))) = r
    have h1 := (hθ (θ.symm (Θ.symm (m r)))).1
    rw [EquivariantHomeomorph.apply_symm_apply] at h1
    have h2 := hΘ (Θ.symm (m r))
    rw [EquivariantHomeomorph.apply_symm_apply] at h2
    change s.homeo (Quotient.mk _ _) = r
    rw [← h1, ← h2]
    rfl
  · change stabilizer G (θ.symm (Θ.symm (m r))) = H
    rw [stabilizer_equivariantHomeomorph, stabilizer_equivariantHomeomorph, Pullback.stabilizer_eq]
    exact hg

/-- **A `G`-space with one orbit type over a contractible space is a product.** Let `G` be a
compact Lie group, `H` a closed subgroup and `W` a Hausdorff `G`-space over a contractible
Hausdorff hereditarily paracompact space `R`, with orbit type `G/H` everywhere. Then `W ≈ G/H × R`
over `R` (Bredon, *Introduction to Compact Transformation Groups*, Theorem II.7.4 (p. 98), for a
contraction of `R`). -/
theorem equivalent_productSpaceOver (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) [T2Space R] [ContractibleSpace R] (hR : HereditarilyParacompact R)
    (s : SpaceOver τ W) (hτ : ∀ r, τ r = OrbitType.mk H) :
    s.Equivalent (productSpaceOverOf hτ) := by
  have : IsClosed (H : Set G) := hH
  have := hG.t2Space
  obtain ⟨σ, hσ⟩ := s.exists_section_of_contractibleSpace hG hR hτ
  have hfix : ∀ r, σ r ∈ fixedSubMulAction H W := fun r h hh => by
    rw [← (hσ r).2] at hh
    exact hh
  let f : EquivariantMap G (ProductOver H R) W :=
    ⟨⟨fun p => cosetSMul (Pullback.snd _ p) ⟨σ (Pullback.fst _ p), hfix _⟩,
      continuous_cosetSMul.comp ((Pullback.snd _).continuous.prodMk
        ((σ.continuous.comp (Pullback.fst _).continuous).subtype_mk _))⟩,
      fun g p => cosetSMul_smul g _ _⟩
  refine (SpaceOver.equivalent_of_map (productSpaceOverOf hτ) s f fun p => ?_).symm
  change s.proj (cosetSMul (Pullback.snd _ p) _) = Pullback.fst _ p
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Pullback.snd _ p)
  rw [← hg, cosetSMul_mk, s.proj_smul]
  exact (hσ _).1

end SpaceOver

end TopComb
