module

public import TopComb.Index.OrbitDegreeCompact.WeylCoefficient

/-!
# Reduction to a finite group for commutative compact Lie groups

Let `T` be a subgroup of a group `G`. A normal model for a subgroup `K` between `T` and the
normalizer of `T` restricts to the points and the vectors which are fixed by `T`. The result is a
normal model for the group `K / T`, which acts on `M^T` and on `V^T`, with the same coefficients. If
`G` is commutative, the subgroups of the Weyl group of `T` are the quotients `K / T` of the
subgroups `K ⊇ T`. This reduces statements on the subgroups of maximal rank of a commutative compact
Lie group to finite groups. It is used for Corollary 3.10 of Kushkuley and Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps* (p. 53).

* `TopComb.OrbitDegreeCompact.exists_restrict_model`: the restriction of a normal model to `M^T`;
* `TopComb.OrbitDegreeCompact.weylHom`: the homomorphism of a commutative group onto the Weyl group
  of `T`;
* `TopComb.OrbitDegreeCompact.weylRow_normalizerConcordant_of_commGroup`: concordant orientations.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopologicalSpace

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

section Restriction

variable {G : Type*} [Group G] {M V S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {T K : Subgroup G}
  [ContinuousConstSMul (NormalizerQuotient T) (fixedSubMulAction T M)]

/-- **The restriction of a normal model to `M^T`.** Let `K` be the preimage in the normalizer of `T`
of a subgroup `L` of the Weyl group of `T`. A normal model `D` for `K` gives a normal model `D'` for
`L`, for the action of the Weyl group on `M^T` and on `V^T`. For the subgroups `L'` of the Weyl
group with the preimage `J`, the coefficient of `D'` in the row of `L'` is the coefficient of `D` in
the row of `J`. -/
theorem exists_restrict_model {L : Subgroup (NormalizerQuotient T)}
    (hK : ∀ g, g ∈ K ↔ g ∈ weylPreimage T L) {a : M} {τ : LinearTube M S K a}
    (D : NormalModel τ ρ) :
    ∃ (a' : fixedSubMulAction T M) (χ : LinearTube (fixedSubMulAction T M) (τ.fixAt T 1) L a')
      (D' : NormalModel χ (weylIsometry T ρ)),
      ∀ (J : Subgroup G) (L' : Subgroup (NormalizerQuotient T))
        (hJ : ∀ g, g ∈ J ↔ g ∈ weylPreimage T L') (r : FixedRow ρ M J)
        (hg : ∀ h ∈ J, (1 : G)⁻¹ * h * 1 ∈ K)
        (hγ : ∀ γ ∈ L', (1 : NormalizerQuotient T)⁻¹ * γ * 1 ∈ L),
        (weylRow r hJ).coeff D' hγ = r.coeff D hg := by
  have hTK : T ≤ K := fun g hg => (hK g).mpr (le_weylPreimage T L hg)
  have hLK (n : Subgroup.normalizer (T : Set G)) :
      ((n : NormalizerQuotient T) ∈ L) ↔ (n : G) ∈ K := by
    rw [hK, SubgroupSpace.mem_weylPreimage_iff]
    exact ⟨fun h => ⟨n.2, h⟩, fun ⟨_, h⟩ => h⟩
  have hg₀ : ∀ h ∈ T, (1 : G)⁻¹ * h * 1 ∈ K := fun h hh => by simpa using hTK hh
  have haT : a ∈ fixedSubMulAction T M := fun h hh => τ.center_mem h (hTK hh)
  -- the restriction of the chart
  have hmem (t : S) : t ∈ τ.fixAt T 1 ↔ ∀ h ∈ T, h • τ.e t = τ.e t := by
    rw [← τ.smul_e_mem_iff hg₀ t, one_smul]
  let e₂ : τ.fixAt T 1 → fixedSubMulAction T M := fun t => ⟨τ.e t, (hmem t).mp t.2⟩
  have he₂ : IsOpenEmbedding e₂ := by
    convert τ.isOpenEmbedding_fixAt hg₀ using 2 with t
    exact Subtype.ext (one_smul G _).symm
  let χ : LinearTube (fixedSubMulAction T M) (τ.fixAt T 1) L ⟨a, haT⟩ :=
    linearTubeOfEmbedding ⟨e₂, he₂.continuous⟩ he₂ (Subtype.ext τ.apply_zero) fun γ => by
      obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective γ.1
      have hnK : (n : G) ∈ K := (hLK n).mp (hn ▸ γ.2)
      have hp (t : S) : t ∈ τ.fixAt T 1 ↔ τ.rep ⟨n, hnK⟩ t ∈ τ.fixAt T 1 := by
        rw [hmem, hmem, τ.apply_smul]
        change τ.e t ∈ fixedSubMulAction T M ↔ (n : G) • τ.e t ∈ fixedSubMulAction T M
        have hn' := Subgroup.mem_normalizer_iff.mp n.2
        constructor
        · intro h k hk
          have h₂ := h ((n : G)⁻¹ * k * n) ((hn' _).mpr (by simpa [mul_assoc] using hk))
          rw [mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul] at h₂
          exact h₂
        · intro h k hk
          have h₂ := h (n * k * (n : G)⁻¹) ((hn' _).mp hk)
          rw [smul_smul, inv_mul_cancel_right, mul_smul] at h₂
          exact smul_left_cancel _ h₂
      refine ⟨isoSub (τ.rep ⟨n, hnK⟩).toLinearIsometry _ _ hp
        fun b _ => (τ.rep ⟨n, hnK⟩).surjective b, fun t => Subtype.ext ?_⟩
      rw [← hn]
      exact τ.apply_smul ⟨n, hnK⟩ t
  have hfix (t : τ.fixAt T 1) : t ∈ χ.fix ↔ (t : S) ∈ τ.fix := by
    rw [mem_fix_iff_smul, mem_fix_iff_smul]
    constructor
    · intro h k hk
      obtain ⟨hn, hL⟩ := SubgroupSpace.mem_weylPreimage_iff.mp ((hK k).mp hk)
      exact congrArg Subtype.val (h _ hL)
    · intro h γ hγ
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective γ
      exact Subtype.ext (h n ((hLK n).mp hγ))
  let C : ChartRestriction τ ρ χ (weylIsometry T ρ) :=
    { j := Subtype.val
      i := (τ.fixAt T 1).subtypeₗᵢ
      l := (fixedVec ρ T).subtypeₗᵢ
      j_e := fun t => rfl
      exists_mem := fun γ hγ => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective γ
        exact ⟨n, (hLK n).mp hγ, fun _ => rfl, fun _ => rfl⟩
      mem_fix := hfix
      exists_fix := fun t ht => ⟨⟨t, (hmem t).mpr fun h hh =>
        (mem_fix_iff_smul τ).mp ht h (hTK hh)⟩, rfl⟩
      mem_fixedVec := fun v =>
        ⟨fun hv => (weylVec ρ hK ⟨v, hv⟩).2, fun hv => ((weylVec ρ hK).symm ⟨v, hv⟩).2⟩
      exists_fixedVec := fun v hv => ⟨⟨v, fun h hh => hv h (hTK hh)⟩, rfl⟩ }
  have hc (t : τ.fixAt T 1) : ∃ v, C.l v = D.c (C.i t) := by
    refine ⟨⟨D.c t, fun h hh => ?_⟩, rfl⟩
    rw [← D.c_smul ⟨h, hTK hh⟩]
    congr 1
    apply τ.isOpenEmbedding.injective
    rw [τ.apply_smul]
    exact (hmem t).mp t.2 h hh
  refine ⟨_, χ, C.model D hc, fun J L' hJ r hg hγ => ?_⟩
  refine C.coeff_model D hc r (weylFix M hJ) (weylVec ρ hJ) (fun _ => rfl) (fun _ => rfl) hg hγ
    (fun t => ?_) fun t ht => ⟨⟨t, (hmem t).mpr fun h hh => ?_⟩, rfl⟩
  · rw [← χ.smul_e_mem_iff hγ, ← τ.smul_e_mem_iff hg, one_smul, one_smul]
    exact ⟨fun h => (weylFix M hJ ⟨χ.e t, h⟩).2, fun h => ((weylFix M hJ).symm ⟨τ.e t, h⟩).2⟩
  · have h₁ := (τ.smul_e_mem_iff hg t).mpr ht h ((hJ h).mpr (le_weylPreimage T L' hh))
    rwa [one_smul] at h₁

end Restriction

section Commutative

variable {A : Type*} [CommGroup A] (T : Subgroup A)

theorem mem_normalizer_of_commGroup (g : A) : g ∈ Subgroup.normalizer (T : Set A) := by
  rw [Subgroup.normalizer_eq_top]
  exact Subgroup.mem_top g

/-- The homomorphism of a commutative group `A` onto the Weyl group `A / T` of the subgroup `T`. -/
def weylHom : A →* NormalizerQuotient T :=
  (QuotientGroup.mk' _).comp
    ((MonoidHom.id A).codRestrict (Subgroup.normalizer (T : Set A)) (mem_normalizer_of_commGroup T))

theorem weylHom_surjective : Function.Surjective (weylHom T) := fun γ => by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective γ
  exact ⟨n, rfl⟩

/-- The preimage of a subgroup of the Weyl group of a subgroup of a commutative group. -/
theorem weylPreimage_eq_comap (L : Subgroup (NormalizerQuotient T)) :
    weylPreimage T L = L.comap (weylHom T) := by
  ext g
  rw [SubgroupSpace.mem_weylPreimage_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_normalizer_of_commGroup T g, h⟩⟩

theorem weylHom_eq_one_iff {g : A} : weylHom T g = 1 ↔ g ∈ T :=
  (QuotientGroup.eq_one_iff (N := T.subgroupOf _) _).trans Iff.rfl

/-- A subgroup which contains `T` is the preimage of its image in the Weyl group. -/
theorem comap_map_weylHom {K : Subgroup A} (h : T ≤ K) :
    (K.map (weylHom T)).comap (weylHom T) = K := by
  rw [Subgroup.comap_map_eq]
  exact sup_eq_left.mpr fun g hg => h ((weylHom_eq_one_iff T).mp hg)

variable {T} {M : Type} [TopologicalSpace M] [MulAction A M]

omit [TopologicalSpace M] in
/-- The isotropy groups of the action of the Weyl group on `M^T`. -/
theorem comap_weylHom_stabilizer (x : fixedSubMulAction T M) :
    (stabilizer (NormalizerQuotient T) x).comap (weylHom T) = stabilizer A (x : M) :=
  Subgroup.ext fun _ => Subtype.ext_iff

variable [T2Space M] [CompactSpace M] [ContinuousConstSMul A M]
  [ContinuousConstSMul (NormalizerQuotient T) (fixedSubMulAction T M)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : A →* (V ≃ₗᵢ[ℝ] V)}

omit [FiniteDimensional ℝ V] in
/-- For a commutative group the orientations for the action of the Weyl group of `T` are concordant
if the given orientations are concordant. -/
theorem weylRow_normalizerConcordant_of_commGroup {K : Subgroup A}
    {L : Subgroup (NormalizerQuotient T)} (r : FixedRow ρ M K) (hr : r.NormalizerConcordant)
    (hK : ∀ g, g ∈ K ↔ g ∈ weylPreimage T L) : (weylRow r hK).NormalizerConcordant := by
  refine rowTransfer_normalizerConcordant r hr _ _ fun γ hγ => ?_
  induction γ using QuotientGroup.induction_on with | H n =>
  exact ⟨n, fun x => by rw [mul_comm (n : A) x, mul_inv_cancel_right], fun x => rfl, fun v => rfl⟩

end Commutative

end TopComb.OrbitDegreeCompact
