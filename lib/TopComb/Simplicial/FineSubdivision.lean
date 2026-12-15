module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import TopComb.Combinatorics.Pseudomanifold.KKM
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

@[expose] public section

/-!
# Fine equivariant subdivisions

For a simplicial `G`-action on `K` with faces of at most `D` vertices, iterated barycentric
subdivision gives equivariant subdivisions `L` of `K` whose closed simplices are arbitrarily
small in the barycentric coordinates of `K` (`hasFineSubdivision`). A subdivision is recorded by
an equivariant homeomorphism `|L| ≃ₜ |K|` that is the restriction of a linear map `Λ` of
coordinate vectors; `Λ` sends the vertices of every face of `L` to points whose coordinates
differ by at most `r`. One barycentric subdivision multiplies `r` by `1 − 1/D`: the
barycenters of nested faces `F ⊆ F'` are at most `(1 − 1/D) r` apart
(`TopComb.Pseudomanifold.norm_bary_sub_bary_le` for `E = ℝ`).

Other fine subdivisions in lib, for other encodings and without a group action:
`TopComb.Pseudomanifold.exists_isFineSubdivision` (chain subdivisions of pseudomanifolds,
`Combinatorics/Pseudomanifold/KKM.lean`), and `TopComb.FairDivision.exists_subdivision_mesh_le`
and `TopComb.FairDivision.exists_fine_triangulation` (geometric complexes,
`FairDivision/FineTriangulation.lean`).

Barycenters of two faces of one closed simplex differ by at most the oscillation of a coordinate
on it (`abs_bary_sub_bary_le`). Closed sets with empty intersection in a compact space embedded
in `ℝⱽ` are separated by some `δ > 0` in some coordinate (`exists_sep_of_embedding`), in
particular in a finite realization (`exists_sep`), uniformly for finitely many families
(`exists_pos_forall_of_antitone`).
-/

noncomputable section

open Finset AbstractSimplicialComplex TauCeti TauCeti.SetLike

namespace TopComb.FineSubdivision

universe u

/-- Barycenters in coordinates. -/
theorem faceBarycenter_apply_eq_bary {V W : Type*} (L : AbstractSimplicialComplex W) (F : Face L)
    (Λ : (W →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ)) (v : V) :
    Λ (L.faceBarycenter F) v = Pseudomanifold.bary (fun a => Λ (Finsupp.single a 1) v) F.1 := by
  classical
  have hbary : L.faceBarycenter F = ∑ a ∈ F.1, (F.1.card : ℝ)⁻¹ • Finsupp.single a 1 := by
    ext w
    rw [faceBarycenter_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sum_ite_eq']
  rw [hbary, map_sum, Finsupp.finsetSum_apply, Pseudomanifold.bary, smul_eq_mul, mul_sum]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

variable (G : Type*) [Group G]

/-- An equivariant subdivision of `K` with faces of at most `D` vertices whose closed simplices
have coordinate oscillation at most `r`: a complex `L` with a simplicial `G`-action, an
equivariant homeomorphism `h : |L| ≃ₜ |K|` given by a linear map `Λ` of coordinate vectors, and
`|Λ(a)_v − Λ(b)_v| ≤ r` for the vertices `a, b` of every face of `L` and every vertex `v` of
`K`. -/
def HasFineSubdivision {V : Type u} [MulAction G V] (K : AbstractSimplicialComplex V)
    [K.IsSimplicialAction G] (D : ℕ) (r : ℝ) : Prop :=
  ∃ (W : Type u) (L : AbstractSimplicialComplex W) (_ : MulAction G W)
    (_ : L.IsSimplicialAction G) (Λ : (W →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ))
    (h : L.Realization ≃ₜ K.Realization),
    (∀ x, (h x).1 = Λ x.1) ∧
    (let _ := L.realizationMulAction G
     let _ := K.realizationMulAction G
     ∀ (g : G) x, h (g • x) = g • h x) ∧
    (∀ σ ∈ L, σ.card ≤ D) ∧
    ∀ σ ∈ L, ∀ a ∈ σ, ∀ b ∈ σ, ∀ v,
      |Λ (Finsupp.single a 1) v - Λ (Finsupp.single b 1) v| ≤ r

variable {G}
variable {V : Type u} [MulAction G V] {K : AbstractSimplicialComplex V} [K.IsSimplicialAction G]

theorem HasFineSubdivision.mono {D : ℕ} {r r' : ℝ} (h : HasFineSubdivision G K D r)
    (hr : r ≤ r') : HasFineSubdivision G K D r' := by
  obtain ⟨W, L, i₁, i₂, Λ, e, he, heq, hD, hmesh⟩ := h
  exact ⟨W, L, i₁, i₂, Λ, e, he, heq, hD, fun σ hσ a ha b hb v => (hmesh σ hσ a ha b hb v).trans hr⟩

theorem hasFineSubdivision_zero {D : ℕ} (hD : ∀ σ ∈ K, σ.card ≤ D) :
    HasFineSubdivision G K D 1 := by
  classical
  refine ⟨V, K, inferInstance, inferInstance, LinearMap.id, Homeomorph.refl _, fun x => rfl,
    fun g x => rfl, hD, fun σ _ a _ b _ v => ?_⟩
  simp only [LinearMap.id_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem hasFineSubdivision_succ {D : ℕ} {r : ℝ} (h : HasFineSubdivision G K D r) :
    HasFineSubdivision G K D ((1 - (D : ℝ)⁻¹) * r) := by
  classical
  obtain ⟨W, L, i₁, i₂, Λ, e, he, heq, hD, hmesh⟩ := h
  let _ := L.faceMulAction G
  have _ := IsSimplicialAction.barycentricSubdivision (K := L) (G := G)
  refine ⟨Face L, L.barycentricSubdivision, inferInstance, inferInstance,
    Λ ∘ₗ L.barycentricSubdivisionLinearMap,
    (L.barycentricSubdivisionRealizationHomeomorph).trans e, fun x => ?_, ?_, fun ρ hρ =>
      PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision hD hρ, ?_⟩
  · rw [Homeomorph.trans_apply, he, barycentricSubdivisionRealizationHomeomorph_apply,
      barycentricSubdivisionRealizationMap_val, LinearMap.comp_apply]
  · intro _ _ g x
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply,
      L.barycentricSubdivisionRealizationHomeomorph_smul g x]
    exact heq g _
  · intro ρ hρ F hF F' hF' v
    have hr0 : ∀ (F G' : Face L), F.1 ⊆ G'.1 →
        |Λ (L.faceBarycenter F) v - Λ (L.faceBarycenter G') v| ≤ (1 - (D : ℝ)⁻¹) * r := by
      intro F G' hsub
      rw [faceBarycenter_apply_eq_bary, faceBarycenter_apply_eq_bary, ← Real.norm_eq_abs]
      exact Pseudomanifold.norm_bary_sub_bary_le hsub (L.isRelLowerSet_faces.prop_of_mem F.2)
        (fun a ha b hb => by rw [Real.norm_eq_abs]; exact hmesh G'.1 G'.2 a ha b hb v)
        (hD G'.1 G'.2)
    simp only [LinearMap.comp_apply, barycentricSubdivisionLinearMap_single]
    rcases PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision hρ hF hF'
      with hs | hs
    · exact hr0 F F' hs
    · rw [abs_sub_comm]
      exact hr0 F' F hs

/-- **Fine equivariant subdivisions**: iterated barycentric subdivision. -/
theorem hasFineSubdivision {D : ℕ} (hD0 : 0 < D) (hD : ∀ σ ∈ K, σ.card ≤ D) {ε : ℝ}
    (hε : 0 < ε) : HasFineSubdivision G K D ε := by
  have hiter : ∀ m : ℕ, HasFineSubdivision G K D ((1 - (D : ℝ)⁻¹) ^ m) := by
    intro m
    induction m with
    | zero => simpa using hasFineSubdivision_zero hD
    | succ m ih => simpa [pow_succ, mul_comm] using hasFineSubdivision_succ ih
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  have h0 : 0 ≤ 1 - (D : ℝ)⁻¹ := by linarith [inv_le_one_of_one_le₀ hDr]
  have h1 : 1 - (D : ℝ)⁻¹ < 1 := by linarith [inv_pos.mpr (zero_lt_one.trans_le hDr)]
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε h1
  exact (hiter m).mono hm.le

/-- Barycenters of two nonempty subsets of `G` differ by at most the oscillation of `f` on `G`. -/
theorem abs_bary_sub_bary_le {W : Type*} (f : W → ℝ) {F F' G : Finset W} (hF : F.Nonempty)
    (hF' : F'.Nonempty) (hFG : F ⊆ G) (hF'G : F' ⊆ G) {r : ℝ}
    (hr : ∀ a ∈ G, ∀ b ∈ G, |f a - f b| ≤ r) :
    |Pseudomanifold.bary f F - Pseudomanifold.bary f F'| ≤ r := by
  have hG : G.Nonempty := hF.mono hFG
  obtain ⟨a₀, ha₀, hmax⟩ := exists_max_image G f hG
  obtain ⟨b₀, hb₀, hmin⟩ := exists_min_image G f hG
  have hmem : ∀ H ⊆ G, H.Nonempty → Pseudomanifold.bary f H ∈ Set.Icc (f b₀) (f a₀) :=
    fun H hH hne => Pseudomanifold.bary_mem_convex hne (convex_Icc _ _) fun a ha =>
      ⟨hmin a (hH ha), hmax a (hH ha)⟩
  have h1 := hmem F hFG hF
  have h2 := hmem F' hF'G hF'
  have h5 := (abs_le.mp (hr a₀ ha₀ b₀ hb₀)).2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Closed sets with empty intersection in a compact space embedded in `ℝⱽ` are separated: points
of them have some coordinate difference at least `δ`. -/
theorem exists_sep_of_embedding {X V τ : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype V] [Fintype τ] [Nonempty τ] (ι : X → V → ℝ) (hιc : Continuous ι)
    (hιi : Function.Injective ι) (C : τ → Set X) (hC : ∀ t, IsClosed (C t))
    (hempty : ⋂ t, C t = ∅) :
    ∃ δ > 0, ∀ y : τ → X, (∀ t, y t ∈ C t) → ¬ ∀ t t' v, |ι (y t) v - ι (y t') v| < δ := by
  by_cases hne : ∀ t, (C t).Nonempty
  swap
  · push Not at hne
    obtain ⟨t, ht⟩ := hne
    exact ⟨1, one_pos, fun y hy => absurd (hy t) (by rw [ht]; exact id)⟩
  by_cases hX : Nonempty X
  swap
  · obtain ⟨t⟩ := (inferInstance : Nonempty τ)
    exact ⟨1, one_pos, fun y _ => (hX ⟨y t⟩).elim⟩
  have hcl : ∀ t, IsClosed (ι '' C t) := fun t =>
    ((hC t).isCompact.image hιc).isClosed
  let Φ : X → ℝ := fun x =>
    univ.sup' univ_nonempty fun t => Metric.infDist (ι x) (ι '' C t)
  have hΦc : Continuous Φ :=
    Continuous.finset_sup'_apply _ fun t _ => (Metric.continuous_infDist_pt _).comp hιc
  have hΦpos : ∀ x, 0 < Φ x := by
    intro x
    have hx : x ∉ ⋂ t, C t := by rw [hempty]; exact id
    obtain ⟨t, ht⟩ := not_forall.mp fun h => hx (Set.mem_iInter.mpr h)
    rw [Finset.lt_sup'_iff]
    refine ⟨t, mem_univ t, ?_⟩
    rw [← (hcl t).notMem_iff_infDist_pos ((hne t).image ι)]
    rintro ⟨x', hx', hxx'⟩
    exact ht (hιi hxx' ▸ hx')
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hΦc.continuousOn
  obtain ⟨δ, hδ, hδΦ⟩ : ∃ δ > 0, ∀ x, δ ≤ Φ x :=
    ⟨Φ x₀, hΦpos x₀, fun x => hx₀ (Set.mem_univ x)⟩
  refine ⟨δ, hδ, fun y hy hsmall => ?_⟩
  obtain ⟨t₀⟩ := (inferInstance : Nonempty τ)
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    fun t => Metric.infDist (ι (y t₀)) (ι '' C t)
  have h1 : δ ≤ Metric.infDist (ι (y t₀)) (ι '' C t) := (hδΦ (y t₀)).trans ht.le
  have h2 : Metric.infDist (ι (y t₀)) (ι '' C t) ≤ dist (ι (y t₀)) (ι (y t)) :=
    Metric.infDist_le_dist_of_mem ⟨y t, hy t, rfl⟩
  have h3 : dist (ι (y t₀)) (ι (y t)) < δ :=
    (dist_pi_lt_iff hδ).mpr fun v => by
      rw [Real.dist_eq]
      exact hsmall t₀ t v
  linarith

/-- Closed sets with empty intersection in a finite realization are separated: points of them
have some coordinate difference at least `δ` (`exists_sep_of_embedding` for the coordinates). -/
theorem exists_sep {V : Type*} {K : AbstractSimplicialComplex V} [Finite V] {τ : Type*}
    [Fintype τ] [Nonempty τ] (C : τ → Set K.Realization) (hC : ∀ t, IsClosed (C t))
    (hempty : ⋂ t, C t = ∅) :
    ∃ δ > 0, ∀ y : τ → K.Realization, (∀ t, y t ∈ C t) →
      ¬ ∀ t t' v, |(y t).1 v - (y t').1 v| < δ := by
  have : Fintype V := Fintype.ofFinite V
  have : CompactSpace K.Realization :=
    (compactSpace_realization_iff_finite K).mpr inferInstance
  exact exists_sep_of_embedding (fun x v => x.1 v)
    (K.isClosedEmbedding_realization_coe (Set.toFinite _)).continuous
    (fun x y hxy => Subtype.ext (Finsupp.ext fun v => congrFun hxy v)) C hC hempty

/-- A uniform scale for finitely many antitone conditions: if each `P · a` holds for some `δ > 0`
and for every smaller `δ'`, then one `δ > 0` works for all `a`. -/
theorem exists_pos_forall_of_antitone {α : Type*} [Finite α] (P : ℝ → α → Prop)
    (hP : ∀ a δ δ', δ' ≤ δ → P δ a → P δ' a) (h : ∀ a, ∃ δ > 0, P δ a) :
    ∃ δ > 0, ∀ a, P δ a := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
  have : Fintype α := Fintype.ofFinite α
  choose δ hδ hPδ using h
  refine ⟨univ.inf' univ_nonempty δ, (Finset.lt_inf'_iff _).mpr fun a _ => hδ a,
    fun a => hP a _ _ (Finset.inf'_le _ (mem_univ a)) (hPδ a)⟩

end TopComb.FineSubdivision
