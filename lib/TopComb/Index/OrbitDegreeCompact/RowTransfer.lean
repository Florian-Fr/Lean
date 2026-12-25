module

public import TopComb.Index.OrbitDegree.Concordance

/-!
# Transfer of the degree data between two actions

The degree of an equivariant map on the points fixed by a subgroup depends only on the map between
the fixed sets. A homeomorphism of the fixed sets of two actions and a linear isometry of the fixed
vectors carry the orientations from one action to the other, and corresponding maps have the same
degree.

* `TopComb.OrbitDegreeCompact.degree_conj_homeomorph`: degrees and homeomorphisms which are
  compatible with the orientations;
* `TopComb.OrbitDegreeCompact.rowTransfer`: the transferred data;
* `TopComb.OrbitDegreeCompact.rowTransfer_deg`: the equality of the degrees;
* `TopComb.OrbitDegreeCompact.rowTransfer_normalizerConcordant`: compatibility with the actions of
  the normalizers.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

section Degree

variable {M M' N N' E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace M'] [T2Space M'] [TopologicalSpace N] [T2Space N]
  [ConnectedSpace N] [TopologicalSpace N'] [T2Space N']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [ChartedSpace E M'] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F N] [ChartedSpace F N'] {n : ℕ}

omit [CompactSpace M] in
/-- A homeomorphism has degree one for an orientation and its pullback. -/
theorem degree_comap_homeomorph [ConnectedSpace M] (o : HomologicalOrientation M E n)
    (hE : finrank ℝ E = n) (h : M' ≃ₜ M) :
    (o.comap h.isOpenEmbedding).degree o hE (h : C(M', M)) = 1 := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := M)
  rw [← (o.comap h.isOpenEmbedding).localDegree_eq_degree o hE hE (f := (h : C(M', M)))
    h.isProperMap x]
  have h₁ := o.localDegree_comap_comp o hE hE (j := (h : C(M', M))) h.isOpenEmbedding
    (ContinuousMap.id M) (y := x) fun y _ => h.surjective y
  rw [ContinuousMap.id_comp] at h₁
  rw [h₁, o.localDegree_eq_degree o hE hE (f := ContinuousMap.id M) isProperMap_id,
    o.degree_id]

/-- The degree of a map does not change under homeomorphisms of the source and of the target if the
orientations are pulled back. -/
theorem degree_conj_homeomorph [ConnectedSpace M] (o : HomologicalOrientation M E n)
    (oN : HomologicalOrientation N F n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n) (h : M' ≃ₜ M)
    (s : N' ≃ₜ N) (φ : C(M, N)) :
    (o.comap h.isOpenEmbedding).degree (oN.comap s.isOpenEmbedding) hE
      ((s.symm : C(N, N')).comp (φ.comp (h : C(M', M)))) = o.degree oN hE φ := by
  have : ConnectedSpace N' := s.symm.surjective.connectedSpace s.symm.continuous
  have h₁ := oN.degree_comp (oN.comap s.isOpenEmbedding) oN hF hF hF
    (g := (s : C(N', N))) (f := (s.symm : C(N, N'))) s.isProperMap s.symm.isProperMap
  have h₂ : (s : C(N', N)).comp (s.symm : C(N, N')) = ContinuousMap.id N := by
    ext1 x
    exact s.apply_symm_apply x
  rw [h₂, oN.degree_id, degree_comap_homeomorph oN hF s, one_mul] at h₁
  rw [(o.comap h.isOpenEmbedding).degree_comp oN (oN.comap s.isOpenEmbedding) hE hF hF
    s.symm.isProperMap (φ.continuous.isProperMap.comp h.isProperMap), ← h₁, one_mul,
    (o.comap h.isOpenEmbedding).degree_comp o oN hE hE hF φ.continuous.isProperMap h.isProperMap,
    degree_comap_homeomorph o hE h, mul_one]

end Degree

section Transfer

variable {G Γ : Type*} [Group G] [Group Γ] {M X V W : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace X] [T2Space X] [MulAction Γ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {H : Subgroup G} {L : Subgroup Γ}

/-- The homeomorphism of the unit spheres given by a linear isometry. -/
def sphereHomeomorph (l : W ≃ₗᵢ[ℝ] V) : sphere (0 : W) 1 ≃ₜ sphere (0 : V) 1 :=
  l.toHomeomorph.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (l.norm_map x).symm ▸ Iff.rfl

omit [CompactSpace M] [ContinuousConstSMul G M] in
/-- **Transfer of the degree data.** A homeomorphism between the points of `X` fixed by `L` and the
points of `M` fixed by `H`, and a linear isometry between the vectors fixed by `L` and by `H`, carry
the orientations of the second pair to orientations of the first pair. -/
def rowTransfer (r : FixedRow ρ M H) (h : fixedSubMulAction L X ≃ₜ fixedSubMulAction H M)
    (l : fixedVec σ L ≃ₗᵢ[ℝ] fixedVec ρ H) : FixedRow σ X L :=
  letI := h.symm.chartedSpace (H := r.E)
  haveI := r.connectedSpace
  haveI : Fact (finrank ℝ (fixedVec σ L) = r.m + 1 + 1) :=
    ⟨l.toLinearEquiv.finrank_eq.trans r.fact.out⟩
  { E := r.E
    connectedSpace := h.symm.surjective.connectedSpace h.symm.continuous
    m := r.m
    finrank_eq := r.finrank_eq
    o := r.o.comap h.isOpenEmbedding
    oS := r.oS.comap (sphereHomeomorph l).isOpenEmbedding }

/-- The map between the fixed sets of the first action which corresponds to a map `φ` between the
fixed sets of the second action. -/
def transferMap (h : fixedSubMulAction L X ≃ₜ fixedSubMulAction H M)
    (l : fixedVec σ L ≃ₗᵢ[ℝ] fixedVec ρ H)
    (φ : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1)) :
    C(fixedSubMulAction L X, sphere (0 : fixedVec σ L) 1) :=
  ((sphereHomeomorph l).symm : C(_, _)).comp (φ.comp (h : C(_, _)))

/-- Corresponding maps have the same degree. -/
theorem rowTransfer_degree (r : FixedRow ρ M H)
    (h : fixedSubMulAction L X ≃ₜ fixedSubMulAction H M) (l : fixedVec σ L ≃ₗᵢ[ℝ] fixedVec ρ H)
    (φ : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1)) :
    (rowTransfer r h l).o.degree (rowTransfer r h l).oS (rowTransfer r h l).finrank_eq
      (transferMap h l φ) = r.o.degree r.oS r.finrank_eq φ := by
  let _ := h.symm.chartedSpace (H := r.E)
  have := r.connectedSpace
  have : Fact (finrank ℝ (fixedVec σ L) = r.m + 1 + 1) :=
    ⟨l.toLinearEquiv.finrank_eq.trans r.fact.out⟩
  have : FiniteDimensional ℝ (fixedVec ρ H) := .of_fact_finrank_eq_succ (r.m + 1)
  have : ConnectedSpace (sphere (0 : fixedVec ρ H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  exact degree_conj_homeomorph r.o r.oS r.finrank_eq finrank_euclideanSpace_fin h
    (sphereHomeomorph l) φ

/-- **The degrees in the transferred data.** If an equivariant map `f` of the first action
corresponds on the fixed sets to an equivariant map `φ` of the second action, the degrees on the
fixed sets are equal. -/
theorem rowTransfer_deg (r : FixedRow ρ M H)
    (h : fixedSubMulAction L X ≃ₜ fixedSubMulAction H M) (l : fixedVec σ L ≃ₗᵢ[ℝ] fixedVec ρ H)
    {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) {f : C(X, sphere (0 : W) 1)}
    (hf : IsEquiv σ f)
    (hc : ∀ x, l (fixedMap L f hf x) = (fixedMap H φ hφ (h x) : fixedVec ρ H)) :
    (rowTransfer r h l).deg f hf = r.deg φ hφ := by
  have h₁ : transferMap h l (fixedMap H φ hφ) = fixedMap L f hf := by
    ext1 x
    change (sphereHomeomorph l).symm _ = _
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hc x).symm
  rw [FixedRow.deg, FixedRow.deg, ← rowTransfer_degree r h l, h₁]

variable [ContinuousConstSMul Γ X]

/-- If the orientations of `r` are concordant with the action of the normalizer of `H`, the
transferred orientations are concordant with the action of the normalizer of `L`, provided that each
element of the normalizer of `L` acts as an element of the normalizer of `H`. -/
theorem rowTransfer_normalizerConcordant (r : FixedRow ρ M H) (hr : r.NormalizerConcordant)
    (h : fixedSubMulAction L X ≃ₜ fixedSubMulAction H M) (l : fixedVec σ L ≃ₗᵢ[ℝ] fixedVec ρ H)
    (hn : ∀ (γ : Γ) (hγ : ∀ x, x ∈ L ↔ γ * x * γ⁻¹ ∈ L), ∃ (n : G)
      (hn : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H),
      (∀ x, h (fixTranslate X hγ x) = fixTranslate M hn (h x)) ∧
        ∀ v, l (vecTranslate σ hγ v) = vecTranslate ρ hn (l v)) :
    (rowTransfer r h l).NormalizerConcordant := by
  intro γ hγ φ
  obtain ⟨n, hn', h₁, h₂⟩ := hn γ hγ
  let φ' : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1) :=
    ((sphereHomeomorph l : C(_, _)).comp φ).comp (h.symm : C(_, _))
  have h₃ : transferMap h l φ' = φ := by
    ext1 x
    change (sphereHomeomorph l).symm ((sphereHomeomorph l) (φ (h.symm (h x)))) = _
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have h₄ : transferMap h l (translateMap hn' φ') = translateMap hγ φ := by
    ext x : 2
    change l.symm ((vecTranslate ρ hn').symm (l (φ (h.symm (fixTranslate M hn' (h x)))))) =
      (vecTranslate σ hγ).symm (φ (fixTranslate X hγ x))
    rw [← h₁, h.symm_apply_apply, LinearIsometryEquiv.symm_apply_eq,
      LinearIsometryEquiv.symm_apply_eq, ← h₂, LinearIsometryEquiv.apply_symm_apply]
  conv_rhs => rw [← h₃]
  rw [← h₄, rowTransfer_degree, rowTransfer_degree]
  exact hr n hn' φ'

end Transfer

end TopComb.OrbitDegreeCompact
