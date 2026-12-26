module

public import TopComb.Polytopes.Eulerian
public import TopComb.Nerve.UpperFiber

/-!
# Face posets from tight inequalities

Let `P` be a polytope and let `g t ≤ ℓ t x` be finitely many inequalities that hold on `P`. For a set
`N` of indices, `tightFace P ℓ g N` is the face of `P` on which the inequalities of `N` are
equalities. Let `𝒩` be a family of finite sets of indices such that

* for `N ∈ 𝒩` the face of `N` is not empty, and no further inequality is tight on all of it,
* every linear functional is on `P` a constant minus a combination of the `ℓ t`, `t ∈ N`, with
  positive coefficients, for some `N ∈ 𝒩`.

Then the nonempty faces of `P` correspond to the members of `𝒩`, with the opposite order
(`TopComb.Polytopes.TightSystem.orderIso`). If `𝒩` consists of the faces of a simplicial complex `K`
and the empty set, then `K` is a sphere of dimension `dim P - 1`
(`TopComb.Polytopes.TightSystem.nonempty_homeomorph_sphere`), and the face of `N` has the dimension
`dim P - |N|` (`TopComb.Polytopes.TightSystem.affineDim_add_card`).

This is the common part of the descriptions of the faces of permutohedra and of nestohedra.
-/

@[expose] public section

open Set Convex TauCeti.AbstractSimplicialComplex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
  {T : Type*} {ℓ : T → E →ₗ[ℝ] ℝ} {g : T → ℝ}

/-- The points of `P` at which the inequalities `g t ≤ ℓ t x` with `t ∈ N` are equalities. -/
def tightFace (P : Set E) (ℓ : T → E →ₗ[ℝ] ℝ) (g : T → ℝ) (N : Finset T) : Set E :=
  {x ∈ P | ∀ t ∈ N, ℓ t x = g t}

theorem tightFace_anti {M N : Finset T} (h : M ⊆ N) : tightFace P ℓ g N ⊆ tightFace P ℓ g M :=
  fun _ hx => ⟨hx.1, fun t ht => hx.2 t (h ht)⟩

@[simp] theorem tightFace_empty : tightFace P ℓ g ∅ = P := by
  ext x
  simp [tightFace]

/-- If a functional `l` is on `P` a constant minus a positive combination of the `ℓ t`, `t ∈ N`, and
the face of `N` is not empty, then the maximum of `l` is attained exactly on the face of `N`. -/
theorem maximizers_eq_tightFace (hle : ∀ t, ∀ x ∈ P, g t ≤ ℓ t x) {N : Finset T}
    (hN : (tightFace P ℓ g N).Nonempty) {l : E →ₗ[ℝ] ℝ} {μ : T → ℝ} {c : ℝ} (hμ : ∀ t ∈ N, 0 < μ t)
    (hl : ∀ x ∈ P, l x = c - ∑ t ∈ N, μ t * ℓ t x) :
    {x ∈ P | ∀ y ∈ P, l y ≤ l x} = tightFace P ℓ g N := by
  obtain ⟨z, hz⟩ := hN
  have hterm : ∀ x ∈ P, ∀ t ∈ N, μ t * g t ≤ μ t * ℓ t x := fun x hx t ht =>
    mul_le_mul_of_nonneg_left (hle t x hx) (hμ t ht).le
  have hzs : ∑ t ∈ N, μ t * ℓ t z = ∑ t ∈ N, μ t * g t :=
    Finset.sum_congr rfl fun t ht => by rw [hz.2 t ht]
  ext x
  refine and_congr_right fun hx => ⟨fun h t ht => ?_, fun h y hy => ?_⟩
  · have h1 := h z hz.1
    rw [hl x hx, hl z hz.1, hzs] at h1
    have h2 := (Finset.sum_eq_sum_iff_of_le (hterm x hx)).1
      (le_antisymm (Finset.sum_le_sum (hterm x hx)) (by linarith))
    exact (mul_left_cancel₀ (hμ t ht).ne' (h2 t ht)).symm
  · have hxs : ∑ t ∈ N, μ t * ℓ t x = ∑ t ∈ N, μ t * g t :=
      Finset.sum_congr rfl fun t ht => by rw [h t ht]
    rw [hl x hx, hl y hy, hxs]
    linarith [Finset.sum_le_sum (hterm y hy)]

/-- A polytope with inequalities `g t ≤ ℓ t x` whose sets of simultaneously tight inequalities are
described by the family `𝒩`; see the module docstring. -/
structure TightSystem (P : Set E) (ℓ : T → E →ₗ[ℝ] ℝ) (g : T → ℝ) (𝒩 : Set (Finset T)) : Prop where
  /-- `P` is a polytope. -/
  isPolytope : IsPolytope P
  /-- The inequalities hold on `P`. -/
  le : ∀ t, ∀ x ∈ P, g t ≤ ℓ t x
  /-- The faces of the members of `𝒩` are not empty. -/
  nonempty : ∀ N ∈ 𝒩, (tightFace P ℓ g N).Nonempty
  /-- On the face of `N ∈ 𝒩` no inequality outside `N` is an equality everywhere. -/
  exists_ne : ∀ N ∈ 𝒩, ∀ t ∉ N, ∃ x ∈ tightFace P ℓ g N, ℓ t x ≠ g t
  /-- Every functional is a constant minus a positive combination of the `ℓ t` for a member of `𝒩`. -/
  exists_eq : ∀ l : E →ₗ[ℝ] ℝ, ∃ N ∈ 𝒩, ∃ (μ : T → ℝ) (c : ℝ), (∀ t ∈ N, 0 < μ t) ∧
    ∀ x ∈ P, l x = c - ∑ t ∈ N, μ t * ℓ t x

namespace TightSystem

variable {𝒩 : Set (Finset T)} (h : TightSystem P ℓ g 𝒩)
include h

/-- The same system with the inequalities indexed by another type. -/
theorem congr {T' : Type*} (e : T' ≃ T) :
    TightSystem P (fun t => ℓ (e t)) (fun t => g (e t)) {N | N.map e.toEmbedding ∈ 𝒩} := by
  have hF : ∀ N : Finset T', tightFace P (fun t => ℓ (e t)) (fun t => g (e t)) N =
      tightFace P ℓ g (N.map e.toEmbedding) := fun N => by
    ext x
    refine and_congr_right fun _ => ⟨fun hx t ht => ?_, fun hx t ht =>
      hx (e t) (Finset.mem_map_of_mem _ ht)⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    exact hx s hs
  refine ⟨h.isPolytope, fun t => h.le (e t), fun N hN => ?_, fun N hN t ht => ?_, fun l => ?_⟩
  · rw [hF]
    exact h.nonempty _ hN
  · rw [hF]
    exact h.exists_ne _ hN (e t) (by simpa using ht)
  · obtain ⟨N, hN, μ, c, hμ, hl⟩ := h.exists_eq l
    have hNe : (N.map e.symm.toEmbedding).map e.toEmbedding = N := by
      rw [Finset.map_map]
      ext t
      simp
    refine ⟨N.map e.symm.toEmbedding, ?_, fun t => μ (e t), c, fun t ht => ?_, fun x hx => ?_⟩
    · rw [mem_ofPred_eq, hNe]
      exact hN
    · refine hμ _ ?_
      rw [← hNe]
      exact Finset.mem_map_of_mem _ ht
    · rw [hl x hx, Finset.sum_map]
      simp

theorem tightFace_subset_iff {M N : Finset T} (hN : N ∈ 𝒩) :
    tightFace P ℓ g N ⊆ tightFace P ℓ g M ↔ M ⊆ N := by
  refine ⟨fun hs t ht => ?_, tightFace_anti⟩
  by_contra htN
  obtain ⟨x, hx, hne⟩ := h.exists_ne N hN t htN
  exact hne ((hs hx).2 t ht)

theorem tightFace_injOn : InjOn (tightFace P ℓ g) 𝒩 := fun _ hM _ hN hMN =>
  Finset.Subset.antisymm ((h.tightFace_subset_iff hN).1 hMN.ge)
    ((h.tightFace_subset_iff hM).1 hMN.le)

/-- **Every nonempty face is the face of a member of `𝒩`.** -/
theorem exists_tightFace_eq {F : Set E} (hF : IsFace P F) (hne : F.Nonempty) :
    ∃ N ∈ 𝒩, tightFace P ℓ g N = F := by
  obtain ⟨l, rfl⟩ := hF hne
  obtain ⟨N, hN, μ, c, hμ, hl⟩ := h.exists_eq l.toLinearMap
  exact ⟨N, hN, (maximizers_eq_tightFace h.le (h.nonempty N hN) hμ hl).symm⟩

theorem isFace_tightFace [FiniteDimensional ℝ E] {N : Finset T} (hN : N ∈ 𝒩) :
    IsFace P (tightFace P ℓ g N) := by
  intro _
  refine ⟨(-∑ t ∈ N, ℓ t).toContinuousLinearMap, ?_⟩
  refine (maximizers_eq_tightFace h.le (h.nonempty N hN) (l := -∑ t ∈ N, ℓ t) (μ := 1) (c := 0)
    (fun _ _ => one_pos) fun x _ => ?_).symm
  simp

variable [FiniteDimensional ℝ E]

/-- **The nonempty faces of `P` are the members of `𝒩`, with the opposite order.** -/
noncomputable def orderIso : (↥𝒩)ᵒᵈ ≃o {F : Set E // F ∈ PaperLib.polytopeFaces P} where
  toEquiv := Equiv.ofBijective
    (fun N => ⟨tightFace P ℓ g (OrderDual.ofDual N).1,
      h.isFace_tightFace (OrderDual.ofDual N).2, h.nonempty _ (OrderDual.ofDual N).2⟩)
    ⟨fun M N hMN => Subtype.ext (h.tightFace_injOn (OrderDual.ofDual M).2 (OrderDual.ofDual N).2
      (congrArg Subtype.val hMN)), fun F => by
      obtain ⟨N, hN, hF⟩ := h.exists_tightFace_eq F.2.1 F.2.2
      exact ⟨OrderDual.toDual ⟨N, hN⟩, Subtype.ext hF⟩⟩
  map_rel_iff' {M _} := h.tightFace_subset_iff (OrderDual.ofDual M).2

@[simp] theorem coe_orderIso (N : (↥𝒩)ᵒᵈ) :
    (h.orderIso N : Set E) = tightFace P ℓ g (OrderDual.ofDual N).1 := rfl

/-- The proper nonempty faces of `P` are the nonempty members of `𝒩`, with the opposite order. -/
noncomputable def properFaceOrderIso (h0 : ∅ ∈ 𝒩) :
    ({N : Finset T // N ∈ 𝒩 ∧ N.Nonempty})ᵒᵈ ≃o ProperFace P where
  toEquiv := Equiv.ofBijective
    (fun N => ⟨tightFace P ℓ g (OrderDual.ofDual N).1,
      h.isFace_tightFace (OrderDual.ofDual N).2.1, h.nonempty _ (OrderDual.ofDual N).2.1, fun hP =>
        (OrderDual.ofDual N).2.2.ne_empty (h.tightFace_injOn (OrderDual.ofDual N).2.1 h0
          (hP.trans tightFace_empty.symm))⟩)
    ⟨fun M N hMN => Subtype.ext (h.tightFace_injOn (OrderDual.ofDual M).2.1 (OrderDual.ofDual N).2.1
      (congrArg Subtype.val hMN)), fun F => by
      obtain ⟨N, hN, hF⟩ := h.exists_tightFace_eq F.2.1 F.2.2.1
      refine ⟨OrderDual.toDual ⟨N, hN, ?_⟩, Subtype.ext hF⟩
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact F.2.2.2 (hF.symm.trans tightFace_empty)⟩
  map_rel_iff' {M _} := h.tightFace_subset_iff (OrderDual.ofDual M).2.1

variable {K : AbstractSimplicialComplex T}

/-- **The complex of the tight sets is a sphere**: if the members of `𝒩` are `∅` and the faces of a
simplicial complex `K`, then the geometric realization of `K` is a sphere of dimension `dim P - 1`. -/
theorem nonempty_homeomorph_sphere (hK : ∀ N, N ∈ 𝒩 ↔ N = ∅ ∨ N ∈ K) {d : ℕ}
    (hd : affineDim P = d + 1) :
    Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_properFace h.isPolytope hd
  let e₁ : TauCeti.SetLike.Face K ≃o {N : Finset T // N ∈ 𝒩 ∧ N.Nonempty} :=
    { toFun := fun N => ⟨N.1, (hK _).2 (Or.inr N.2), K.isRelLowerSet_faces.prop_of_mem N.2⟩
      invFun := fun N => ⟨N.1, ((hK _).1 N.2.1).resolve_left N.2.2.ne_empty⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  classical
  exact ⟨(AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K).symm.trans
    ((Nerve.orderComplexHomeomorphOfOrderIso e₁).trans ((Nerve.orderComplexDualHomeomorph _).trans
      ((Nerve.orderComplexHomeomorphOfOrderIso
        (h.properFaceOrderIso ((hK ∅).2 (Or.inl rfl)))).trans e)))⟩

/-- **The dimension of the faces**: if `𝒩` is closed under taking subsets, the face of `N` has the
dimension `dim P - |N|`. -/
theorem affineDim_add_card (hsub : ∀ N ∈ 𝒩, ∀ M ⊆ N, M ∈ 𝒩) {N : Finset T} (hN : N ∈ 𝒩) :
    affineDim (tightFace P ℓ g N) + N.card = affineDim P := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | @insert t N ht ih =>
    have hN' := hsub _ hN N (Finset.subset_insert t N)
    have h1 := ih hN'
    have hcov : (⟨_, h.isFace_tightFace hN⟩ : FaceLattice P) ⋖ ⟨_, h.isFace_tightFace hN'⟩ := by
      constructor
      · refine lt_of_le_of_ne (tightFace_anti (Finset.subset_insert t N)) fun heq => ht ?_
        rw [h.tightFace_injOn hN' hN (congrArg Subtype.val heq).symm]
        exact Finset.mem_insert_self t N
      · intro G hG1 hG2
        obtain ⟨M, hM, hMG⟩ := h.exists_tightFace_eq G.2 ((h.nonempty _ hN).mono hG1.le)
        have hMi : M ⊆ insert t N := (h.tightFace_subset_iff hN).1 (hMG ▸ hG1.le)
        have hNM : N ⊆ M := (h.tightFace_subset_iff hM).1 (hMG ▸ hG2.le)
        by_cases htM : t ∈ M
        · exact hG1.ne (Subtype.ext (by
            rw [← hMG, Finset.Subset.antisymm hMi (Finset.insert_subset htM hNM)]))
        · refine hG2.ne (Subtype.ext ?_)
          have : N = M := Finset.Subset.antisymm hNM fun s hs =>
            (Finset.mem_insert.1 (hMi hs)).resolve_left fun h => htM (h ▸ hs)
          change G.1 = tightFace P ℓ g N
          rw [this, hMG]
    have h2 := faceRank_covBy h.isPolytope hcov
    rw [faceRank_of_nonempty (h.nonempty _ hN'), faceRank_of_nonempty (h.nonempty _ hN)] at h2
    rw [Finset.card_insert_of_notMem ht]
    omega

/-- The vertices of `P` are the faces of the members of `𝒩` with `dim P` elements. -/
theorem exists_eq_singleton_iff (hsub : ∀ N ∈ 𝒩, ∀ M ⊆ N, M ∈ 𝒩) {N : Finset T} (hN : N ∈ 𝒩) :
    (∃ v, tightFace P ℓ g N = {v}) ↔ N.card = affineDim P := by
  have h1 := h.affineDim_add_card hsub hN
  constructor
  · rintro ⟨v, hv⟩
    rw [hv, affineDim_singleton, zero_add] at h1
    exact h1
  · intro hc
    have h0 : affineDim (tightFace P ℓ g N) = 0 := by omega
    obtain ⟨v, hv⟩ := h.nonempty N hN
    exact ⟨v, (affineDim_eq_zero_iff_subsingleton.1 h0).eq_singleton_of_mem hv⟩

/-- **The number of vertices of `P`** is the number of the members of `𝒩` with `dim P` elements. -/
theorem ncard_extremePoints (hsub : ∀ N ∈ 𝒩, ∀ M ⊆ N, M ∈ 𝒩) :
    (P.extremePoints ℝ).ncard = {N ∈ 𝒩 | N.card = affineDim P}.ncard := by
  symm
  choose! v hv using fun N (hN : N ∈ {N ∈ 𝒩 | N.card = affineDim P}) =>
    (h.exists_eq_singleton_iff hsub hN.1).2 hN.2
  refine ncard_congr (fun N _ => v N) (fun N hN => ?_) (fun M N hM hN hMN => ?_) fun x hx => ?_
  · rw [← isFace_singleton_iff h.isPolytope, ← hv N hN]
    exact h.isFace_tightFace hN.1
  · exact h.tightFace_injOn hM.1 hN.1 (by rw [hv M hM, hv N hN, hMN])
  · obtain ⟨N, hN, hNx⟩ := h.exists_tightFace_eq ((isFace_singleton_iff h.isPolytope).2 hx)
      (singleton_nonempty x)
    have hN' : N ∈ {N ∈ 𝒩 | N.card = affineDim P} :=
      ⟨hN, (h.exists_eq_singleton_iff hsub hN).1 ⟨x, hNx⟩⟩
    exact ⟨N, hN', singleton_injective ((hv N hN').symm.trans hNx)⟩

end TightSystem

end TopComb.Polytopes
