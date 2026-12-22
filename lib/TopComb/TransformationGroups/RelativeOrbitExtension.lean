module

public import TopComb.TransformationGroups.StratumSections
public import TopComb.TransformationGroups.OrbitTypeInduction
public import TopComb.TransformationGroups.SaturationGlue

/-!
# Equivariant extension through relative orbit strata

Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
Theorem 1.3. A closed set L specifies where we need the extension. Taking L to be
the whole space gives global extension. Taking L to be the original domain A gives
neighbourhood extension.

For each orbit type choose finitely many closed sections over the stratum and take
their closures in the ambient space. Along the frontier the representatives can
cease to be unique, but any values needed there are prescribed on an earlier stage.
This permits ordinary extension into the fixed set followed by equivariant saturation.
-/

@[expose] public section

open Set Topology MulAction Pointwise TopologicalSpace

namespace TopComb

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A relative extension property for the target of a section. The extension must
cover a relative neighbourhood of L in D. Only D outside the prescribed part P is
subject to the dimension bound. -/
def ExtendsOnSections (A L : Set X) (Z : Type*) [TopologicalSpace Z] (n : ℕ) : Prop :=
  ∀ (D P : Set X), IsClosed D → IsClosed P → P ⊆ D → D ∩ A ⊆ P →
    HasCoveringDimLE (D \ P : Set X) n → ∀ u : C(P, Z),
    ∃ (K : Set X) (_ : IsClosed K) (_ : K ⊆ D) (hp : P ⊆ K) (v : C(K, Z)),
      (∀ x : P, v (inclusion hp x) = u x) ∧ Disjoint L (closure (D \ K))

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- An extension on a closed invariant set covering the stage B near L. -/
def HasExtensionNear (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    {A : Set X} (f : C(A, Y)) (L B : Set X) : Prop :=
  ∃ (E : Set X) (_ : IsClosed E) (hi : ∀ g : G, ∀ x ∈ E, g • x ∈ E)
    (ha : A ⊆ E) (F : C(E, Y)), (∀ g : G, ∀ x : E, F ⟨g • (x : X), hi g x x.2⟩ = g • F x) ∧
    (∀ a : A, F (inclusion ha a) = f a) ∧ Disjoint L (closure (B \ E))

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul G X] [ContinuousSMul G Y] [MetrizableSpace X]
  {A L B C D : Set X} {f : C(A, Y)} {H : Subgroup G} {n : ℕ}

omit [TopologicalSpace X] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] [MetrizableSpace X] in
private theorem disjoint_saturation {L T : Set X} (hL : ∀ g : G, ∀ x ∈ L, g • x ∈ L)
    (h : Disjoint L T) : Disjoint L ((univ : Set G) • T) := by
  rw [disjoint_left] at h ⊢
  rintro _ hx ⟨g, -, y, hy, rfl⟩
  exact h (by simpa using hL g⁻¹ _ hx) hy

/-- Enlarge the current domain by the translates of one closed section. On the part
of the section outside the old stage, each orbit meets the section only once. -/
theorem HasExtensionNear.adjoin_section (h : HasExtensionNear G f L B)
    (hL : IsClosed L) (hl : ∀ g : G, ∀ x ∈ L, g • x ∈ L)
    (hD : IsClosed D) (hfix : D ⊆ fixedSubMulAction H X)
    (htype : ∀ x ∈ D \ B, IsOrbitOfType (orbit G x) H)
    (huniq : ∀ x ∈ D \ B, ∀ g : G, g • x ∈ D → g • x = x)
    (hd : HasCoveringDimLE (D \ B : Set X) n)
    (ht : ExtendsOnSections A L (fixedSubMulAction H Y) n) :
    HasExtensionNear G f L (B ∪ (univ : Set G) • D) := by
  obtain ⟨E, hE, hi, ha, F, hF, he, hdis⟩ := h
  -- Avoid all points of the old stage where no value has been assigned.
  obtain ⟨V, ho, hv, hcl⟩ := normal_exists_closure_subset hL
    (isClosed_closure (s := B \ E)).isOpen_compl (disjoint_left.mp hdis)
  let R := D ∩ closure V
  let P := R ∩ E
  have hR : IsClosed R := hD.inter isClosed_closure
  have hP : IsClosed P := hR.inter hE
  have hout : R \ E ⊆ D \ B :=
    fun x hx => ⟨hx.1.1, fun hb => hcl hx.1.2 (subset_closure ⟨hb, hx.2⟩)⟩
  have hdim : HasCoveringDimLE (R \ P : Set X) n := by
    have hs : R \ P ⊆ D \ B := fun x hx => hout ⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
    exact (IsEmbedding.subtypeVal.codRestrict _ (fun x => hs x.property)).hasCoveringDimLE hd
  let j : P → E := inclusion inter_subset_right
  have hfixF (x : P) : F (j x) ∈ fixedSubMulAction H Y := by
    intro g hg
    have e : g • (j x : X) = (j x : X) := hfix x.2.1.1 g hg
    exact (hF g (j x)).symm.trans (congrArg F (Subtype.ext e))
  let u : C(P, fixedSubMulAction H Y) :=
    ⟨fun x => ⟨_, hfixF x⟩, (F.continuous.comp (continuous_inclusion _)).subtype_mk _⟩
  obtain ⟨K, hK, hk, hp, v, hval, hdis'⟩ :=
    ht R P hR hP inter_subset_left (inter_subset_inter_right _ ha) hdim u
  let t : C(K, Y) := ⟨fun x => (v x).val, continuous_subtype_val.comp v.continuous⟩
  have hag (x : X) (hx : x ∈ K) (h : x ∈ E) : t ⟨x, hx⟩ = F ⟨x, h⟩ :=
    congrArg Subtype.val (hval ⟨x, hk hx, h⟩)
  have heq (g : G) (x : K) (hx : (x : X) ∉ E) (hy : g • (x : X) ∈ K) :
      t ⟨g • (x : X), hy⟩ = g • t x := by
    have hx' := hout (show (x : X) ∈ R \ E from ⟨hk x.2, hx⟩)
    have e := huniq _ hx' g (hk hy).1
    have hg : g ∈ H := by
      rw [← stabilizer_eq_of_isOrbitOfType_of_fixed (htype _ hx') (hfix hx'.1)]
      exact e
    exact (congrArg t (Subtype.ext e)).trans ((v x).property g hg).symm
  obtain ⟨hnew, W, hW, hw⟩ :=
    exists_extension_union_saturation E K hE hi hK F hF t hag heq
  refine ⟨_, hE.union (isClosed_univ_smul_of_compactSpace hK), hnew,
    ha.trans subset_union_left, W, hW, fun a => (hw (inclusion ha a)).trans (he a), ?_⟩
  let T := Vᶜ ∪ closure (R \ K)
  have htC : IsClosed T := ho.isClosed_compl.union isClosed_closure
  have htL : Disjoint L T := disjoint_union_right.mpr
    ⟨disjoint_left.mpr fun x hx h => h (hv hx), hdis'⟩
  refine (disjoint_union_right.mpr ⟨hdis, disjoint_saturation hl htL⟩).mono_right
    (closure_minimal ?_ (isClosed_closure.union (isClosed_univ_smul_of_compactSpace htC)))
  rintro x ⟨hx | ⟨g, hg, y, hy, rfl⟩, hn⟩
  · exact Or.inl (subset_closure ⟨hx, fun h => hn (Or.inl h)⟩)
  · refine Or.inr ⟨g, hg, y, ?_, rfl⟩
    by_cases h : y ∈ V
    · exact Or.inr (subset_closure ⟨⟨hy, subset_closure h⟩,
        fun hyK => hn (Or.inr ⟨g, hg, y, hyK, rfl⟩)⟩)
    · exact Or.inl h

/-- **Equivariant extension over finitely many relative orbit types.** For each
stabilizer occurring off A, assume the ordinary extension property on sections
of dimension bounded by that of the corresponding orbit stratum in the quotient. -/
theorem hasExtensionNear_of_finite_orbitTypes (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hA : IsClosed A) (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hfin : (orbitTypeOf G '' Aᶜ).Finite) (hL : IsClosed L)
    (hl : ∀ g : G, ∀ x ∈ L, g • x ∈ L)
    (hd : ∀ H : Subgroup G, (∃ x ∉ A, stabilizer G x = H) → ∃ n : ℕ,
      HasCoveringDimLE (Quotient.mk (orbitRel G X) '' (pointsOfType G H \ A)) n ∧
      ExtendsOnSections A L (fixedSubMulAction H Y) n)
    (hf : ∀ g : G, ∀ a : A, f ⟨g • (a : X), hi g a a.2⟩ = g • f a) :
    HasExtensionNear G f L univ := by
  classical
  refine orbitType_induction hA hi hfin (HasExtensionNear G f L)
    ⟨A, hA, hi, Subset.rfl, f, hf, fun _ => rfl, by simp⟩ ?_
  intro B _ hB hAB h C hc hC _ H hex ht heq
  obtain ⟨x, hx, he⟩ := hex
  obtain ⟨n, hdim, hfill⟩ := hd H ⟨x, fun h => hx.2 (hAB h), he⟩
  rw [← heq] at hdim
  have hinv (g : G) (y : X) (hy : y ∈ C \ B) : g • y ∈ C \ B :=
    ⟨hC g y hy.1, fun hg => hy.2 (by simpa using hB g⁻¹ _ hg)⟩
  obtain ⟨D, hD, hcl, hfix, hu, hdD, hcov⟩ :=
    exists_closed_stratum_sections hG hinv ht hdim
  let U (J : Finset (Fin (n + 1))) := B ∪ ⋃ i ∈ J, (univ : Set G) • D i
  have hU (J : Finset (Fin (n + 1))) : HasExtensionNear G f L (U J) := by
    induction J using Finset.induction_on with
    | empty => simpa [U] using h
    | @insert i J _ ih =>
      have hs : D i \ U J ⊆ D i ∩ (C \ B) := fun y hy =>
        ⟨hy.1, closure_minimal sdiff_subset hc (hcl i hy.1), fun hb => hy.2 (Or.inl hb)⟩
      have hm : HasCoveringDimLE (D i \ U J : Set X) n :=
        (IsEmbedding.subtypeVal.codRestrict _ (fun y => hs y.property)).hasCoveringDimLE (hdD i)
      have hj : U (insert i J) = U J ∪ (univ : Set G) • D i := by
        simp only [U, Finset.set_biUnion_insert, union_left_comm, union_comm]
      rw [hj]
      exact ih.adjoin_section hL hl (hD i) (hfix i)
        (fun y hy => ht y (hs hy).2) (fun y hy => hu i y (hs hy)) hm hfill
  have hs : C ⊆ U Finset.univ := by
    intro y hy
    by_cases hb : y ∈ B
    · exact Or.inl hb
    obtain ⟨i, g, hg⟩ := hcov y ⟨hy, hb⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, g⁻¹, mem_univ _, g • y, hg,
      inv_smul_smul g y⟩)
  obtain ⟨E, hE, he, ha, F, hF, hag, hdis⟩ := hU Finset.univ
  exact ⟨E, hE, he, ha, F, hF, hag,
    hdis.mono_right (closure_mono (sdiff_subset_sdiff_left hs))⟩

end TopComb
