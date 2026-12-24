module

public import TopComb.TransformationGroups.SmoothSpecial.SpecialPieces

/-!
# The union of two special pieces

Special pieces over the open subsets `U` and `V` of the orbit space `X` give a special piece over
`U ∪ V` (`TopComb.SpecialPiece.nonempty_union`): the comparison of the two pieces over `U ∩ V` is
changed to an equivalence that is smooth over the part in which the two pieces are glued. By an
exhaustion of `X` by compact sets, there is a special piece over `X` if every point of `X` has a
neighbourhood with a special piece (`TopComb.SpecialPiece.nonempty_univ`). This is the proof of
existence in Theorem VI.6.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

universe u

/-! ### Changing a homeomorphism over an open set -/

section ExtendMap

variable {G : Type*} [Group G] {M : Type*} [TopologicalSpace M] [MulAction G M] {X : Type*}
  [TopologicalSpace X] {φ : M → X} {A : Type*} [TopologicalSpace A] [MulAction G A] {B : Type*}
  [TopologicalSpace B] [MulAction G B] {a : A → M} {b : B → M} {h : A → B}

/-- An equivariant map over the open set `W`, that is the identity away from a set `N`, extends by
the identity to an equivariant map that is continuous over every set `S` for which `S \ W` is
contained in the interior of the complement of `N`. -/
theorem exists_extendMap (hφ : Continuous φ) (hφG : ∀ (g : G) x, φ (g • x) = φ x)
    (ha : IsOpenEmbedding a) (haG : ∀ (g : G) p, a (g • p) = g • a p) {W : Set X}
    (haW : range a = φ ⁻¹' W) (hb : Continuous b) (hbG : ∀ (g : G) p, b (g • p) = g • b p)
    (hh : Continuous h) (hhG : ∀ (g : G) p, h (g • p) = g • h p) (hφh : ∀ p, φ (b (h p)) = φ (a p))
    {N S : Set X} (hN : ∀ p, φ (a p) ∉ N → b (h p) = a p)
    (hSN : ∀ x ∈ S, x ∉ W → ∀ᶠ y in 𝓝 x, y ∉ N) :
    ∃ η : M → M, (∀ (g : G) x, η (g • x) = g • η x) ∧ (∀ x, φ (η x) = φ x) ∧
      (∀ p, η (a p) = b (h p)) ∧ (∀ x, φ x ∉ W → η x = x) ∧ ∀ x, φ x ∈ S → ContinuousAt η x := by
  classical
  let η : M → M := fun x ↦ if hx : ∃ p, a p = x then b (h hx.choose) else x
  have h1 : ∀ p, η (a p) = b (h p) := fun p ↦ by
    have hp : ∃ p', a p' = a p := ⟨p, rfl⟩
    have h2 : η (a p) = b (h hp.choose) := dite_eq_left hp
    rw [h2, ha.injective hp.choose_spec]
  have hmem : ∀ x, φ x ∈ W ↔ ∃ p, a p = x := fun x ↦ (Set.ext_iff.1 haW x).symm
  have h2 : ∀ x, φ x ∉ W → η x = x := fun x hx ↦ dite_eq_right (mt (hmem x).2 hx)
  have h3 : ∀ x, φ x ∉ N → η x = x := fun x hx ↦ by
    by_cases hW : φ x ∈ W
    · obtain ⟨p, rfl⟩ := (hmem x).1 hW
      rw [h1, hN p hx]
    · exact h2 x hW
  refine ⟨η, fun g x ↦ ?_, fun x ↦ ?_, h1, h2, fun x hx ↦ ?_⟩
  · by_cases hW : φ x ∈ W
    · obtain ⟨p, rfl⟩ := (hmem x).1 hW
      rw [← haG, h1, h1, hhG, hbG]
    · rw [h2 x hW, h2 _ (by rwa [hφG])]
  · by_cases hW : φ x ∈ W
    · obtain ⟨p, rfl⟩ := (hmem x).1 hW
      rw [h1, hφh]
    · rw [h2 x hW]
  · by_cases hW : φ x ∈ W
    · obtain ⟨p, rfl⟩ := (hmem x).1 hW
      rw [ha.continuousAt_iff.symm]
      exact (hb.comp hh).continuousAt.congr (Eventually.of_forall fun q ↦ (h1 q).symm)
    · refine continuousAt_id.congr ?_
      filter_upwards [hφ.continuousAt.eventually (hSN _ hx hW)] with y hy
      exact (h3 y hy).symm

end ExtendMap

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [MulAction G M] {X : Type*} [TopologicalSpace X] {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {φ : M → X} {D : ℕ}

namespace SpecialPiece

/-- The orbit map of a piece over the open set `W`, as a map onto `W`. -/
def orbitMap {W : Opens X} (P : SpecialPiece I G m φ D (W : Set X)) (c : P.C) : W :=
  ⟨φ (P.κ c), P.mem c⟩

/-- The orbit map of a piece over `W` is a smooth orbit map onto the manifold `W`. -/
theorem isSmoothOrbitMap {W : Opens X} (P : SpecialPiece I G m φ D (W : Set X))
    (hφ : IsOrbitMap G φ) : IsSmoothOrbitMap G (𝓡 D) (𝓡∂ (m + 1)) P.orbitMap where
  isOpenQuotientMap := by
    refine ⟨fun w ↦ ?_, ?_, fun O hO ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hφ.surjective w.1
      obtain ⟨c, rfl⟩ := P.exists_eq (hx ▸ w.2 : φ x ∈ (W : Set X))
      exact ⟨c, Subtype.ext hx⟩
    · exact (hφ.continuous.comp P.isOpenEmbedding.continuous).subtype_mk _
    · refine isOpen_induced_iff.2
        ⟨φ '' (P.κ '' O), hφ.isOpenQuotientMap.isOpenMap _ (P.isOpenEmbedding.isOpenMap _ hO), ?_⟩
      ext w
      constructor
      · rintro ⟨-, ⟨c, hc, rfl⟩, hcw⟩
        exact ⟨c, hc, Subtype.ext hcw⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  eq_iff c c' := by
    rw [Subtype.ext_iff]
    change φ (P.κ c) = φ (P.κ c') ↔ _
    rw [hφ.eq_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, P.isOpenEmbedding.injective ((P.map_smul g c').trans hg)⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, (P.map_smul g c').symm⟩
  smooth_iff U hU f := by
    let F : X → ℝ := Function.extend Subtype.val f 0
    have hF : ∀ w : W, F w.1 = f w := fun w ↦ Subtype.val_injective.extend_apply f 0 w
    have h1 := P.smooth_iff (Subtype.val '' U) (by rintro _ ⟨w, -, rfl⟩; exact w.2)
      (W.2.isOpenMap_subtype_val _ hU) F
    have h2 : (φ ∘ P.κ) ⁻¹' (Subtype.val '' U) = P.orbitMap ⁻¹' U := by
      ext c
      constructor
      · rintro ⟨w, hw, hwc⟩
        rwa [show w = P.orbitMap c from Subtype.ext hwc] at hw
      · intro hc
        exact ⟨_, hc, rfl⟩
    have h3 : F ∘ φ ∘ P.κ = f ∘ P.orbitMap := funext fun c ↦ hF (P.orbitMap c)
    rw [h2, h3] at h1
    rw [← h1]
    have h4 : (fun w : W ↦ F w) = f := funext hF
    constructor
    · rintro h _ ⟨w, hw, rfl⟩
      refine (contMDiffAt_subtype_iff.1 ?_).contMDiffWithinAt
      rw [h4]
      exact h.contMDiffAt (hU.mem_nhds hw)
    · intro h w hw
      have h5 := contMDiffAt_subtype_iff.2
        (h.contMDiffAt ((W.2.isOpenMap_subtype_val _ hU).mem_nhds ⟨w, hw, rfl⟩))
      rw [h4] at h5
      exact h5.contMDiffWithinAt

/-- Two restrictions of a piece are glued along a smooth map. -/
theorem exists_transition_restrict {U : Set X} (P : SpecialPiece I G m φ D U) (hφ : Continuous φ)
    (hφG : ∀ (g : G) x, φ (g • x) = φ x) {W₁ W₂ : Set X} (hW₁ : IsOpen W₁) (hW₁U : W₁ ⊆ U)
    (hW₂ : IsOpen W₂) (hW₂U : W₂ ⊆ U) (x : (P.restrict hφ hφG hW₁ hW₁U).C)
    (hx : φ ((P.restrict hφ hφG hW₁ hW₁U).κ x) ∈ W₂) :
    ∃ T : (P.restrict hφ hφG hW₁ hW₁U).C → (P.restrict hφ hφG hW₂ hW₂U).C,
      ContMDiffAt (𝓡 D) (𝓡 D) ∞ T x ∧
        (P.restrict hφ hφG hW₂ hW₂U).κ ∘ T =ᶠ[𝓝 x] (P.restrict hφ hφG hW₁ hW₁U).κ := by
  classical
  let O₁ : Opens P.C := ⟨(φ ∘ P.κ) ⁻¹' W₁, hW₁.preimage (hφ.comp P.isOpenEmbedding.continuous)⟩
  let O₂ : Opens P.C := ⟨(φ ∘ P.κ) ⁻¹' W₂, hW₂.preimage (hφ.comp P.isOpenEmbedding.continuous)⟩
  change O₁ at x
  have hx2 : x.1 ∈ O₂ := hx
  let T : O₁ → O₂ := fun z ↦ if hz : z.1 ∈ O₂ then ⟨z.1, hz⟩ else ⟨x.1, hx2⟩
  have hT : Subtype.val ∘ T =ᶠ[𝓝 x] Subtype.val := by
    filter_upwards [(O₂.2.preimage continuous_subtype_val).mem_nhds hx2] with z hz
    exact congrArg Subtype.val (dite_eq_left hz : T z = ⟨z.1, hz⟩)
  refine ⟨T, ?_, hT.fun_comp P.κ⟩
  exact contMDiffAt_of_comp_isLocalDiffeomorph (isLocalDiffeomorph_subtype_val (U := O₂))
    Subtype.val_injective (contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq hT)

variable [IsManifold (𝓡∂ (m + 1)) ∞ X] [T2Space X] [T2Space M] [SecondCountableTopology M]

omit [T2Space M] in
/-- **Changing the comparison of two pieces.** Let `P` and `Q` be pieces over the open set `W`, and
let `T` be a closed subset of `W` with an open neighbourhood `N`. Then there is an equivariant
homeomorphism `h : P → Q` over `W` that is the comparison given by the embeddings away from `N`,
and `h` and its inverse are smooth near `T`. -/
theorem exists_comparison {W : Opens X} (P Q : SpecialPiece I G m φ D (W : Set X))
    (hφ : IsOrbitMap G φ) {T N : Set W} (hT : IsClosed T) (hN : IsOpen N) (hTN : T ⊆ N) :
    ∃ (h : P.C → Q.C) (k : Q.C → P.C), IsMapOver G P.orbitMap Q.orbitMap h ∧ Continuous k ∧
      (∀ p, k (h p) = p) ∧ (∀ q, h (k q) = q) ∧ (∀ p, P.orbitMap p ∉ N → Q.κ (h p) = P.κ p) ∧
        ∀ p, P.orbitMap p ∈ T → ContMDiffAt (𝓡 D) (𝓡 D) ∞ h p ∧
          ContMDiffAt (𝓡 D) (𝓡 D) ∞ k (h p) := by
  have := P.isOpenEmbedding.isEmbedding.secondCountableTopology
  have := Q.isOpenEmbedding.isEmbedding.secondCountableTopology
  have hP := P.isSmoothOrbitMap hφ
  have hQ := Q.isSmoothOrbitMap hφ
  have hex : ∀ p, ∃ q, Q.κ q = P.κ p := fun p ↦ Q.exists_eq (P.mem p)
  have hex' : ∀ q, ∃ p, P.κ p = Q.κ q := fun q ↦ P.exists_eq (Q.mem q)
  choose h₀ hh₀ using hex
  choose k₀ hk₀ using hex'
  have hPi := P.isOpenEmbedding.injective
  have hQi := Q.isOpenEmbedding.injective
  have hh : IsMapOver G P.orbitMap Q.orbitMap h₀ := by
    refine ⟨?_, fun g p ↦ hQi ?_, fun p ↦ Subtype.ext (congrArg φ (hh₀ p))⟩
    · rw [Q.isOpenEmbedding.isInducing.continuous_iff]
      exact P.isOpenEmbedding.continuous.congr fun p ↦ (hh₀ p).symm
    · rw [hh₀, Q.map_smul, hh₀, P.map_smul]
  have hhomeo : IsHomeoOver G P.orbitMap Q.orbitMap h₀ := by
    refine ⟨hh, k₀, ?_, fun p ↦ hPi (by rw [hk₀, hh₀]), fun q ↦ hQi (by rw [hh₀, hk₀])⟩
    rw [P.isOpenEmbedding.isInducing.continuous_iff]
    exact Q.isOpenEmbedding.continuous.congr fun p ↦ (hk₀ p).symm
  have hQs : IsSpecialManifold I G (𝓡 D) Q.C m :=
    Q.special.isLinearSpecialManifold.isSpecialManifold
  have hcs := hh.hasComparableSlices (fun p p' hp ↦ hPi (by rw [← hh₀, hp, hh₀])) P.special hQs hP
    hQ
  obtain ⟨h, hho, ⟨O, hO, hTO, hs⟩, hoff⟩ := hcs.exists_isSmoothNear hP hQ hh hT hN hTN
    isClosed_empty isSmoothNear_empty
  obtain ⟨-, k, hk, hkh, hhk⟩ := hhomeo.of_isMapOver I (𝓡 D) hP.toIsOrbitMap hQ.toIsOrbitMap hho
  have hks := hcs.contMDiffOn_leftInverse hP hQ hho hkh hhk hO hs
  refine ⟨h, k, hho, hk, hkh, hhk, fun p hp ↦ by rw [hoff p hp, hh₀], fun p hp ↦ ?_⟩
  have hpO : P.orbitMap p ∈ O := hTO (Or.inr hp)
  refine ⟨hs.contMDiffAt ((hO.preimage hP.continuous).mem_nhds hpO),
    hks.contMDiffAt ((hO.preimage hQ.continuous).mem_nhds ?_)⟩
  rwa [mem_preimage, hho.comp_eq]

omit [IsManifold (𝓡∂ (m + 1)) ∞ X] [T2Space M] [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] in
/-- A function that separates `U \ V` and `V \ U` in the union of two open sets `U` and `V`. -/
theorem exists_separating [LocallyCompactSpace X] (hφ : IsOrbitMap G φ) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) :
    ∃ f : X → ℝ, ContinuousOn f (U ∪ V) ∧ (∀ x ∈ U, x ∉ V → f x = 0) ∧
      ∀ x ∈ V, x ∉ U → f x = 1 := by
  classical
  have : SecondCountableTopology X :=
    hφ.isOpenQuotientMap.secondCountableTopology
  have hUV : IsOpen (U ∪ V) := hU.union hV
  have : LocallyCompactSpace ↥(U ∪ V) := hUV.locallyCompactSpace
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (hV.isClosed_compl.preimage (continuous_subtype_val (p := (· ∈ U ∪ V))))
    (hU.isClosed_compl.preimage (continuous_subtype_val (p := (· ∈ U ∪ V))))
    (disjoint_left.2 fun x hx hx' ↦ x.2.elim hx' hx)
  let F : X → ℝ := fun x ↦ if hx : x ∈ U ∪ V then f ⟨x, hx⟩ else 0
  have hF : ∀ x : ↥(U ∪ V), F x = f x := fun x ↦ dite_eq_left x.2
  refine ⟨F, ?_, fun x hx hx' ↦ (hF ⟨x, Or.inl hx⟩).trans (hf0 hx'),
    fun x hx hx' ↦ (hF ⟨x, Or.inr hx⟩).trans (hf1 hx')⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun x ↦ (hF x).symm

/-- **The union of two pieces.** -/
theorem nonempty_union (hφ : IsOrbitMap G φ) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (P : SpecialPiece.{u, u} I G m φ D U) (Q : SpecialPiece.{u, u} I G m φ D V) :
    Nonempty (SpecialPiece.{u, u} I G m φ D (U ∪ V)) := by
  have : LocallyCompactSpace (EuclideanHalfSpace (m + 1)) := (𝓡∂ (m + 1)).locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m + 1)) X
  have hφG : ∀ (g : G) x, φ (g • x) = φ x := fun g x ↦ hφ.map_smul g x
  have hφc := hφ.continuous
  obtain ⟨f, hf, hf0, hf1⟩ := exists_separating hφ hU hV
  have hUV : IsOpen (U ∪ V) := hU.union hV
  let W : Opens X := ⟨U ∩ V, hU.inter hV⟩
  have hfW : Continuous fun w : W ↦ f w :=
    hf.comp_continuous continuous_subtype_val fun w ↦ Or.inl w.2.1
  let P' : SpecialPiece.{u, u} I G m φ D (W : Set X) := P.restrict hφc hφG W.2 inter_subset_left
  let Q' : SpecialPiece.{u, u} I G m φ D (W : Set X) := Q.restrict hφc hφG W.2 inter_subset_right
  obtain ⟨h, k, hh, hk, hkh, hhk, hoff, hs⟩ := exists_comparison P' Q' hφ
    (T := (fun w : W ↦ f w) ⁻¹' Icc (1 / 3) (2 / 3))
    (N := (fun w : W ↦ f w) ⁻¹' Ioo (1 / 4) (3 / 4))
    (isClosed_Icc.preimage hfW) (isOpen_Ioo.preimage hfW)
    (preimage_mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- the two parts of the union
  let U₁ : Set X := (U ∪ V) ∩ f ⁻¹' Iio (2 / 3)
  let V₁ : Set X := (U ∪ V) ∩ f ⁻¹' Ioi (1 / 3)
  have hU₁ : IsOpen U₁ := hf.isOpen_inter_preimage hUV isOpen_Iio
  have hV₁ : IsOpen V₁ := hf.isOpen_inter_preimage hUV isOpen_Ioi
  have hU₁U : U₁ ⊆ U := fun x hx ↦ by
    by_contra hxU
    have h1 := hx.2
    rw [mem_preimage, hf1 x (hx.1.resolve_left hxU) hxU, mem_Iio] at h1
    norm_num at h1
  have hV₁V : V₁ ⊆ V := fun x hx ↦ by
    by_contra hxV
    have h1 := hx.2
    rw [mem_preimage, hf0 x (hx.1.resolve_right hxV) hxV, mem_Ioi] at h1
    norm_num at h1
  have hcov : U₁ ∪ V₁ = U ∪ V := by
    ext x
    refine ⟨fun hx ↦ hx.elim (·.1) (·.1), fun hx ↦ ?_⟩
    rcases lt_or_ge (f x) (2 / 3) with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, lt_of_lt_of_le (by norm_num) h1⟩
  -- the change of the embedding of `P`
  let N : Set X := {x | x ∈ W → f x ∈ Ioo (1 / 4 : ℝ) (3 / 4)} ∩ W
  have hNmem : ∀ p : P'.C, φ (P'.κ p) ∉ N →
      P'.orbitMap p ∉ (fun w : W ↦ f w) ⁻¹' Ioo (1 / 4) (3 / 4) :=
    fun p hp hp' ↦ hp ⟨fun _ ↦ hp', P'.mem p⟩
  have hNoff : ∀ x ∈ U₁, x ∉ (W : Set X) → ∀ᶠ y in 𝓝 x, y ∉ N := fun x hx hxW ↦ by
    have hxV : x ∉ V := fun hxV ↦ hxW ⟨hU₁U hx, hxV⟩
    have h1 : IsOpen ((U ∪ V) ∩ f ⁻¹' Iio (1 / 4)) := hf.isOpen_inter_preimage hUV isOpen_Iio
    filter_upwards [h1.mem_nhds ⟨hx.1, by rw [mem_preimage, hf0 x (hU₁U hx) hxV]; norm_num⟩]
      with y hy hyN
    exact absurd (hyN.1 hyN.2).1 (not_lt.2 (le_of_lt hy.2))
  have hφQ : ∀ p, φ (Q'.κ (h p)) = φ (P'.κ p) := fun p ↦ congrArg Subtype.val (hh.comp_eq p)
  obtain ⟨η, hηG, hφη, hηP, hηid, hηc⟩ := exists_extendMap hφc hφG P'.isOpenEmbedding P'.map_smul
    P'.range_eq Q'.isOpenEmbedding.continuous Q'.map_smul hh.continuous hh.map_smul hφQ
    (fun p hp ↦ hoff p (hNmem p hp)) hNoff
  have hkG : ∀ (g : G) q, k (g • q) = g • k q := fun g q ↦ by
    rw [← hkh (g • k q), hh.map_smul, hhk]
  obtain ⟨θ, -, hφθ, hθQ, hθid, hθc⟩ := exists_extendMap (N := N) (S := U₁) hφc hφG
    Q'.isOpenEmbedding Q'.map_smul Q'.range_eq P'.isOpenEmbedding.continuous P'.map_smul hk hkG
    (fun q ↦ by rw [← hφQ, hhk]) (fun q hq ↦ by
      rw [← hoff (k q) (hNmem _ (by rwa [← hφQ, hhk])), hhk]) hNoff
  have hθη : ∀ x, θ (η x) = x := fun x ↦ by
    by_cases hx : φ x ∈ (W : Set X)
    · obtain ⟨p, rfl⟩ := P'.exists_eq hx
      rw [hηP, hθQ, hkh]
    · rw [hηid x hx, hθid x hx]
  have hηθ : ∀ x, η (θ x) = x := fun x ↦ by
    by_cases hx : φ x ∈ (W : Set X)
    · obtain ⟨p, rfl⟩ := Q'.exists_eq hx
      rw [hθQ, hηP, hhk]
    · rw [hθid x hx, hηid x hx]
  let e : OpenPartialHomeomorph M M :=
    { toFun := η
      invFun := θ
      source := φ ⁻¹' U₁
      target := φ ⁻¹' U₁
      map_source' := fun x hx ↦ by rwa [mem_preimage, hφη]
      map_target' := fun x hx ↦ by rwa [mem_preimage, hφθ]
      left_inv' := fun x _ ↦ hθη x
      right_inv' := fun x _ ↦ hηθ x
      open_source := hU₁.preimage hφc
      open_target := hU₁.preimage hφc
      continuousOn_toFun := fun x hx ↦ (hηc x hx).continuousWithinAt
      continuousOn_invFun := fun x hx ↦ (hθc x hx).continuousWithinAt }
  let P₁ : SpecialPiece.{u, u} I G m φ D U₁ := P.restrict hφc hφG hU₁ hU₁U
  let Q₁ : SpecialPiece.{u, u} I G m φ D V₁ := Q.restrict hφc hφG hV₁ hV₁V
  have hemb : IsOpenEmbedding (η ∘ P₁.κ) := by
    refine .of_continuous_injective_isOpenMap ?_
      ((LeftInverse.injective hθη).comp P₁.isOpenEmbedding.injective) fun O hO ↦ ?_
    · exact continuous_iff_continuousAt.2 fun c ↦
        (hηc _ (P₁.mem c)).comp P₁.isOpenEmbedding.continuous.continuousAt
    · rw [image_comp]
      refine e.isOpen_image_of_subset_source (P₁.isOpenEmbedding.isOpenMap _ hO) ?_
      rintro _ ⟨c, -, rfl⟩
      exact P₁.mem c
  let P₂ : SpecialPiece.{u, u} I G m φ D U₁ := P₁.changeEmbedding hemb
    (fun g c ↦ by rw [comp_apply, P₁.map_smul, hηG, comp_apply]) (by
      ext x
      constructor
      · rintro ⟨c, rfl⟩
        rw [mem_preimage, comp_apply, hφη]
        exact P₁.mem c
      · intro hx
        obtain ⟨c, hc⟩ := P₁.exists_eq (x := θ x) (by rwa [hφθ])
        exact ⟨c, by rw [comp_apply, hc, hηθ]⟩) fun c ↦ hφη _
  -- the transition maps
  have htrans : ∀ (x : P₂.C) (y : Q₁.C), P₂.κ x = Q₁.κ y →
      (∃ T : P₂.C → Q₁.C, ContMDiffAt (𝓡 D) (𝓡 D) ∞ T x ∧ Q₁.κ ∘ T =ᶠ[𝓝 x] P₂.κ) ∧
        ∃ T : Q₁.C → P₂.C, ContMDiffAt (𝓡 D) (𝓡 D) ∞ T y ∧ P₂.κ ∘ T =ᶠ[𝓝 y] Q₁.κ := by
    intro x y hxy
    have hφxy : φ (P₁.κ x) = φ (Q₁.κ y) := (hφη _).symm.trans (congrArg φ hxy)
    have hxV : φ (P₁.κ x) ∈ V₁ := hφxy ▸ Q₁.mem y
    have hyU : φ (Q₁.κ y) ∈ U₁ := hφxy ▸ P₁.mem x
    have hxW : φ (P₁.κ x) ∈ (W : Set X) := ⟨hU₁U (P₁.mem x), hV₁V hxV⟩
    obtain ⟨S, hS, hSx⟩ := P.exists_transition_restrict hφc hφG hU₁ hU₁U W.2 inter_subset_left x hxW
    obtain ⟨S', hS', hSy⟩ := Q.exists_transition_restrict hφc hφG hV₁ hV₁V W.2 inter_subset_right y
      (hφxy ▸ hxW)
    have hSx' : P'.κ (S x) = P₁.κ x := hSx.self_of_nhds
    have hSy' : Q'.κ (S' y) = Q₁.κ y := hSy.self_of_nhds
    have hhS : h (S x) = S' y := Q'.isOpenEmbedding.injective (by
      rw [← hηP, hSx', hSy']
      exact hxy)
    have hT : P'.orbitMap (S x) ∈ (fun w : W ↦ f w) ⁻¹' Icc (1 / 3) (2 / 3) := by
      change f (φ (P'.κ (S x))) ∈ Icc (1 / 3 : ℝ) (2 / 3)
      rw [hSx']
      exact ⟨le_of_lt hxV.2, le_of_lt (P₁.mem x).2⟩
    obtain ⟨hs1, hs2⟩ := hs (S x) hT
    obtain ⟨R, hR, hRx⟩ := Q.exists_transition_restrict hφc hφG W.2 inter_subset_right hV₁ hV₁V
      (h (S x)) (by rw [hhS]; exact hSy' ▸ Q₁.mem y)
    obtain ⟨R', hR', hRy⟩ := P.exists_transition_restrict hφc hφG W.2 inter_subset_left hU₁ hU₁U
      (k (S' y)) (by rw [← hhS, hkh]; exact hSx' ▸ P₁.mem x)
    constructor
    · have h1 : ContMDiffAt (𝓡 D) (𝓡 D) ∞ (h ∘ S) x := hs1.comp x hS
      refine ⟨R ∘ h ∘ S, ContMDiffAt.comp (g := R) x hR h1, ?_⟩
      filter_upwards [hSx, h1.continuousAt.eventually hRx] with z hz hz'
      refine hz'.trans ?_
      change Q'.κ (h (S z)) = η (P₁.κ z)
      rw [← hηP]
      exact congrArg η hz
    · have h1 : ContMDiffAt (𝓡 D) (𝓡 D) ∞ (k ∘ S') y :=
        ContMDiffAt.comp (g := k) y (hhS ▸ hs2) hS'
      refine ⟨R' ∘ k ∘ S', ContMDiffAt.comp (g := R') y hR' h1, ?_⟩
      filter_upwards [hSy, h1.continuousAt.eventually hRy] with z hz hz'
      refine (congrArg η hz').trans ?_
      change η (P'.κ (k (S' z))) = Q₁.κ z
      rw [hηP, hhk]
      exact hz
  let U' : Bool → Set X := fun b ↦ cond b U₁ V₁
  let R : ∀ b, SpecialPiece.{u, u} I G m φ D (U' b) := fun b ↦ match b with
    | true => P₂
    | false => Q₁
  have hR := nonempty_iUnion hφc hφG (U := U') (fun b ↦ by cases b; exacts [hV₁, hU₁]) R
    fun i j x y hxy ↦ by
      rcases i with _ | _ <;> rcases j with _ | _
      · exact ⟨id, contMDiffAt_id, Eventually.of_forall fun z ↦ rfl⟩
      · exact (htrans y x hxy.symm).2
      · exact (htrans x y hxy).1
      · exact ⟨id, contMDiffAt_id, Eventually.of_forall fun z ↦ rfl⟩
  have hU' : ⋃ b, U' b = U ∪ V := by
    rw [← hcov, union_eq_iUnion]
  rwa [hU'] at hR

/-- **Existence of pieces is a local question.** If every point of `X` has an open neighbourhood
with a piece, there is a piece over `X`. -/
theorem nonempty_univ (hφ : IsOrbitMap G φ)
    (hloc : ∀ b : X, ∃ U, IsOpen U ∧ b ∈ U ∧ Nonempty (SpecialPiece.{u, u} I G m φ D U)) :
    Nonempty (SpecialPiece.{u, u} I G m φ D (univ : Set X)) := by
  have : SecondCountableTopology X := hφ.isOpenQuotientMap.secondCountableTopology
  have : LocallyCompactSpace (EuclideanHalfSpace (m + 1)) := (𝓡∂ (m + 1)).locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (m + 1)) X
  have hφG : ∀ (g : G) x, φ (g • x) = φ x := fun g x ↦ hφ.map_smul g x
  have hφc := hφ.continuous
  -- compact sets
  have hcomp : ∀ A : Set X, IsCompact A →
      ∃ U, IsOpen U ∧ A ⊆ U ∧ Nonempty (SpecialPiece.{u, u} I G m φ D U) := fun A hA ↦ by
    refine hA.induction_on ?_ ?_ ?_ fun b _ ↦ ?_
    · have h0 : ∀ j : Empty, Nonempty (SpecialPiece.{u, u} I G m φ D (∅ : Set X)) := fun j ↦ j.elim
      have h := nonempty_iUnion_of_disjoint hφc hφG (fun j ↦ j.elim) h0 fun j ↦ j.elim
      exact ⟨_, isOpen_iUnion fun j ↦ j.elim, empty_subset _, h⟩
    · rintro s t hst ⟨U, hU, htU, h⟩
      exact ⟨U, hU, hst.trans htU, h⟩
    · rintro s t ⟨U, hU, hsU, ⟨P⟩⟩ ⟨V, hV, htV, ⟨Q⟩⟩
      exact ⟨U ∪ V, hU.union hV, union_subset_union hsU htV, nonempty_union hφ hU hV P Q⟩
    · obtain ⟨U, hU, hb, h⟩ := hloc b
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hb), U, hU, subset_rfl, h⟩
  -- the annuli of an exhaustion
  let L := (CompactExhaustion.choice X).shiftr
  let A : ℕ → Set X := fun n ↦ interior (L (n + 2)) \ L n
  have hAo : ∀ n, IsOpen (A n) := fun n ↦ isOpen_interior.sdiff (L.isCompact n).isClosed
  have hA : ∀ n, Nonempty (SpecialPiece.{u, u} I G m φ D (A n)) := fun n ↦ by
    obtain ⟨U, -, hU, ⟨P⟩⟩ := hcomp _ (L.isCompact (n + 2))
    exact ⟨P.restrict hφc hφG (hAo n) ((sdiff_subset.trans interior_subset).trans hU)⟩
  have hd : ∀ i j, i + 2 ≤ j → Disjoint (A i) (A j) := fun i j hij ↦
    disjoint_left.2 fun x hx hx' ↦ hx'.2 (L.subset hij (interior_subset hx.1))
  have hpar : ∀ r : ℕ, Nonempty (SpecialPiece.{u, u} I G m φ D (⋃ n, A (2 * n + r))) := fun r ↦ by
    refine nonempty_iUnion_of_disjoint hφc hφG (fun n ↦ hAo _) (fun n ↦ hA _) fun i j hij ↦ ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd _ _ (by omega)
    · exact (hd _ _ (by omega)).symm
  obtain ⟨P⟩ := hpar 0
  obtain ⟨Q⟩ := hpar 1
  have h := nonempty_union hφ (isOpen_iUnion fun n ↦ hAo _) (isOpen_iUnion fun n ↦ hAo _) P Q
  suffices hu : (⋃ n, A (2 * n + 0)) ∪ ⋃ n, A (2 * n + 1) = univ from hu ▸ h
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, x ∈ A n := by
    have h1 := (CompactExhaustion.choice X).mem_sdiff_shiftr_find x
    exact ⟨_, L.subset_interior_succ _ h1.1, h1.2⟩
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, hn⟩)
  · exact Or.inr (mem_iUnion.2 ⟨i, hn⟩)

end SpecialPiece

end TopComb
