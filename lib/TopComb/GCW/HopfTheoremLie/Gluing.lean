module

public import TopComb.GCW.HopfTheoremLie.Families

/-!
# Attaching one orbit type for a compact group

Let `G` be a compact group, `𝔉` a closed family of subgroups and `H ∉ 𝔉` a subgroup such that every
larger subgroup is in `𝔉`. As in T. tom Dieck, *Transformation Groups*, I(7.4), a `G`-map on `X(𝔉)`
and a `WH`-map on `X^H` which agree on `X(𝔉)^H` have a common extension to a `G`-map on
`X(𝔉 ∪ (H)) = X(𝔉) ∪ G X^H`. The proof uses that `G × X^H → X` is a closed map.

* `TopComb.exists_glue_fixedPoints_of_compact`: the common extension, with a parameter space `T`.
* `TopComb.IsGHomotopyOn.exists_addClass_of_compact`: extension of homotopies.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y]
  [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X] [TopologicalSpace Y]
  [ContinuousSMul G X] [ContinuousSMul G Y] {𝔉 : Set (Subgroup G)} {H : Subgroup G}

omit [TopologicalSpace Y] in
variable (X H) in
/-- The map `G × (T × X^H) → T × X`, `(g, t, x) ↦ (t, g x)` is closed for compact `G`. -/
theorem isClosedMap_smul_fixedPoints [IsTopologicalGroup G]
    (hF : IsClosed (MulAction.fixedPoints H X)) (T : Type) [TopologicalSpace T] :
    IsClosedMap fun p : G × T × MulAction.fixedPoints H X ↦ (p.2.1, p.1 • (p.2.2 : X)) := by
  let e : G × T × X ≃ₜ G × T × X :=
    { toFun := fun p ↦ (p.1, p.2.1, p.1 • p.2.2)
      invFun := fun p ↦ (p.1, p.2.1, p.1⁻¹ • p.2.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : IsClosedMap (Prod.map id (Prod.map id Subtype.val) :
      G × T × MulAction.fixedPoints H X → G × T × X) :=
    (IsClosedEmbedding.id.prodMap (IsClosedEmbedding.id.prodMap
      hF.isClosedEmbedding_subtypeVal)).isClosedMap
  exact (isClosedMap_snd_of_compactSpace.comp e.isClosedMap).comp h1

/-- **Gluing over one orbit type** (tom Dieck I(7.4)) for a compact group `G`. Let `φ` be a `G`-map
on `X(𝔉)` and `ψ` a `WH`-map on `X^H` which agree on `X(𝔉)^H`, both with a parameter in `T`. They
have a common extension to a `G`-map on `X(𝔉 ∪ (H))`. -/
theorem exists_glue_fixedPoints_of_compact [IsTopologicalGroup G] {T : Type} [TopologicalSpace T]
    (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉)
    (hA : IsClosed (isotropyIn (X := X) 𝔉)) (hF : IsClosed (MulAction.fixedPoints H X))
    (φ : T × X → Y) (hφ : ContinuousOn φ (univ ×ˢ isotropyIn 𝔉))
    (hφG : ∀ (g : G) t, ∀ x ∈ isotropyIn (X := X) 𝔉, φ (t, g • x) = g • φ (t, x))
    (ψ : C(T × MulAction.fixedPoints H X, MulAction.fixedPoints H Y))
    (hψ : ∀ (w : NormalizerQuotient H) t x, ψ (t, w • x) = w • ψ (t, x))
    (hφψ : ∀ t (x : MulAction.fixedPoints H X), (x : X) ∈ isotropyIn (X := X) 𝔉 →
      φ (t, x) = ψ (t, x)) :
    ∃ F : T × X → Y, ContinuousOn F (univ ×ˢ isotropyIn (addClass 𝔉 H)) ∧
      (∀ (g : G) t, ∀ x ∈ isotropyIn (X := X) (addClass 𝔉 H), F (t, g • x) = g • F (t, x)) ∧
      (∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, F (t, x) = φ (t, x)) ∧
      ∀ t (x : MulAction.fixedPoints H X), F (t, x) = ψ (t, x) := by
  classical
  let F : T × X → Y := fun p ↦
    if p.2 ∈ isotropyIn (X := X) 𝔉 then φ p
    else if h : ∃ g : G, g⁻¹ • p.2 ∈ MulAction.fixedPoints H X then
      h.choose • (ψ (p.1, ⟨_, h.choose_spec⟩) : Y)
    else φ p
  have hF1 : ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, F (t, x) = φ (t, x) := fun t x hx ↦ ite_eq_left hx
  have hF2 : ∀ (g : G) t (y : MulAction.fixedPoints H X),
      F (t, g • (y : X)) = g • (ψ (t, y) : Y) := by
    intro g t y
    by_cases hy : (y : X) ∈ isotropyIn (X := X) 𝔉
    · rw [hF1 _ _ ((mem_isotropyIn_smul_iff h𝔉 g _).2 hy), hφG g t _ hy, hφψ t y hy]
    · have h1 : g • (y : X) ∉ isotropyIn (X := X) 𝔉 :=
        fun h ↦ hy ((mem_isotropyIn_smul_iff h𝔉 g _).1 h)
      have h2 : ∃ g' : G, g'⁻¹ • g • (y : X) ∈ MulAction.fixedPoints H X :=
        ⟨g, by rw [inv_smul_smul]; exact y.2⟩
      have h3 : F (t, g • (y : X)) = h2.choose • (ψ (t, ⟨_, h2.choose_spec⟩) : Y) :=
        (ite_eq_right h1).trans (dite_eq_left h2)
      rw [h3]
      suffices h : ∀ (g' : G) (h4 : g'⁻¹ • g • (y : X) ∈ MulAction.fixedPoints H X),
          g' • (ψ (t, ⟨_, h4⟩) : Y) = g • (ψ (t, y) : Y) from h _ h2.choose_spec
      intro g' h4
      have hz : g'⁻¹ • g • (y : X) ∉ isotropyIn (X := X) 𝔉 :=
        fun h ↦ h1 ((mem_isotropyIn_smul_iff h𝔉 _ _).1 h)
      have e1 := stabilizer_eq_of_notMem hH' y.2 hy
      have e2 := stabilizer_eq_of_notMem hH' h4 hz
      have hn : g'⁻¹ * g ∈ Subgroup.normalizer (H : Set G) := by
        rw [smul_smul] at e2
        refine Subgroup.mem_normalizer_iff.2 fun h ↦ ?_
        conv_lhs => rw [← e1, MulAction.mem_stabilizer_iff]
        conv_rhs => rw [← e2, MulAction.mem_stabilizer_iff, ← mul_smul, inv_mul_cancel_right,
          mul_smul (g'⁻¹ * g) h, smul_left_cancel_iff]
      have h5 := congrArg Subtype.val
        (hψ ((⟨_, hn⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) t y)
      have h6 : (((⟨_, hn⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) • y) =
          (⟨_, h4⟩ : MulAction.fixedPoints H X) := Subtype.ext (mul_smul _ _ _)
      rw [h6] at h5
      rw [h5]
      change g' • (g'⁻¹ * g) • (ψ (t, y) : Y) = _
      rw [mul_smul, smul_inv_smul]
  have hF3 : ∀ t (x : MulAction.fixedPoints H X), F (t, x) = ψ (t, x) := fun t x ↦ by
    have := hF2 1 t x
    rwa [one_smul, one_smul] at this
  refine ⟨F, ?_, ?_, hF1, hF3⟩
  · let m : G × T × MulAction.fixedPoints H X → T × X := fun p ↦ (p.2.1, p.1 • (p.2.2 : X))
    have hm : IsClosedMap m := isClosedMap_smul_fixedPoints X H hF T
    have hFm : Continuous (F ∘ m) := by
      rw [show F ∘ m = fun p ↦ p.1 • (ψ p.2 : Y) from funext fun p ↦ hF2 p.1 p.2.1 p.2.2]
      fun_prop
    have hS : (univ ×ˢ isotropyIn (X := X) (addClass 𝔉 H) : Set (T × X)) =
        univ ×ˢ isotropyIn (X := X) 𝔉 ∪ range m := by
      ext p
      refine (and_iff_right (mem_univ _)).trans ((mem_isotropyIn_addClass_iff h𝔉 hH' p.2).trans
        (or_congr (and_iff_right (mem_univ _)).symm ⟨?_, ?_⟩))
      · rintro ⟨g, hg⟩
        exact ⟨(g, p.1, ⟨_, hg⟩), Prod.ext rfl (smul_inv_smul g p.2)⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q.1, by
          change q.1⁻¹ • q.1 • (q.2.2 : X) ∈ _
          rw [inv_smul_smul]
          exact q.2.2.2⟩
    rw [hS]
    refine ContinuousOn.union_of_isClosed (hφ.congr fun p hp ↦ hF1 p.1 p.2 hp.2) ?_
      (isClosed_univ.prod hA) hm.isClosed_range
    refine (continuousOn_iff_isClosed).2 fun C hC ↦
      ⟨m '' ((F ∘ m) ⁻¹' C), hm _ (hC.preimage hFm), ?_⟩
    ext p
    constructor
    · rintro ⟨hp, q, rfl⟩
      exact ⟨⟨q, hp, rfl⟩, q, rfl⟩
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      exact ⟨hq, hp⟩
  · intro g t x hx
    rcases (mem_isotropyIn_addClass_iff h𝔉 hH' x).1 hx with h | ⟨g', h⟩
    · rw [hF1 _ _ h, hF1 _ _ ((mem_isotropyIn_smul_iff h𝔉 g _).2 h), hφG g t x h]
    · have h1 := hF2 g' t ⟨_, h⟩
      have h2 := hF2 (g * g') t ⟨_, h⟩
      rw [mul_smul, smul_inv_smul] at h2
      rw [smul_inv_smul] at h1
      rw [h2, h1, mul_smul]

variable {f₀ f₁ : GMap G X Y}

/-- A `G`-homotopy on `X(𝔉)` extends to `X(𝔉 ∪ (H))` if its restriction to `X(𝔉)^H` extends to a
`WH`-homotopy on `X^H`, for a compact group `G`. -/
theorem IsGHomotopyOn.exists_addClass_of_compact [IsTopologicalGroup G]
    (hA : IsClosed (isotropyIn (X := X) 𝔉)) (hF : IsClosed (MulAction.fixedPoints H X))
    (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) {h : I × X → Y}
    (hh : IsGHomotopyOn f₀ f₁ 𝔉 h)
    (hex : ∀ h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y,
      ContinuousOn h' (univ ×ˢ ((↑) ⁻¹' isotropyIn (X := X) 𝔉)) →
      (∀ (w : NormalizerQuotient H) t, ∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _),
        h' (t, w • x) = w • h' (t, x)) →
      (∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _), h' (0, x) = f₀.fixed H x) →
      (∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _), h' (1, x) = f₁.fixed H x) →
      ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = f₀.fixed H x) ∧ (∀ x, F (1, x) = f₁.fixed H x) ∧
        ∀ t, ∀ x ∈ ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set _), F (t, x) = h' (t, x)) :
    ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  classical
  let h' : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y := fun p ↦
    if hp : (p.2 : X) ∈ isotropyIn (X := X) 𝔉 then
      ⟨h (p.1, p.2), hh.mem_fixedPoints p.1 hp p.2.2⟩ else f₀.fixed H p.2
  have hv (t : I) (x : MulAction.fixedPoints H X) (hx : (x : X) ∈ isotropyIn (X := X) 𝔉) :
      (h' (t, x) : Y) = h (t, x) := congrArg Subtype.val (dite_eq_left hx)
  obtain ⟨F, hF', hF0, hF1, hFh⟩ := hex h' (by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine (hh.continuousOn.comp (f := fun p : I × MulAction.fixedPoints H X ↦ (p.1, (p.2 : X)))
        (by fun_prop) fun p hp ↦ hp).congr fun p hp ↦ hv p.1 p.2 hp.2) (by
      intro w t x hx
      induction w using QuotientGroup.induction_on with | H n =>
      refine Subtype.ext ((hv t _ ((mem_isotropyIn_smul_iff h𝔉 (n : G) _).2 hx)).trans ?_)
      exact (hh.map_smul n t x hx).trans (congrArg _ (hv t x hx).symm))
    (fun x hx ↦ Subtype.ext ((hv 0 x hx).trans (hh.map_zero x hx)))
    fun x hx ↦ Subtype.ext ((hv 1 x hx).trans (hh.map_one x hx))
  obtain ⟨E, hEc, hEG, hEh, hEF⟩ := exists_glue_fixedPoints_of_compact h𝔉 hH' hA
    hF h hh.continuousOn hh.map_smul F hF'
    fun t x hx ↦ (hv t x hx).symm.trans (congrArg Subtype.val (hFh t x hx).symm)
  have hE (t : I) (f : GMap G X Y) (hf : ∀ x ∈ isotropyIn (X := X) 𝔉, h (t, x) = f.1 x)
      (hf' : ∀ x, F (t, x) = f.fixed H x) (x : X) (hx : x ∈ isotropyIn (X := X) (addClass 𝔉 H)) :
      E (t, x) = f.1 x := by
    rcases (mem_isotropyIn_addClass_iff h𝔉 hH' x).1 hx with hx' | ⟨g, hg⟩
    · exact (hEh t x hx').trans (hf x hx')
    · have h1 : g⁻¹ • x ∈ isotropyIn (X := X) (addClass 𝔉 H) :=
        (mem_isotropyIn_smul_iff (h𝔉.addClass hH') _ _).2 hx
      have h2 := hEG g t _ h1
      have h3 : E (t, g⁻¹ • x) = f.1 (g⁻¹ • x) :=
        (hEF t ⟨_, hg⟩).trans (congrArg Subtype.val (hf' ⟨_, hg⟩))
      rw [h3, ← f.2, smul_inv_smul] at h2
      exact h2
  exact ⟨E, ⟨hEc, hEG, hE 0 f₀ hh.map_zero hF0, hE 1 f₁ hh.map_one hF1⟩, hEh⟩

end TopComb
