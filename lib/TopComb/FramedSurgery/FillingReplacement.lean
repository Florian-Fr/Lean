module

public import TopComb.FramedSurgery.Filling
public import TopComb.FramedSurgery.Collar
public import TopComb.FramedSurgery.ReplacementFraming
public import TopComb.FramedSurgery.HomotopyGroups

@[expose] public section

/-!
# Framed fillings after the replacement of a tube

* `TopComb.FramedSurgery.FramedFilling.exists_replacement`: if `X` is a framed filling of `S` of
  dimension `i + l + 1`, `i, l ≥ 1`, and `φ` is a framed tube with relatively compact image, then
  `X_φ` is a framed filling of `S` with the same framed collar;
* `TopComb.FramedSurgery.FramedFilling.exists_replacement_index`: if `S` has no real cohomology in
  the two middle dimensions, then `X_φ` has the same index as `X`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric Module TopologicalSpace

open TopComb.SimplexCochains TopComb.FramedManifolds

open scoped ContDiff Manifold EuclideanSpace

namespace TopComb.FramedSurgery

section Homology

variable {E X Y S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [T2Space X] [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace S]
  {i l : ℕ} {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → X} {h : IsSphereTube (E := E) φ}
  {s₁ : h.compl → Y} {s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Y}

/-- **Classes that vanish in** `X` **vanish in** `X_φ`: let `j : S → X ∖ φ(Sⁱ × 0)`, and let the
image of `u ∈ H_{i+l}(S; ℤ)` in `X` vanish. Then its image in `X_φ` vanishes. -/
theorem IsReplacement.homMap_left_eq_zero (r : IsReplacement h s₁ s₂) (hi : i ≠ 0)
    (j : C(S, h.compl)) (u : AbsHomology S (i + l)) (hu : homMap (h.val.comp j) (i + l) u = 0) :
    homMap (r.left.comp j) (i + l) u = 0 := by
  let U : Set X := h.compl
  have hUV : U ∪ range φ = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ range φ
    · exact .inr hx
    · exact .inl (h.mem_compl_of_notMem_range hx)
  have hm : ∀ x : (U ∩ range φ : Set X), s₁ ⟨x, x.2.1⟩ ∈ range s₂ := by
    rintro ⟨_, hx, p, rfl⟩
    exact ⟨polarMap i l p, ((r.eq_iff _ _).2 ⟨p, h.apply_mem_compl.1 hx, rfl, rfl⟩).symm⟩
  let e := r.isOpenEmbedding_right.isEmbedding.toHomeomorph
  let g : C((U ∩ range φ : Set X), EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l) :=
    ⟨fun x ↦ e.symm ⟨s₁ ⟨x, x.2.1⟩, hm x⟩, e.symm.continuous.comp
      ((r.isOpenEmbedding_left.continuous.comp (by fun_prop)).subtype_mk _)⟩
  rw [homMap_comp]
  refine homMap_eq_zero_of_cover h.compl.isOpen h.isOpenEmbedding.isOpen_range hUV
    (homMap j (i + l) u) ?_ r.left g ⟨s₂, r.isOpenEmbedding_right.continuous⟩
    (homology_prod_sphere_eq_zero (by omega) (by omega)) ?_
  · exact (homMap_comp h.val j (i + l) u).symm.trans hu
  · exact ContinuousMap.ext fun x ↦
      (congrArg Subtype.val (e.apply_symm_apply ⟨s₁ ⟨x, x.2.1⟩, hm x⟩)).symm

end Homology

section Frame

variable {E F H X Y S V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace S]
  [ChartedSpace H S] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Framings that are equal over an open subset `U`, in the coordinates of two collars that are
equal over `U`. -/
theorem frame_eq_of_lift {U : Opens X} {s : U → Y} {c : OpenCollar X S} {c' : OpenCollar Y S}
    {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W}
    {θ' : ∀ x : Y, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} {q : ℝ × S} {g : ℝ × S → U}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) g q)
    (hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) s (g q))
    (h₁ : ∀ᶠ p in 𝓝 q, c.param p = g p) (h₂ : ∀ᶠ p in 𝓝 q, c'.param p = s (g p))
    (hθ : ∀ (ξ : E) (v : V), θ' (s (g q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s (g q) ξ, v) =
      θ (g q) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → X) (g q) ξ, v)) :
    c'.frame J θ' q = c.frame J θ q := by
  have hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → X) (g q) :=
    (contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero
  have t₁ : ∀ (x x' : X) (η η' : E) (v : V), x = x' → η = η' → θ x (η, v) = θ x' (η', v) := by
    rintro _ _ _ _ v rfl rfl; rfl
  have t₂ : ∀ (x x' : Y) (η η' : E) (v : V), x = x' → η = η' → θ' x (η, v) = θ' x' (η', v) := by
    rintro _ _ _ _ v rfl rfl; rfl
  have k₁ : ∀ z : ℝ × F, (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c.param q z : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → X) (g q)
        (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) g q z) := fun z ↦ by
    have h3 := mfderiv_comp q hv hg
    exact (DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (f := Subtype.val ∘ g) h₁) z).trans
      (DFunLike.congr_fun h3 z)
  have k₂ : ∀ z : ℝ × F, (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) c'.param q z : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s (g q) (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) g q z) := fun z ↦ by
    have h3 := mfderiv_comp q hs hg
    exact (DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (f := s ∘ g) h₂) z).trans
      (DFunLike.congr_fun h3 z)
  refine LinearMap.ext fun ⟨z, v⟩ ↦ ?_
  rw [OpenCollar.frame_apply, OpenCollar.frame_apply]
  exact ((t₂ _ _ _ _ v h₂.self_of_nhds (k₂ z)).trans (hθ _ v)).trans
    (t₁ _ _ _ _ v h₁.self_of_nhds (k₁ z)).symm

end Frame

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {i l : ℕ}
  {u : AbsHomology S (i + l)} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V]

/-- **The replacement of a framed tube in a framed filling.** Let `X` be a framed filling of `S` of
dimension `i + l + 1`, `i ≠ 0`, and let `φ : Sⁱ × ℝˡ⁺¹ → X` be a framed tube whose image lies in a
compact set. Then there is a framed filling of `S` whose manifold is `X_φ`; its framing agrees with
the framing of `X` on a collar. -/
theorem FramedFilling.exists_replacement (P : FramedFilling J u V W) (hi : i ≠ 0)
    {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → P.carrier}
    (h : IsSphereTube (E := EuclideanSpace ℝ (Fin (i + l + 1))) φ) (hφ : IsFramedTube φ P.framing)
    {K : Set P.carrier} (hK : IsCompact K) (hφK : range φ ⊆ K) :
    ∃ (Q : FramedFilling J u V W) (s₁ : h.compl → Q.carrier)
      (s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Q.carrier),
      IsReplacement h s₁ s₂ ∧ Q.Agree P := by
  let c := P.collar
  obtain ⟨ε, hε, hεc, hεK⟩ : ∃ ε, 0 < ε ∧ ε ≤ c.size ∧ ∀ p, ε ≤ c.dist (φ p) := by
    have hne : K.Nonempty := ⟨φ (basePoint i, 0), hφK ⟨_, rfl⟩⟩
    obtain ⟨x, -, hx⟩ := hK.exists_isMinOn hne c.continuous_dist.continuousOn
    exact ⟨min (c.dist x) c.size, lt_min (c.dist_pos x) c.size_pos, min_le_right _ _,
      fun p ↦ (min_le_left _ _).trans (hx (hφK ⟨p, rfl⟩))⟩
  obtain ⟨Y, tY, cY, s₁, s₂, hT, mY, hsc, r⟩ := h.exists_replacement (by simp)
  have := hsc inferInstance
  obtain ⟨c', hc', hc's, -, -, hpar⟩ := r.exists_collar c P.isSmooth hε hεc hεK
  obtain ⟨θ', hθ', hag⟩ := r.exists_framing P.isFraming hφ
  have hc₂ : 0 < c'.size / 2 ∧ c'.size / 2 < ε := by rw [hc']; exact ⟨half_pos hε, half_lt_self hε⟩
  have hz : homMap c'.slice (i + l) u = 0 := by
    have hm : ∀ y, (P.shrink hε hεc).collar.slice y ∈ h.compl := fun y ↦
      (hpar (ε / 2) y (half_pos hε) (half_lt_self hε)).1
    let j : C(S, h.compl) := ⟨fun y ↦ ⟨_, hm y⟩,
      (P.shrink hε hεc).collar.slice.continuous.subtype_mk _⟩
    have h1 := r.homMap_left_eq_zero hi j u (P.shrink hε hεc).homMap_slice
    have h2 : c'.slice = r.left.comp j := ContinuousMap.ext fun y ↦ by
      obtain ⟨hx, h3⟩ := hpar (ε / 2) y (half_pos hε) (half_lt_self hε)
      change c'.param (c'.size / 2, y) = _
      rw [hc', h3]
      rfl
    rw [h2, h1]
  let Q : FramedFilling J u V W :=
    { carrier := Y
      collar := c'
      isSmooth := hc's
      framing := θ'
      isFraming := hθ'
      homMap_slice := hz }
  refine ⟨Q, s₁, s₂, r, ε, hε, hc'.ge, hεc, fun t y h0 h1 ↦ ?_⟩
  classical
  let g : ℝ × S → h.compl := fun q ↦
    if hx : c.param q ∈ h.compl then ⟨c.param q, hx⟩ else h.nonempty_compl.some
  have ho : IsOpen {q : ℝ × S | 0 < q.1 ∧ q.1 < ε} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have g₁ : ∀ q : ℝ × S, 0 < q.1 ∧ q.1 < ε → c.param q = g q ∧ c'.param q = s₁ (g q) := by
    rintro ⟨t, y⟩ hq
    obtain ⟨hx, h3⟩ := hpar t y hq.1 hq.2
    have h4 : g (t, y) = ⟨c.param (t, y), hx⟩ := dite_eq_left hx
    exact ⟨(congrArg Subtype.val h4).symm, h3.trans (congrArg s₁ h4).symm⟩
  have hn : ∀ᶠ q in 𝓝 (t, y), 0 < q.1 ∧ q.1 < ε := ho.mem_nhds (x := (t, y)) ⟨h0, h1⟩
  have hgd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, EuclideanSpace ℝ (Fin (i + l + 1))) g
      (t, y) := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    refine (TauCeti.ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have hcs : IsOpen {q : ℝ × S | 0 < q.1 ∧ q.1 < c.size} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)
    exact (P.isSmooth.param.contMDiffAt (hcs.mem_nhds (x := (t, y))
      ⟨h0, h1.trans_le hεc⟩)).congr_of_eventuallyEq (hn.mono fun q hq ↦ (g₁ q hq).1.symm)
  refine frame_eq_of_lift hgd ((r.isLocalDiffeomorph_left _).contMDiffAt.mdifferentiableAt
    (by simp)) (hn.mono fun q hq ↦ (g₁ q hq).1) (hn.mono fun q hq ↦ (g₁ q hq).2)
    (hag _ fun p hp ↦ ?_)
  refine absurd (hεK p) (not_le.2 ?_)
  rw [hp, ← (g₁ (t, y) ⟨h0, h1⟩).1, c.dist_param t y h0 (h1.trans_le hεc)]
  exact h1

/-- **The index of the replacement.** In `TopComb.FramedSurgery.FramedFilling.exists_replacement`
let `i + l + 1 = 2 k` with `k` even, and let `H^{k-1}(S; ℝ) = Hᵏ(S; ℝ) = 0`. Then the filling `X_φ`
has the same index as `X`. -/
theorem FramedFilling.exists_replacement_index [IsManifold J ∞ S] [Nonempty S] [Nontrivial V]
    [FiniteDimensional ℝ W] (P : FramedFilling J u V W) (hi : i ≠ 0)
    {φ : UnitSphere i × EuclideanSpace ℝ (Fin (l + 1)) → P.carrier}
    (h : IsSphereTube (E := EuclideanSpace ℝ (Fin (i + l + 1))) φ) (hφ : IsFramedTube φ P.framing)
    {K : Set P.carrier} (hK : IsCompact K) (hφK : range φ ⊆ K) {j k : ℕ} (hj : j + 1 = k)
    (hk : k + k = i + l + 1) (he : Even k) (S₁ : Subsingleton (AbsH ℝ S j))
    (S₂ : Subsingleton (AbsH ℝ S k)) :
    ∃ (Q : FramedFilling J u V W) (s₁ : h.compl → Q.carrier)
      (s₂ : EuclideanSpace ℝ (Fin (i + 1)) × UnitSphere l → Q.carrier),
      IsReplacement h s₁ s₂ ∧ Q.Agree P ∧ Q.index hk = P.index hk := by
  obtain ⟨Q, s₁, s₂, r, hQ⟩ := P.exists_replacement hi h hφ hK hφK
  exact ⟨Q, s₁, s₂, r, hQ, Q.index_eq_index P hQ hj hk he S₁ S₂⟩

end TopComb.FramedSurgery
