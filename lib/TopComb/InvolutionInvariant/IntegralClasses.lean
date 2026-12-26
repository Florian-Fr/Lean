module

public import TopComb.InvolutionInvariant.InducedOrientations
public import TopComb.InvolutionInvariant.ChartValues
public import TopComb.NormalFieldCuts.InteriorOrientation
public import TopComb.Index.EquivHopf.OrientationGlue

@[expose] public section

/-!
# Integral classes with given signs

Let `Y` be a closed manifold of dimension `d` and `φ` a functional on `Hᵈ(Y; ℝ)` that is not zero on
the images of the nonzero classes of `Hᵈ(Y, Y ∖ y; ℝ)`, for each point `y`. Then there is a class
`u ∈ H_d(Y; ℤ)` that is a local orientation at each point and whose evaluation has the signs of `φ`
(`TopComb.InvolutionInvariant.exists_absHomology_of_functional`). The local orientations with the
signs of `φ` agree along each chart, because the values of `φ` on the classes of two points of a
chart are equal.
-/

noncomputable section

open CategoryTheory Limits Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature
open TopComb.EquivHopf TopComb.NormalFieldCuts TopComb.SimplexCochains

namespace TopComb.InvolutionInvariant

variable {Y G : Type} [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [ChartedSpace G Y] {n : ℕ}

/-- The class `w` has the signs of the functional `μ`. -/
def IsPositiveFor {X : Type} [TopologicalSpace X] {A : Set X} (w : PairHomology X A (n + 1))
    (μ : PairH ℝ X A (n + 1) →ₗ[ℝ] ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ α, pairEval w α = c * μ α

theorem pairEval_neg {X : Type} [TopologicalSpace X] {A : Set X} (w : PairHomology X A (n + 1))
    (α : PairH ℝ X A (n + 1)) : pairEval (-w) α = -pairEval w α := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := ℝ) (M := ModuleCat.of ℝ ℝ) α
  obtain ⟨s, hs⟩ := exists_isChainOf w
  exact (pairEval_eq hφ (isChainOf_neg hs)).trans ((map_neg (chainValue φ).hom s).trans
    (congrArg Neg.neg (pairEval_eq hφ hs).symm))

variable (G) in
include G in
/-- A generator `w` or its negative has the signs of a given nonzero functional. -/
theorem isPositiveFor_or_neg (hn : finrank ℝ G = n + 1) {y : Y} {w : PairHomology Y {y}ᶜ (n + 1)}
    (hw : IsLocalOrientation y (n + 1) w) {μ : PairH ℝ Y {y}ᶜ (n + 1) →ₗ[ℝ] ℝ}
    (hμ : ∀ α, α ≠ 0 → μ α ≠ 0) : IsPositiveFor w μ ∨ IsPositiveFor (-w) μ := by
  obtain ⟨α, φ, hφ, hα⟩ := exists_dual G hn hw
  obtain ⟨s, hs⟩ := exists_isChainOf w
  have h₁ : pairEval w α = 1 := (pairEval_eq hφ hs).trans (hα s hs)
  have hα₀ : α ≠ 0 := fun h ↦ zero_ne_one ((map_zero (pairEval w)).symm.trans (h ▸ h₁))
  have key (β) : pairEval w β = (μ α)⁻¹ * μ β := by
    obtain ⟨c, rfl⟩ := exists_eq_smul_of_ne_zero G hn hα₀ β
    rw [map_smul, h₁, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_left_comm,
      inv_mul_cancel₀ (hμ α hα₀), mul_one]
  rcases (inv_ne_zero (hμ α hα₀)).lt_or_gt with h | h
  · exact .inr ⟨-(μ α)⁻¹, neg_pos.2 h, fun β ↦ by rw [pairEval_neg, key, neg_mul]⟩
  · exact .inl ⟨_, h, key⟩

variable (G) in
include G in
/-- Two generators of the local homology agree up to the sign. -/
theorem localOrientation_eq_or_eq_neg {d : ℕ} (hG : finrank ℝ G = d) {y : Y}
    {w w' : PairHomology Y {y}ᶜ d} (hw : IsLocalOrientation y d w)
    (hw' : IsLocalOrientation y d w') : w' = w ∨ w' = -w := by
  subst hG
  exact IsLocalOrientation.eq_or_eq_neg (singularHomologyComplSingletonFinrankIso _
    (chartAt G y) (mem_chart_source G y)) hw hw'

variable (G) in
include G in
/-- Two generators with the signs of the same functional are equal. -/
theorem IsPositiveFor.eq (hn : finrank ℝ G = n + 1) {y : Y} {w w' : PairHomology Y {y}ᶜ (n + 1)}
    (hw : IsLocalOrientation y (n + 1) w) (hw' : IsLocalOrientation y (n + 1) w')
    {μ : PairH ℝ Y {y}ᶜ (n + 1) →ₗ[ℝ] ℝ} (h : IsPositiveFor w μ) (h' : IsPositiveFor w' μ) :
    w = w' := by
  obtain ⟨α, φ, hφ, hα⟩ := exists_dual G hn hw
  obtain ⟨s, hs⟩ := exists_isChainOf w
  have h₁ : pairEval w α = 1 := (pairEval_eq hφ hs).trans (hα s hs)
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ((localOrientation_eq_or_eq_neg G hn hw hw').resolve_right fun h₂ ↦ ?_).symm
  have h₃ := h' α
  rw [h₂, pairEval_neg, h₁] at h₃
  have h₄ := h α
  rw [h₁] at h₄
  have h₅ : 0 < μ α := pos_of_mul_pos_right (h₄ ▸ one_pos) hc.le
  nlinarith

/-- **Constant signs on a vector space.** Two orientation families of `G` have the same signs at
all points, if they have the same signs at `0`. -/
theorem pos_of_pos (hn : finrank ℝ G = n + 1) {μ μ' : ∀ x : G, PairH ℝ G {x}ᶜ (n + 1) →ₗ[ℝ] ℝ}
    (hμ : IsOrientationFamily μ) (hμ' : IsOrientationFamily μ') {c c' : ℝ} {x : G} (hc : 0 < c)
    (h : ∀ α, μ 0 α = c * μ' 0 α) (h' : ∀ α, μ x α = c' * μ' x α) : 0 < c' := by
  let A := ContinuousLinearEquiv.refl ℝ G
  have key {ν : ∀ x : G, PairH ℝ G {x}ᶜ (n + 1) →ₗ[ℝ] ℝ} (hν : IsOrientationFamily ν)
      (Λ : PairH ℝ G {0}ᶜ (n + 1)) : chartValue 𝓘(ℝ, G) (ν 0) (pairPull (A : C(G, G))
        (mapsTo_equiv A) _ Λ) = chartValue 𝓘(ℝ, G) (ν x) (pairPull (A : C(G, G))
        (mapsTo_equiv A) _ Λ) := by
    have hd (z v : G) : mvfderiv 𝓘(ℝ, G) (id : G → G) z v = A v := by
      rw [mvfderiv, mfderiv_id]
      rfl
    exact chartValue_eq_of_convex (I := 𝓘(ℝ, G)) hν isOpen_univ (κ := id) (injOn_id _)
      (K := segment ℝ (0 : G) x) (by
        rw [segment_eq_image]
        exact isCompact_Icc.image (by fun_prop)) (subset_univ _)
      (by simpa using convex_segment (0 : G) x) continuousOn_id
      (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x) BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint contMDiffAt_id contMDiffAt_id (hd 0) (hd x) Λ
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := G) (E := G) hn
  obtain ⟨α, φ, hφ, hα⟩ := exists_dual G hn (o 0).property
  obtain ⟨s, hs⟩ := exists_isChainOf (o 0).val
  have h₁ : pairEval (o 0).val α = 1 := (pairEval_eq hφ hs).trans (hα s hs)
  have hα₀ : pairPull (A : C(G, G)) (mapsTo_equiv A) _ α ≠ 0 := fun h ↦ zero_ne_one
    ((map_zero (pairEval (o 0).val)).symm.trans
      ((congrArg _ (((pairPull_id _ _ α).symm.trans h).symm)).trans h₁))
  have h₀ := chartValue_ne_zero (I := 𝓘(ℝ, G)) BoundarylessManifold.isInteriorPoint
    (hμ'.ne_zero 0) hα₀
  have hs₁ : chartValue 𝓘(ℝ, G) (μ 0) (pairPull (A : C(G, G)) (mapsTo_equiv A) _ α) =
    c * chartValue 𝓘(ℝ, G) (μ' 0) (pairPull (A : C(G, G)) (mapsTo_equiv A) _ α) := h _
  have hs₂ : chartValue 𝓘(ℝ, G) (μ x) (pairPull (A : C(G, G)) (mapsTo_equiv A) _ α) =
    c' * chartValue 𝓘(ℝ, G) (μ' x) (pairPull (A : C(G, G)) (mapsTo_equiv A) _ α) := h' _
  rw [← key hμ, ← key hμ', hs₁] at hs₂
  exact mul_right_cancel₀ h₀ hs₂ ▸ hc

/-- **The orientation of an orientation family.** -/
theorem exists_orientation_of_family (hn : finrank ℝ G = n + 1)
    {μ : ∀ y : Y, PairH ℝ Y {y}ᶜ (n + 1) →ₗ[ℝ] ℝ} (hμ : IsOrientationFamily μ) :
    ∃ o : HomologicalOrientation Y G (n + 1), ∀ y, IsPositiveFor (o y).val (μ y) := by
  obtain ⟨o₁⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := G) (E := G) hn
  -- the local orientations with the signs of `μ`
  have h₁ (y : Y) : ∃ z : LocalOrientation Y y (n + 1), IsPositiveFor z.val (μ y) := by
    obtain ⟨f, hf, rfl⟩ := exists_isOpenEmbedding_model (G := G) y
    let z := hf.localOrientationEquiv 0 (n + 1) (o₁ 0)
    rcases isPositiveFor_or_neg G hn z.property (hμ.ne_zero _) with h | h
    · exact ⟨z, h⟩
    · exact ⟨-z, by rwa [LocalOrientation.coe_neg]⟩
  choose z hz using h₁
  suffices h : ∀ y : Y, ∃ (f : C(G, Y)) (hf : IsOpenEmbedding f)
      (o : HomologicalOrientation G G (n + 1)),
      y ∈ range f ∧ ∀ x, hf.localOrientationEquiv x _ (o x) = z (f x) by
    obtain ⟨o, ho⟩ := exists_orientation_of_local z h
    exact ⟨o, fun y ↦ ho y ▸ hz y⟩
  intro y
  obtain ⟨f, hf, hf₀⟩ := exists_isOpenEmbedding_model (G := G) y
  -- the family on the vector space
  have hfm (x : G) : MapsTo f {x}ᶜ {f x}ᶜ := mapsTo_compl_singleton hf.injective x
  have hfK {K : Set G} (hK : IsCompact K) :
      Bijective (pairPull (k := ℝ) f (fun x (hx : x ∈ Kᶜ) ↦ (hf.injective.mem_set_image.not.2 hx :
        f x ∈ (f '' K)ᶜ)) (n + 1)) :=
    bijective_pairPull_of_isOpenEmbedding hf (hK.image f.continuous).isClosed
      (image_subset_range _ _) _ (fun x hx h ↦ hx ⟨x, h, rfl⟩) _
  have hfb (x : G) : Bijective (pairPull (k := ℝ) f (hfm x) (n + 1)) :=
    bijective_pairPull_of_isOpenEmbedding hf isClosed_singleton
      (singleton_subset_iff.2 (mem_range_self x)) _ (fun x' hx h ↦ hx (congrArg f h)) _
  let ν (x : G) : PairH ℝ G {x}ᶜ (n + 1) →ₗ[ℝ] ℝ :=
    μ (f x) ∘ₗ (LinearEquiv.ofBijective _ (hfb x)).symm.toLinearMap
  have hνμ (x : G) (a) : ν x (pairPull f (hfm x) _ a) = μ (f x) a :=
    congrArg (μ (f x)) ((LinearEquiv.ofBijective _ (hfb x)).symm_apply_apply a)
  have hν : IsOrientationFamily ν := by
    refine ⟨fun K hK ↦ ?_, fun x a ha h ↦ ?_⟩
    · obtain ⟨ν₀, hν₀⟩ := hμ.exists_isCompact _ (hK.image f.continuous)
      refine ⟨ν₀ ∘ₗ (LinearEquiv.ofBijective _ (hfK hK)).symm.toLinearMap, fun x hx a ↦ ?_⟩
      obtain ⟨a, rfl⟩ := (hfb x).2 a
      rw [hνμ, ← hν₀ _ (mem_image_of_mem f hx)]
      refine congrArg ν₀ ((LinearEquiv.symm_apply_eq _).2 ?_)
      exact (res_pairPull _ _ _ _ _).trans (pairPull_res _ _ _ _ _).symm
    · obtain ⟨a, rfl⟩ := (hfb x).2 a
      rw [hνμ] at h
      exact hμ.ne_zero _ a (fun h₀ ↦ ha (by rw [h₀, map_zero])) h
  -- the orientation of the chart
  have hf' (o' : HomologicalOrientation G G (n + 1)) (x : G)
      (h : IsPositiveFor (o' x).val (ν x)) : hf.localOrientationEquiv x _ (o' x) = z (f x) := by
    refine Subtype.ext (IsPositiveFor.eq G hn (Subtype.property _) (Subtype.property _) ?_ (hz _))
    obtain ⟨c, hc, h⟩ := h
    refine ⟨c, hc, fun α ↦ ?_⟩
    rw [← pairPush_localOrientation hf x, ← hνμ, ← h]
    exact (pairEval_pairPull _ _ _ α).symm
  have hpos (o' : HomologicalOrientation G G (n + 1)) (h : IsPositiveFor (o' 0).val (ν 0)) (x : G) :
      IsPositiveFor (o' x).val (ν x) := by
    obtain ⟨c, hc, h⟩ := h
    rcases isPositiveFor_or_neg G hn (o' x).property (hν.ne_zero _) with h' | ⟨c', hc', h'⟩
    · exact h'
    · have h₂ := pos_of_pos (c' := -c') (x := x) hn (isOrientationFamily_pointFunctional o' hn) hν
        hc (fun α ↦ (pointFunctional_eq o' hn _ α).trans (h α)) fun α ↦ by
          rw [pointFunctional_eq, neg_mul, ← h', pairEval_neg, neg_neg]
      linarith
  rcases isPositiveFor_or_neg G hn (o₁ 0).property (hν.ne_zero _) with h | h
  · exact ⟨f, hf, o₁, ⟨0, hf₀⟩, fun x ↦ hf' o₁ x (hpos o₁ h x)⟩
  · exact ⟨f, hf, -o₁, ⟨0, hf₀⟩, fun x ↦ hf' _ x (hpos _ (by
      rwa [HomologicalOrientation.neg_apply, LocalOrientation.coe_neg]) x)⟩

/-- On a manifold of dimension zero each family of local orientations is an orientation. -/
theorem exists_orientation_of_finrank_eq_zero (hG : finrank ℝ G = 0)
    (z : ∀ y : Y, LocalOrientation Y y 0) :
    ∃ o : HomologicalOrientation Y G 0, ∀ y, o y = z y := by
  have : Subsingleton G := finrank_zero_iff.1 hG
  obtain ⟨o₁⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := G) (E := G) hG
  refine exists_orientation_of_local z fun y ↦ ?_
  obtain ⟨f, hf, rfl⟩ := exists_isOpenEmbedding_model (G := G) y
  rcases localOrientation_eq_or_eq_neg G hG (hf.localOrientationEquiv 0 0 (o₁ 0)).property
    (z (f 0)).property with h | h
  · exact ⟨f, hf, o₁, mem_range_self 0, fun x ↦ Subsingleton.elim 0 x ▸ Subtype.ext h.symm⟩
  · refine ⟨f, hf, -o₁, mem_range_self 0, fun x ↦ Subsingleton.elim 0 x ▸ Subtype.ext ?_⟩
    rw [HomologicalOrientation.neg_apply, IsOpenEmbedding.localOrientationEquiv_neg,
      LocalOrientation.coe_neg, h]

/-- **Integral classes with given signs.** Let `φ` be a functional on `Hᵈ(Y; ℝ)`, for a closed
`d`-manifold `Y`, that is not zero on the images of the nonzero classes of `Hᵈ(Y, Y ∖ y; ℝ)`. Then
there is a class `u ∈ H_d(Y; ℤ)` that is a local orientation at each point and has the signs of
`φ`. -/
theorem exists_absHomology_of_functional [CompactSpace Y] {d : ℕ} (hG : finrank ℝ G = d)
    (φ : AbsH ℝ Y d →ₗ[ℝ] ℝ) (hφ : ∀ (y : Y) (α : PairH ℝ Y {y}ᶜ d), α ≠ 0 → φ (toAbs _ d α) ≠ 0) :
    ∃ u : AbsHomology Y d, ∀ y : Y, IsLocalOrientation y d (toLocal y u) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ α : PairH ℝ Y {y}ᶜ d, φ (toAbs _ d α) = c * absEval u (toAbs _ d α) := by
  cases d with
  | zero =>
    have h₁ (y : Y) : ∃ z : LocalOrientation Y y 0, ∀ u : AbsHomology Y 0, toLocal y u = z.val →
        ∃ c : ℝ, 0 < c ∧ ∀ α : PairH ℝ Y {y}ᶜ 0, φ (toAbs _ 0 α) = c * absEval u (toAbs _ 0 α) := by
      obtain ⟨o₁⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := G) (E := G) hG
      obtain ⟨f, hf, rfl⟩ := exists_isOpenEmbedding_model (G := G) y
      let z := hf.localOrientationEquiv 0 0 (o₁ 0)
      obtain ⟨α, ψ, hψ, hα⟩ := exists_dual G hG z.property
      obtain ⟨s, hs⟩ := exists_isChainOf z.val
      have hα₀ : α ≠ 0 := fun h₀ ↦ by
        have h₁ : ψ = 0 := hψ.represents.eq_zero_iff.1
          ((congrArg (toAbs _ 0) h₀).trans (map_zero _))
        have h₂ := hα s hs
        rw [h₁] at h₂
        unfold chainValue at h₂
        rw [map_zero, comp_zero] at h₂
        exact zero_ne_one h₂
      have key (e : ℝ) (he : e * e = 1) (u : AbsHomology Y 0)
          (h : absEval u (toAbs _ 0 α) = e) (hc : 0 < e * φ (toAbs _ 0 α)) :
          ∃ c : ℝ, 0 < c ∧ ∀ β : PairH ℝ Y {f 0}ᶜ 0,
            φ (toAbs _ 0 β) = c * absEval u (toAbs _ 0 β) := by
        refine ⟨_, hc, fun β ↦ ?_⟩
        obtain ⟨c, rfl⟩ := exists_eq_smul_of_ne_zero G hG hα₀ β
        simp only [map_smul, h, smul_eq_mul]
        linear_combination (-c * φ (toAbs _ 0 α)) * he
      rcases (hφ _ α hα₀).lt_or_gt with h | h
      · refine ⟨-z, fun u hu ↦ key (-1) (by norm_num) u ?_ (by linarith)⟩
        exact (absEval_toAbs hψ (hu ▸ isChainOf_neg hs)).trans
          ((map_neg (chainValue ψ).hom s).trans (congrArg Neg.neg (hα s hs)))
      · exact ⟨z, fun u hu ↦ key 1 (by norm_num) u
          ((absEval_toAbs hψ (hu ▸ hs)).trans (hα s hs)) (by linarith)⟩
    choose z hz using h₁
    obtain ⟨o, ho⟩ := exists_orientation_of_finrank_eq_zero hG z
    have h₂ (y : Y) : toLocal y (o.fundamentalClass hG) = (z y).val :=
      (o.singularHomologyToLocalHomology_fundamentalClass hG y).trans (congrArg _ (ho y))
    exact ⟨o.fundamentalClass hG, fun y ↦ ⟨h₂ y ▸ (z y).property, hz y _ (h₂ y)⟩⟩
  | succ n =>
    obtain ⟨o, ho⟩ := exists_orientation_of_family (Y := Y) hG (μ := fun y ↦ φ ∘ₗ toAbs _ _)
      ⟨fun K _ ↦ ⟨φ ∘ₗ toAbs _ _, fun x _ a ↦ congrArg φ (toAbs_res _ _ a)⟩, hφ⟩
    have h₂ (y : Y) : toLocal y (o.fundamentalClass hG) = (o y).val :=
      o.singularHomologyToLocalHomology_fundamentalClass hG y
    refine ⟨o.fundamentalClass hG, fun y ↦ ⟨h₂ y ▸ (o y).property, ?_⟩⟩
    obtain ⟨c, hc, h⟩ := ho y
    refine ⟨c⁻¹, inv_pos.2 hc, fun α ↦ ?_⟩
    rw [absEval_toAbs_eq_pairEval, h₂, h, inv_mul_cancel_left₀ hc.ne']
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : M → M} {ξ : ∀ x : M, TangentSpace I x} {Z : Set M} {r d m : ℕ}
  {w : PairHomology M (I.boundary M) (m + 1)} {h : d + (r + r) = m + 1}

variable (G) in
include G in
/-- **Existence of the induced orientation**, for a zero set with a functional that has the signs of
the induced orientation and is not zero on the nonzero classes of the points. -/
theorem HasInducedSigns.exists_isInducedOrientation [ChartedSpace G Z] [CompactSpace Z]
    (hG : finrank ℝ G = d) {φ : AbsH ℝ Z d →ₗ[ℝ] ℝ} (hφ : HasInducedSigns T ξ w h φ)
    (hφ₀ : ∀ (y : Z) (α : PairH ℝ Z {y}ᶜ d), α ≠ 0 → φ (toAbs _ d α) ≠ 0) :
    ∃ u : AbsHomology Z d, IsInducedOrientation T ξ w h u := by
  obtain ⟨u, hu⟩ := exists_absHomology_of_functional hG φ hφ₀
  refine ⟨u, fun y ↦ (hu y).1, fun y ↦ ?_⟩
  obtain ⟨D, hy, Θ, c, hΘ, hc, hD⟩ := hφ y
  obtain ⟨c', hc', h'⟩ := (hu y).2
  exact ⟨D, hy, Θ, c * c', hΘ, mul_pos hc hc', fun α ↦ by rw [hD, h', mul_assoc]⟩

end TopComb.InvolutionInvariant
