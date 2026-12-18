module

public import TopComb.Cech.OrientationCovering
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.TubesSlices
public import TopComb.TransformationGroups.TubeExistence

/-!
# Orientability of principal and special exceptional orbits

Bredon, *Introduction to Compact Transformation Groups*, Proposition IV.3.11 (p. 185): for a
compact group `G` acting on an orientable manifold `M`, principal orbits are orientable, and when
the principal orbits are connected, special exceptional orbits are not orientable.

Let `S` be a slice at `x` with `S ≅ ℝᵐ` and `K = G_x`. For a subgroup `H ⊆ K` acting trivially on
`S` the map `Ψ : G/H × S → M`, `(gH, s) ↦ g • s` (`TopComb.sliceQuotientMap`), is continuous and
open, and two points have the same image iff they differ by an element of `K`
(`TopComb.IsSlice.exists_of_sliceQuotientMap_eq`).

* If `K` acts trivially on `S`, then `Ψ : G/K × S → M` is an open embedding, so `G/K × ℝᵐ` is
  orientable with `M` and `G/K ≅ G(x)` is orientable
  (`TopComb.isOrientable_orbit_of_isSlice`).
* If `K/H` has order two and its nontrivial element `k₀` acts on `S ≅ ℝᵐ` by an orthogonal
  reflection `r`, then `Ψ` is a local homeomorphism with `Ψ ∘ σ = Ψ` for the involution
  `σ(gH, s) = (g k₀⁻¹ H, k₀ s)`, and it embeds `G/H × S₊` for the open half-space `S₊`. When
  `G/H` is connected, `σ` acts trivially on `Ȟⁿ((G/H × S)⁺, ∞; R)` (`M` is orientable), and so
  does `τ × id`, `τ(gH) = g k₀⁻¹ H`, when `G/K` is orientable (`G/H × S → G/K × S` is a local
  homeomorphism), while `id × r` acts by `−1`. As `Ȟⁿ((G/H × S)⁺, ∞; R) ≅ R`, this forces
  `2 = 0` in `R` (`TopComb.not_isOrientable_orbit_of_isSlice`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function
open scoped RealInnerProductSpace OnePoint

namespace TopComb

universe u v

/-! ### Local homeomorphisms -/

section LocalHomeomorph

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Restrictions of open maps to open sets of injectivity are open embeddings.** -/
theorem isOpenEmbedding_domRestrict_of_injOn {f : Y → Z} (hf : Continuous f) (hfo : IsOpenMap f)
    {W : Set Y} (hW : IsOpen W) (hinj : InjOn f W) : IsOpenEmbedding (W.domRestrict f) :=
  .of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val)
    (fun a b hab => Subtype.ext (hinj a.2 b.2 hab)) (hfo.comp hW.isOpenMap_subtype_val)

/-- **Local homeomorphisms pull back local Euclideanity**: if every point of `Y` has an open
neighbourhood on which `π : Y → Z` is an open embedding and `Z` is locally Euclidean of
dimension `n`, then so is `Y`. -/
theorem Cech.IsLocallyEuclidean.of_isOpenEmbedding_domRestrict {n : ℕ} {π : Y → Z}
    (hπ : ∀ y, ∃ D : Set Y, IsOpen D ∧ y ∈ D ∧ IsOpenEmbedding (D.domRestrict π))
    (hZ : Cech.IsLocallyEuclidean n Z) : Cech.IsLocallyEuclidean n Y :=
  Cech.isLocallyEuclidean_iff.2 fun y => by
    obtain ⟨D, hD, hy, hπD⟩ := hπ y
    have h1 : IsLocallyEuclideanAt (⟨y, hy⟩ : D) n :=
      IsLocallyEuclideanAt.of_map hπD (Cech.isLocallyEuclidean_iff.1 hZ (π y))
    exact h1.map hD.isOpenEmbedding_subtypeVal

/-- **Products of local homeomorphisms with the identity are local homeomorphisms.** -/
theorem exists_isOpenEmbedding_domRestrict_prodMap {W : Type*} [TopologicalSpace W] {π : Y → Z}
    (hπ : ∀ y, ∃ D : Set Y, IsOpen D ∧ y ∈ D ∧ IsOpenEmbedding (D.domRestrict π))
    (p : Y × W) :
    ∃ D : Set (Y × W), IsOpen D ∧ p ∈ D ∧ IsOpenEmbedding (D.domRestrict (Prod.map π id)) := by
  obtain ⟨D, hD, hy, hπD⟩ := hπ p.1
  refine ⟨D ×ˢ univ, hD.prod isOpen_univ, ⟨hy, mem_univ _⟩, ?_⟩
  let e : (D ×ˢ (univ : Set W) : Set (Y × W)) ≃ₜ D × W :=
    (Homeomorph.Set.prod D univ).trans ((Homeomorph.refl D).prodCongr (Homeomorph.Set.univ W))
  have : (D ×ˢ (univ : Set W)).domRestrict (Prod.map π id) = Prod.map (D.domRestrict π) id ∘ e :=
    rfl
  rw [this]
  exact (hπD.prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding

end LocalHomeomorph

/-! ### Open half-spaces -/

section HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Open half-spaces are homeomorphic to the whole space**: for a unit vector `u`,
`{v | 0 < ⟪v, u⟫} ≃ₜ E`, `v ↦ v + (log ⟪v, u⟫ - ⟪v, u⟫) u`. -/
def halfSpaceHomeomorph (u : E) (hu : ‖u‖ = 1) : {v : E // 0 < ⟪v, u⟫} ≃ₜ E where
  toFun v := (v : E) + (Real.log ⟪(v : E), u⟫ - ⟪(v : E), u⟫) • u
  invFun w := ⟨w + (Real.exp ⟪w, u⟫ - ⟪w, u⟫) • u, by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [inner_add_left, inner_smul_left, huu]
    simp only [RCLike.conj_to_real, mul_one, add_sub_cancel]
    exact Real.exp_pos _⟩
  left_inv v := by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    apply Subtype.ext
    simp only [inner_add_left, inner_smul_left, huu, RCLike.conj_to_real, mul_one,
      add_sub_cancel, Real.exp_log v.2, add_assoc, ← add_smul]
    simp
  right_inv w := by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [inner_add_left, inner_smul_left, huu, RCLike.conj_to_real, mul_one,
      add_sub_cancel, Real.log_exp, add_assoc, ← add_smul]
    simp
  continuous_toFun := by
    have h : Continuous fun v : {v : E // 0 < ⟪v, u⟫} => ⟪(v : E), u⟫ :=
      continuous_subtype_val.inner continuous_const
    exact continuous_subtype_val.add (((h.log fun v => v.2.ne').sub h).smul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_id.add (Continuous.smul ?_ continuous_const)) _
    exact (Real.continuous_exp.comp (continuous_id.inner continuous_const)).sub
      (continuous_id.inner continuous_const)

end HalfSpace

/-! ### Translations and projections of coset spaces -/

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G)

/-- **Right translation of cosets** by an element `a` normalizing `H`: `gH ↦ gaH`, as a
homeomorphism of `G/H`. -/
def quotientRightMulHomeomorph [IsTopologicalGroup G] (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H)
    (ha' : ∀ h ∈ H, a * h * a⁻¹ ∈ H) : G ⧸ H ≃ₜ G ⧸ H where
  toFun := Quotient.map' (· * a) fun g g' hgg' => by
    rw [QuotientGroup.leftRel_apply] at hgg' ⊢
    convert ha _ hgg' using 1
    group
  invFun := Quotient.map' (· * a⁻¹) fun g g' hgg' => by
    rw [QuotientGroup.leftRel_apply] at hgg' ⊢
    convert ha' _ hgg' using 1
    group
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => exact congrArg QuotientGroup.mk (mul_inv_cancel_right g a)
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => exact congrArg QuotientGroup.mk (inv_mul_cancel_right g a)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2
    (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
  continuous_invFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2
    (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))

@[simp]
theorem quotientRightMulHomeomorph_mk [IsTopologicalGroup G] (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H)
    (ha' : ∀ h ∈ H, a * h * a⁻¹ ∈ H) (g : G) :
    quotientRightMulHomeomorph H a ha ha' (g : G ⧸ H) = ((g * a : G) : G ⧸ H) :=
  rfl

variable {H} {K : Subgroup G}

/-- The projection `G/H → G/K` for `H ⊆ K` is continuous. -/
theorem continuous_quotientMapOfLE (hHK : H ≤ K) : Continuous (Subgroup.quotientMapOfLE hHK) :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 QuotientGroup.continuous_mk

/-- The projection `G/H → G/K` for `H ⊆ K` is open. -/
theorem isOpenMap_quotientMapOfLE [IsTopologicalGroup G] (hHK : H ≤ K) :
    IsOpenMap (Subgroup.quotientMapOfLE hHK) := by
  intro W hW
  have : Subgroup.quotientMapOfLE hHK '' W =
      (QuotientGroup.mk : G → G ⧸ K) '' (QuotientGroup.mk ⁻¹' W) := by
    conv_lhs => rw [← image_preimage_eq W QuotientGroup.mk_surjective, ← image_comp]
    rfl
  rw [this]
  exact QuotientGroup.isOpenMap_coe _ (hW.preimage QuotientGroup.continuous_mk)

end Quotient

/-! ### The slice map `G/H × S → M` -/

section SliceMap

open TopComb.TwistedProduct

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
  [MulAction G M] [ContinuousSMul G M] {x : M} {S : Set M}

/-- **The tube map of a slice is open**: `G × S → M`, `(g, s) ↦ g • s`. -/
theorem IsSlice.isOpenMap_smul (hS : IsSlice G x S) :
    IsOpenMap fun p : G × S => p.1 • (p.2 : M) := by
  obtain ⟨-, hS', ht⟩ := hS
  set T := subMulActionOfSMulSubset (stabilizer G x) S hS'.subset
  have e : (fun p : G × S => p.1 • (p.2 : M)) =
      twistedSMul T ∘ (TwistedProduct.mk' : G × T → TwistedProduct (stabilizer G x) T) := by
    funext p
    exact (twistedSMul_mk T p.1 p.2).symm
  rw [e]
  exact ht.isOpenEmbedding.isOpenMap.comp
    (isOpenQuotientMap_mk' (H := stabilizer G x) (A := T)).isOpenMap

variable (H : Subgroup G)

/-- **The slice map** `G/H × S → M`, `(gH, s) ↦ g • s`, for a subgroup `H` acting trivially on
`S`. -/
def sliceQuotientMap (S : Set M) (hH : ∀ h ∈ H, ∀ s ∈ S, h • s = s) : (G ⧸ H) × S → M :=
  fun p => Quotient.liftOn' p.1 (fun g => g • (p.2 : M)) fun g g' hgg' => by
    rw [QuotientGroup.leftRel_apply] at hgg'
    rw [← mul_inv_cancel_left g g', mul_smul, hH _ hgg' _ p.2.2]

variable {H} (hH : ∀ h ∈ H, ∀ s ∈ S, h • s = s)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [ContinuousSMul G M] in
@[simp]
theorem sliceQuotientMap_mk (g : G) (s : S) :
    sliceQuotientMap H S hH ((g : G ⧸ H), s) = g • (s : M) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [ContinuousSMul G M] in
theorem sliceQuotientMap_comp :
    sliceQuotientMap H S hH ∘ Prod.map ((↑) : G → G ⧸ H) id = fun p : G × S => p.1 • (p.2 : M) :=
  rfl

omit [MulAction G M] [ContinuousSMul G M] in
theorem isOpenQuotientMap_prodMap_mk :
    IsOpenQuotientMap (Prod.map ((↑) : G → G ⧸ H) (id : S → S)) :=
  QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

theorem continuous_sliceQuotientMap : Continuous (sliceQuotientMap H S hH) :=
  (isOpenQuotientMap_prodMap_mk (S := S)).isQuotientMap.continuous_iff.2
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

theorem IsSlice.isOpenMap_sliceQuotientMap (hS : IsSlice G x S) :
    IsOpenMap (sliceQuotientMap H S hH) := by
  intro W hW
  have hq := isOpenQuotientMap_prodMap_mk (H := H) (S := S)
  rw [← image_preimage_eq W hq.surjective, ← image_comp, sliceQuotientMap_comp]
  exact hS.isOpenMap_smul _ (hW.preimage hq.continuous)

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- **Fibres of the slice map**: if `g s = g' s'` with `s, s' ∈ S`, then `k = g'⁻¹ g ∈ G_x` and
`s' = k s`. -/
theorem IsSlice.exists_of_sliceQuotientMap_eq (hS : IsSlice G x S) {g g' : G} {s s' : S}
    (h : sliceQuotientMap H S hH ((g : G ⧸ H), s) = sliceQuotientMap H S hH ((g' : G ⧸ H), s')) :
    g'⁻¹ * g ∈ stabilizer G x ∧ (g'⁻¹ * g) • (s : M) = s' := by
  simp only [sliceQuotientMap_mk] at h
  have hk : (g'⁻¹ * g) • (s : M) = s' := by rw [mul_smul, h, inv_smul_smul]
  exact ⟨hS.mem_stabilizer s.2 (hk ▸ s'.2), hk⟩

end SliceMap

/-! ### Orbits whose isotropy group acts trivially on a slice -/

section Principal

open Cech

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M] {x : M} {S : Set M}

omit [CompactSpace G] [T2Space M] in
/-- **The tube of a slice on which the isotropy group acts trivially is a product**: if `G_x`
acts trivially on the slice `S`, then `G/G_x × S → M`, `(gG_x, s) ↦ g • s`, is an open
embedding. -/
theorem IsSlice.isOpenEmbedding_sliceQuotientMap (hS : IsSlice G x S)
    (htriv : ∀ k ∈ stabilizer G x, ∀ s ∈ S, k • s = s) :
    IsOpenEmbedding (sliceQuotientMap (stabilizer G x) S htriv) := by
  refine .of_continuous_injective_isOpenMap (continuous_sliceQuotientMap htriv) ?_
    (hS.isOpenMap_sliceQuotientMap htriv)
  rintro ⟨q, s⟩ ⟨q', s'⟩ h
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction q' using QuotientGroup.induction_on with | H g' => ?_
  obtain ⟨hk, hks⟩ := hS.exists_of_sliceQuotientMap_eq htriv h
  rw [htriv _ hk _ s.2] at hks
  refine Prod.ext (QuotientGroup.eq.2 ?_) (Subtype.ext hks)
  simpa using inv_mem hk

instance t2Space_quotient_stabilizer (x : M) : T2Space (G ⧸ stabilizer G x) :=
  (quotientStabilizerHomeomorphOrbit x).isEmbedding.t2Space

instance secondCountableTopology_quotient_stabilizer [SecondCountableTopology M] (x : M) :
    SecondCountableTopology (G ⧸ stabilizer G x) :=
  (quotientStabilizerHomeomorphOrbit x).isEmbedding.secondCountableTopology

variable [SecondCountableTopology M] {R : Type v} [CommRing R] {n m : ℕ}

/-- **Orbits whose isotropy group acts trivially on a slice are orientable** (Bredon,
*Introduction to Compact Transformation Groups*, Proposition IV.3.11, first part): let a compact
group `G` act on a Hausdorff, second countable, `R`-orientable space `M` that is locally Euclidean
of dimension `n`, and let `S ≅ ℝᵐ` be a slice at `x` on which `G_x` acts trivially. If the orbit
`G(x)` is locally Euclidean of dimension `b`, then it is `R`-orientable. -/
theorem isOrientable_orbit_of_isSlice (hM : IsLocallyEuclidean n M) (hMo : IsOrientable R n M)
    (hS : IsSlice G x S) (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    (htriv : ∀ k ∈ stabilizer G x, ∀ s ∈ S, k • s = s) {b : ℕ}
    (hb : IsLocallyEuclidean b (orbit G x)) : IsOrientable R b (orbit G x) := by
  have := hM.locallyCompactSpace
  set φ := quotientStabilizerHomeomorphOrbit (G := G) x
  have hQ : IsLocallyEuclidean b (G ⧸ stabilizer G x) := hb.homeomorph φ.symm
  have hΨ := hS.isOpenEmbedding_sliceQuotientMap htriv
  let ψ : (G ⧸ stabilizer G x) × EuclideanSpace ℝ (Fin m) ≃ₜ
      range (sliceQuotientMap (stabilizer G x) S htriv) :=
    ((Homeomorph.refl _).prodCongr e.symm).trans hΨ.isEmbedding.toHomeomorph
  have h1 : IsOrientable R n ((G ⧸ stabilizer G x) × EuclideanSpace ℝ (Fin m)) :=
    (hMo.subtype hΨ.isOpen_range).of_homeomorph ψ
  have h2 : IsLocallyEuclidean n ((G ⧸ stabilizer G x) × EuclideanSpace ℝ (Fin m)) :=
    (hM.subtype hΨ.isOpen_range).homeomorph ψ.symm
  have hn : b + m = n := (hQ.prod m).eq h2
  subst hn
  exact ((isOrientable_prod_iff hQ m).1 h1).of_homeomorph φ.symm

end Principal

/-! ### Reflections -/

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The reflection in the hyperplane orthogonal to a unit vector** `u`: `v ↦ v - 2⟪v, u⟫ u`. -/
def unitReflection (u : E) (hu : ‖u‖ = 1) : E ≃ₜ E where
  toFun v := v - (2 * ⟪v, u⟫) • u
  invFun v := v - (2 * ⟪v, u⟫) • u
  left_inv v := by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [inner_sub_left, inner_smul_left, huu, RCLike.conj_to_real]
    module
  right_inv v := by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [inner_sub_left, inner_smul_left, huu, RCLike.conj_to_real]
    module
  continuous_toFun :=
    continuous_id.sub ((continuous_const.mul (continuous_id.inner continuous_const)).smul
      continuous_const)
  continuous_invFun :=
    continuous_id.sub ((continuous_const.mul (continuous_id.inner continuous_const)).smul
      continuous_const)

theorem unitReflection_apply (u : E) (hu : ‖u‖ = 1) (v : E) :
    unitReflection u hu v = v - (2 * ⟪v, u⟫) • u :=
  rfl

theorem inner_unitReflection (u : E) (hu : ‖u‖ = 1) (v : E) :
    ⟪unitReflection u hu v, u⟫ = -⟪v, u⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [unitReflection_apply, inner_sub_left, inner_smul_left, huu, RCLike.conj_to_real]
  ring

theorem unitReflection_self (u : E) (hu : ‖u‖ = 1) : unitReflection u hu u = -u := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [unitReflection_apply, huu]
  module

theorem unitReflection_of_inner_eq_zero (u : E) (hu : ‖u‖ = 1) {v : E} (hv : ⟪v, u⟫ = 0) :
    unitReflection u hu v = v := by
  rw [unitReflection_apply, hv, mul_zero, zero_smul, sub_zero]

end Reflection

/-! ### Orbits whose isotropy group acts on a slice through a reflection -/

section SpecialExceptional

open Cech

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [MulAction G M]
  [ContinuousSMul G M] {x : M} {S : Set M} {R : Type v} [CommRing R] {n m : ℕ}

/-- **Orbits whose isotropy group acts on a slice through a reflection are not orientable**
(Bredon, *Introduction to Compact Transformation Groups*, Proposition IV.3.11, second part): let a
compact group `G` act on a Hausdorff, second countable, `R`-orientable space `M` that is locally
Euclidean of dimension `n`, where `2 ≠ 0` in `R`, and let `e : S ≅ ℝᵐ` be a slice at `x`.
Suppose that an element `k₀ ∈ G_x` acts on `S` through the reflection `r` of `ℝᵐ` in the
hyperplane orthogonal to a unit vector `u`, that every element of `G_x` acts on `S` trivially or
as `k₀`, and that the orbit of `e⁻¹(u)` (whose isotropy group `H` has index two in `G_x`) is
connected. If the orbit `G(x)` is locally Euclidean of dimension `b`, then it is not
`R`-orientable. -/
theorem not_isOrientable_orbit_of_isSlice (h2 : (2 : R) ≠ 0) (hM : IsLocallyEuclidean n M)
    (hMo : IsOrientable R n M) (hS : IsSlice G x S) (e : S ≃ₜ EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) {k₀ : G} (hk₀ : k₀ ∈ stabilizer G x)
    (hk₀e : ∀ v, k₀ • (e.symm v : M) = e.symm (unitReflection u hu v))
    (hK : ∀ k ∈ stabilizer G x, (∀ s ∈ S, k • s = s) ∨ ∀ s ∈ S, k • s = k₀ • s)
    (hconn : IsPreconnected (orbit G (e.symm u : M))) {b : ℕ}
    (hb : IsLocallyEuclidean b (orbit G x)) : ¬IsOrientable R b (orbit G x) := by
  intro hQo
  have := hM.locallyCompactSpace
  set r := unitReflection u hu with hr
  set sp : M := ((e.symm u : S) : M) with hspdef
  set H := stabilizer G sp with hHdef
  set K := stabilizer G x with hKdef
  have hsp : sp ∈ S := (e.symm u).2
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  -- `k₀` is an involution of `S` moving `sp`
  have hk₀S : ∀ s ∈ S, k₀ • s ∈ S := fun s hs => hS.smul_mem hk₀ hs
  have hk₀sp : k₀ • sp ≠ sp := by
    rw [hspdef, hk₀e, unitReflection_self]
    intro h
    have h' := congrArg (fun v => ⟪v, u⟫) (e.symm.injective (Subtype.ext h))
    simp only [inner_neg_left, huu] at h'
    norm_num at h'
  have hk₀k₀ : ∀ s ∈ S, k₀ • k₀ • s = s := by
    intro s hs
    have hs' : s = (e.symm (e ⟨s, hs⟩) : M) := by rw [e.symm_apply_apply]
    rw [hs', hk₀e, hk₀e]
    congr 2
    exact r.symm_apply_apply _
  -- `H ⊆ K` acts trivially on `S`, and `K ∖ H` acts as `k₀`
  have hHK : H ≤ K := fun h hh =>
    hS.mem_stabilizer hsp (by rw [show h • sp = sp from hh]; exact hsp)
  have hHtriv : ∀ h ∈ H, ∀ s ∈ S, h • s = s := by
    intro h hh s hs
    rcases hK h (hHK hh) with h1 | h1
    · exact h1 s hs
    · exact absurd ((h1 sp hsp).symm.trans hh) hk₀sp
  have hKH : ∀ k ∈ K, k ∉ H → ∀ s ∈ S, k • s = k₀ • s := by
    intro k hk hkH
    rcases hK k hk with h1 | h1
    · exact absurd (h1 sp hsp) hkH
    · exact h1
  have hk₀H : k₀ ∉ H := hk₀sp
  have hmulH : ∀ k ∈ K, k ∉ H → k₀ * k ∈ H := by
    intro k hk hkH
    change (k₀ * k) • sp = sp
    rw [mul_smul, hKH k hk hkH sp hsp, hk₀k₀ sp hsp]
  have hn1 : ∀ h ∈ H, k₀⁻¹⁻¹ * h * k₀⁻¹ ∈ H := by
    intro h hh
    change (k₀⁻¹⁻¹ * h * k₀⁻¹) • sp = sp
    rw [inv_inv, mul_smul, mul_smul, hHtriv h hh _ (hS.smul_mem (inv_mem hk₀) hsp),
      smul_inv_smul]
  have hn2 : ∀ h ∈ H, k₀⁻¹ * h * k₀⁻¹⁻¹ ∈ H := by
    intro h hh
    change (k₀⁻¹ * h * k₀⁻¹⁻¹) • sp = sp
    rw [inv_inv, mul_smul, mul_smul, hHtriv h hh _ (hk₀S sp hsp), inv_smul_smul]
  -- the deck involution `τ(gH) = g k₀⁻¹ H` of `G/H → G/K`
  let τ := quotientRightMulHomeomorph H k₀⁻¹ hn1 hn2
  have hτ : ∀ g : G, τ (g : G ⧸ H) = ((g * k₀⁻¹ : G) : G ⧸ H) := fun g => rfl
  have hτ_ne : ∀ q, τ q ≠ q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [hτ]
      intro h
      apply hk₀H
      simpa [mul_assoc] using QuotientGroup.eq.1 h
  have hτ_of : ∀ g g' : G, g⁻¹ * g' ∈ K → g⁻¹ * g' ∉ H → τ (g : G ⧸ H) = g' := by
    intro g g' hK' hH'
    rw [hτ, QuotientGroup.eq]
    convert hmulH _ hK' hH' using 1
    group
  have hU : ∀ q : G ⧸ H, ∃ U : Set (G ⧸ H), IsOpen U ∧ q ∈ U ∧ ∀ q' ∈ U, τ q' ∉ U := by
    intro q
    obtain ⟨A, B, hA, hB, hqA, hqB, hAB⟩ := t2_separation (hτ_ne q).symm
    exact ⟨A ∩ τ ⁻¹' B, hA.inter (hB.preimage τ.continuous), ⟨hqA, hqB⟩,
      fun q' hq' h => disjoint_left.1 hAB h.1 hq'.2⟩
  -- `k₀` on `S`
  let ℓ : S ≃ₜ S := (e.trans r).trans e.symm
  have hℓ : ∀ s : S, ((ℓ s : S) : M) = k₀ • (s : M) := by
    intro s
    have := hk₀e (e s)
    rw [e.symm_apply_apply] at this
    exact this.symm
  have heℓ : ∀ s : S, e (ℓ s) = r (e s) := fun s => e.apply_symm_apply _
  -- the slice map `Ψ : G/H × S → M`
  let Y := (G ⧸ H) × S
  let Ψ : Y → M := sliceQuotientMap H S hHtriv
  have hΨc : Continuous Ψ := continuous_sliceQuotientMap hHtriv
  have hΨo : IsOpenMap Ψ := hS.isOpenMap_sliceQuotientMap hHtriv
  have hfib : ∀ (g g' : G) (s s' : S), Ψ ((g : G ⧸ H), s) = Ψ ((g' : G ⧸ H), s') →
      ((g' : G ⧸ H) = g ∧ (s' : M) = s) ∨ (τ (g' : G ⧸ H) = g ∧ (s' : M) = k₀ • (s : M)) := by
    intro g g' s s' h
    obtain ⟨hk, hks⟩ := hS.exists_of_sliceQuotientMap_eq hHtriv h
    by_cases hkH : g'⁻¹ * g ∈ H
    · exact Or.inl ⟨QuotientGroup.eq.2 hkH, hks.symm.trans (hHtriv _ hkH _ s.2)⟩
    · exact Or.inr ⟨hτ_of g' g hk hkH, hks.symm.trans (hKH _ hk hkH _ s.2)⟩
  -- `Ψ` is a local homeomorphism
  have hΨloc : ∀ p : Y, ∃ D : Set Y, IsOpen D ∧ p ∈ D ∧ IsOpenEmbedding (D.domRestrict Ψ) := by
    rintro ⟨q, s⟩
    obtain ⟨U, hUo, hqU, hUτ⟩ := hU q
    refine ⟨U ×ˢ univ, hUo.prod isOpen_univ, ⟨hqU, mem_univ _⟩,
      isOpenEmbedding_domRestrict_of_injOn hΨc hΨo (hUo.prod isOpen_univ) ?_⟩
    rintro ⟨q₁, s₁⟩ ⟨h₁, -⟩ ⟨q₂, s₂⟩ ⟨h₂, -⟩ h12
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with
    | H g₂ =>
    rcases hfib g₁ g₂ s₁ s₂ h12 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext h1.symm (Subtype.ext h2.symm)
    · exact (hUτ _ h₂ (by rw [h1]; exact h₁)).elim
  -- `Ψ` embeds `G/H × S₊` for the half-space `S₊`
  have hhalf : IsOpen {v : EuclideanSpace ℝ (Fin m) | 0 < ⟪v, u⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  let ι : (G ⧸ H) × {v : EuclideanSpace ℝ (Fin m) // 0 < ⟪v, u⟫} → Y :=
    Prod.map id (fun v => e.symm v)
  have hι : IsOpenEmbedding ι :=
    IsOpenEmbedding.id.prodMap (e.symm.isOpenEmbedding.comp hhalf.isOpenEmbedding_subtypeVal)
  have hj : IsOpenEmbedding (Ψ ∘ ι) := by
    refine .of_continuous_injective_isOpenMap (hΨc.comp hι.continuous) ?_
      (hΨo.comp hι.isOpenMap)
    rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ h12
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with
    | H g₂ =>
    rcases hfib g₁ g₂ _ _ h12 with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact Prod.ext h1.symm (Subtype.ext (e.symm.injective (Subtype.ext h2.symm)))
    · rw [hk₀e] at h2
      have h3 := congrArg (fun v => ⟪v, u⟫) (e.symm.injective (Subtype.ext h2))
      simp only [hr, inner_unitReflection] at h3
      linarith [v₁.2, v₂.2]
  let χ : Y ≃ₜ (G ⧸ H) × {v : EuclideanSpace ℝ (Fin m) // 0 < ⟪v, u⟫} :=
    (Homeomorph.refl _).prodCongr (e.trans (halfSpaceHomeomorph u hu).symm)
  have hYo : IsOrientable R n Y :=
    ((hMo.subtype hj.isOpen_range).of_homeomorph hj.isEmbedding.toHomeomorph).of_homeomorph χ
  have hYe : IsLocallyEuclidean n Y :=
    ((hM.subtype hj.isOpen_range).homeomorph hj.isEmbedding.toHomeomorph.symm).homeomorph χ.symm
  -- `Y` is connected and nonempty
  have := Subtype.preconnectedSpace hconn
  have : PreconnectedSpace (G ⧸ H) :=
    (quotientStabilizerHomeomorphOrbit (G := G) sp).symm.surjective.denseRange.preconnectedSpace
      (quotientStabilizerHomeomorphOrbit (G := G) sp).symm.continuous
  have : PreconnectedSpace S := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have : Nonempty Y := ⟨((1 : G) : G ⧸ H), ⟨sp, hsp⟩⟩
  -- the involution `σ = (τ × id) ∘ (id × ℓ)` with `Ψ ∘ σ = Ψ`
  let A : Y ≃ₜ Y := (Homeomorph.refl _).prodCongr ℓ
  let B : Y ≃ₜ Y := τ.prodCongr (Homeomorph.refl _)
  let σ : Y ≃ₜ Y := A.trans B
  have hσ : ∀ p, Ψ (σ p) = Ψ p := by
    rintro ⟨q, s⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
    change (g * k₀⁻¹) • ((ℓ s : S) : M) = g • (s : M)
    rw [hℓ, mul_smul, inv_smul_smul]
  set F := Smith.fieldCoeff.{v, u} R
  have hσ1 := cohomologyMap_onePointCongr_eq_self_of_isOrientable hYe hΨloc hMo σ hσ
  -- `id × ℓ` acts by `-1`
  have hcont : Continuous fun p : Y => ⟪e p.2, u⟫ :=
    (e.continuous.comp continuous_snd).inner continuous_const
  have hA := cohomologyMap_onePointCongr_eq_neg F hYe A (isOpen_lt continuous_const hcont)
    (isOpen_lt hcont continuous_const)
    (disjoint_left.2 fun p (h1 : 0 < _) (h2 : _ < 0) => lt_asymm h1 h2)
    ⟨(((1 : G) : G ⧸ H), e.symm u), show 0 < ⟪e (e.symm u), u⟫ by
      rw [e.apply_symm_apply, huu]; exact one_pos⟩
    ⟨(((1 : G) : G ⧸ H), e.symm (-u)), show ⟪e (e.symm (-u)), u⟫ < 0 by
      rw [e.apply_symm_apply, inner_neg_left, huu]; norm_num⟩
    (fun p (hp : 0 < ⟪e (ℓ p.2), u⟫) => show ⟪e p.2, u⟫ < 0 by
      rw [heℓ, hr, inner_unitReflection] at hp; linarith)
    (fun p (hp : ⟪e (ℓ p.2), u⟫ < 0) => show 0 < ⟪e p.2, u⟫ by
      rw [heℓ, hr, inner_unitReflection] at hp; linarith)
    (fun p (hP : ¬0 < ⟪e p.2, u⟫) (hN : ¬⟪e p.2, u⟫ < 0) => by
      have h0 : ⟪e p.2, u⟫ = 0 := le_antisymm (not_lt.1 hP) (not_lt.1 hN)
      refine Prod.ext rfl (e.injective ?_)
      change e (ℓ p.2) = e p.2
      rw [heℓ, hr, unitReflection_of_inner_eq_zero u hu h0])
  -- if `G/K` is orientable, `τ × id` acts trivially
  set φ := quotientStabilizerHomeomorphOrbit (G := G) x
  have hQ : IsLocallyEuclidean b (G ⧸ K) := hb.homeomorph φ.symm
  let pr : G ⧸ H → G ⧸ K := Subgroup.quotientMapOfLE hHK
  have hpr : ∀ g : G, pr (g : G ⧸ H) = (g : G ⧸ K) := fun g => rfl
  have hprloc : ∀ q : G ⧸ H, ∃ D : Set (G ⧸ H), IsOpen D ∧ q ∈ D ∧
      IsOpenEmbedding (D.domRestrict pr) := by
    intro q
    obtain ⟨U, hUo, hqU, hUτ⟩ := hU q
    refine ⟨U, hUo, hqU, isOpenEmbedding_domRestrict_of_injOn (continuous_quotientMapOfLE hHK)
      (isOpenMap_quotientMapOfLE hHK) hUo ?_⟩
    intro q₁ h₁ q₂ h₂ h12
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with
    | H g₂ =>
    change ((g₁ : G ⧸ K)) = (g₂ : G ⧸ K) at h12
    rw [QuotientGroup.eq] at h12
    by_cases hH' : g₁⁻¹ * g₂ ∈ H
    · exact QuotientGroup.eq.2 hH'
    · exact (hUτ _ h₁ (by rw [hτ_of g₁ g₂ h12 hH']; exact h₂)).elim
  let Z := (G ⧸ K) × S
  have hZe : IsLocallyEuclidean (b + m) Z :=
    (hQ.prod m).homeomorph ((Homeomorph.refl _).prodCongr e.symm)
  have := hZe.locallyCompactSpace
  have hZo : IsOrientable R (b + m) Z :=
    ((isOrientable_prod_iff hQ m).2 (hQo.of_homeomorph φ)).of_homeomorph
      ((Homeomorph.refl _).prodCongr e)
  have hπloc := exists_isOpenEmbedding_domRestrict_prodMap (W := S) hprloc
  have hYe' : IsLocallyEuclidean (b + m) Y := IsLocallyEuclidean.of_isOpenEmbedding_domRestrict
    hπloc hZe
  have hnbm : n = b + m := hYe.eq hYe'
  subst hnbm
  have hπB : ∀ p, Prod.map pr id (B p) = Prod.map pr id p := by
    rintro ⟨q, s⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
    refine Prod.ext (QuotientGroup.eq.2 ?_) rfl
    simpa [mul_assoc] using inv_mem hk₀
  have hB1 := cohomologyMap_onePointCongr_eq_self_of_isOrientable hYe hπloc hZo B hπB
  -- the generator `y` of `Ȟⁿ(Y⁺, ∞; R) ≅ R` satisfies `y = -y`
  obtain ⟨L⟩ := hYo.nonempty_linearEquiv hYe
  have hcomp : (σ.onePointCongr : OnePoint Y → OnePoint Y) =
      B.onePointCongr ∘ A.onePointCongr := by
    funext z
    induction z using OnePoint.rec <;> rfl
  have key : ∀ (f : OnePoint Y → OnePoint Y) (hf : Continuous f)
      (hfe : ∀ (c : PUnit.{1}) z, f (c • z) = c • f z) (hfA : {∞} ⊆ f ⁻¹' {∞}),
      f = B.onePointCongr ∘ A.onePointCongr → ∀ y,
      (cohomologyMap .rel F (b + m) hf hfe hfA).hom y = -y := by
    rintro f hf hfe hfA rfl y
    rw [cohomologyMap_comp A.onePointCongr.continuous (punit_equivariant _)
      B.onePointCongr.continuous (punit_equivariant _) hf hfe
      (singleton_infty_subset_preimage_onePointCongr A)
      (singleton_infty_subset_preimage_onePointCongr B) hfA]
    change (cohomologyMap .rel F (b + m) A.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr A)).hom
      ((cohomologyMap .rel F (b + m) B.onePointCongr.continuous (punit_equivariant _)
      (singleton_infty_subset_preimage_onePointCongr B)).hom y) = -y
    rw [hB1, hA]
  have hy := key _ σ.onePointCongr.continuous (punit_equivariant _)
    (singleton_infty_subset_preimage_onePointCongr σ) hcomp (L.symm 1)
  rw [hσ1] at hy
  have h11 : (1 : R) = -1 := by
    simpa using congrArg L hy
  apply h2
  calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 0 := by nth_rw 1 [h11]; exact neg_add_cancel 1

end SpecialExceptional

end TopComb
