module

public import TopComb.Cech.UnitSpheres
public import TopComb.Cech.VietorisBegle
public import TopComb.HomologicalConnectivity.PointCohomology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Incidence spaces of functionals and faces

Let `𝒢` be a finite set of compact sets with union `D`, let `Φ : D → V` be a map to a Euclidean
space, and let `X ⊆ D × S(V)` be the *incidence space* of all pairs `(x, y)` such that
`⟨y, Φ(·)⟩ ≥ 0` on some member of `𝒢` that contains `x` (`incidenceSpace 𝒢 Φ`). Suppose that every
point `x` of `D` has a smallest member `G_x ∋ x` of `𝒢` and that the images `Φ(G)` are convex.

* `TopComb.PolytopeTverberg.contractibleSpace_halfSphere`: if `0 ∉ Φ(G)` for a nonempty compact set
  `G` with convex image, then the set of the unit vectors `y` with `⟨y, Φ(·)⟩ ≥ 0` on `G` is
  contractible.
* `TopComb.PolytopeTverberg.bijective_cohomology_incidenceSpace`: if `Φ` has no zero on `D`, then
  the projection `X → D` induces isomorphisms in Čech cohomology, by the theorem of Vietoris and
  Begle.
* `TopComb.PolytopeTverberg.zero_mem_image_of_isIso_fibres`: **the topological core of the affine
  Tverberg theorem.** Let `dim V = n + 1` with `n ≥ 1` and let `k` be a field. If `Ȟⁿ(D; k) = 0`
  and there is a closed subset `Y ⊆ X` whose fibres over the points of the sphere `S(V)` have the
  Čech cohomology of a point in the degrees below `n`, then `Φ` has a zero on `D`.

## The proof of the last statement

Otherwise `Ȟⁿ(X) ≅ Ȟⁿ(D) = 0`. The map `Ȟⁿ(S(V)) → Ȟⁿ(Y)` is injective by the theorem of Vietoris
and Begle, and it factors through `Ȟⁿ(X)`. But `Ȟⁿ(S(V)) ≅ k`.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 3.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Module TopComb.Cech
open scoped RealInnerProductSpace

universe u v

namespace TopComb.PolytopeTverberg

/-! ### Čech cohomology of spheres -/

section Cohomology

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- The Čech cohomology of the sphere `Sⁿ`, `n ≥ 1`, in degree `n` is not zero. -/
theorem nontrivial_cohomology_sphere [Nontrivial M] {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (hV : finrank ℝ V = n + 1)
    (hn : 0 < n) : Nontrivial (cohomology PUnit.{1} (Metric.sphere (0 : V) 1) ∅ M n) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
  have : Fact (finrank ℝ V = n + 1) := ⟨hV⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 := (onePointSphereEquiv M
    (Submodule.finrank_orthogonal_span_singleton (n := m + 1) hv0)).toEquiv
  have h2 := Equiv.ofBijective _
    (bijective_restrictMap_singleton M (OnePoint.infty : OnePoint ↥(ℝ ∙ v)ᗮ) m)
  have h3 := Equiv.ofBijective _ (bijective_cohomologyMap_homeomorph M (m + 1)
    (onePointHyperplaneHomeoUnitSphere hv).symm (A := ∅) (B := ∅) rfl)
  exact ((h1.symm.trans h2).trans h3).symm.nontrivial

end Cohomology

/-! ### The fibres of the projection to the union of the faces -/

section Fibres

variable {W V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The unit vectors that are nonnegative on `Φ(G)`**, a closed subset of the sphere. -/
def halfSphere (Φ : W → V) (G : Set W) : Set V :=
  {y | y ∈ Metric.sphere (0 : V) 1 ∧ ∀ w ∈ G, 0 ≤ ⟪y, Φ w⟫}

theorem isClosed_halfSphere (Φ : W → V) (G : Set W) : IsClosed (halfSphere Φ G) := by
  have h : halfSphere Φ G = Metric.sphere (0 : V) 1 ∩ ⋂ w ∈ G, {y | 0 ≤ ⟪y, Φ w⟫} := by
    ext y
    simp [halfSphere]
  rw [h]
  exact Metric.isClosed_sphere.inter <| isClosed_biInter fun w _ =>
    isClosed_le continuous_const (by fun_prop)

theorem isCompact_halfSphere [FiniteDimensional ℝ V] (Φ : W → V) (G : Set W) :
    IsCompact (halfSphere Φ G) :=
  (isCompact_sphere (0 : V) 1).of_isClosed_subset (isClosed_halfSphere Φ G) fun _ h => h.1

theorem halfSphere_anti (Φ : W → V) {G G' : Set W} (h : G ⊆ G') :
    halfSphere Φ G' ⊆ halfSphere Φ G := fun _ hy => ⟨hy.1, fun w hw => hy.2 w (h hw)⟩

/-- **Strict separation**: if the image `Φ(G)` is nonempty, convex and closed and does not contain
the origin, there is a unit vector `y₀` with `⟨y₀, Φ(·)⟩ > 0` on `G`. -/
theorem exists_inner_pos [CompleteSpace V] {Φ : W → V} {G : Set W} (hne : G.Nonempty)
    (hconv : Convex ℝ (Φ '' G)) (hcl : IsClosed (Φ '' G)) (h0 : 0 ∉ Φ '' G) :
    ∃ y₀ ∈ Metric.sphere (0 : V) 1, ∀ w ∈ G, 0 < ⟪y₀, Φ w⟫ := by
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed hconv hcl h0
  rw [map_zero] at hu
  let y := (InnerProductSpace.toDual ℝ V).symm f
  have hy : ∀ w ∈ G, 0 < ⟪y, Φ w⟫ := fun w hw => by
    rw [InnerProductSpace.toDual_symm_apply]
    exact hu.trans (hf _ (mem_image_of_mem Φ hw))
  obtain ⟨w, hw⟩ := hne
  have hy0 : y ≠ 0 := fun h => by
    have := hy w hw
    rw [h, inner_zero_left] at this
    exact this.false
  refine ⟨‖y‖⁻¹ • y, ?_, fun w hw => ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  · rw [real_inner_smul_left]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hy0)) (hy w hw)

/-- **The contraction of the fibre.** If some unit vector `y₀` is positive on `Φ(G)` for a nonempty
set `G`, the unit vectors that are nonnegative on `Φ(G)` form a contractible space: contract along
the normalized segments to `y₀`. -/
theorem contractibleSpace_halfSphere {Φ : W → V} {G : Set W} (hne : G.Nonempty) {y₀ : V}
    (hy₀ : y₀ ∈ Metric.sphere (0 : V) 1) (hpos : ∀ w ∈ G, 0 < ⟪y₀, Φ w⟫) :
    ContractibleSpace (halfSphere Φ G) := by
  let σ : unitInterval × halfSphere Φ G → V := fun p => (1 - (p.1 : ℝ)) • (p.2 : V) + (p.1 : ℝ) • y₀
  have hσ : Continuous σ := by fun_prop
  have hσ0 : ∀ p, σ p ≠ 0 := by
    rintro ⟨t, y⟩ h
    obtain ⟨w, hw⟩ := hne
    have h1 : ⟪σ (t, y), Φ w⟫ = (1 - (t : ℝ)) * ⟪(y : V), Φ w⟫ + t * ⟪y₀, Φ w⟫ := by
      simp only [σ, inner_add_left, real_inner_smul_left]
    rw [h, inner_zero_left] at h1
    have h2 := mul_nonneg (sub_nonneg.2 t.2.2) (y.2.2 w hw)
    have h3 := mul_nonneg t.2.1 (hpos w hw).le
    have h4 : (t : ℝ) = 0 :=
      (mul_eq_zero.1 (by linarith : (t : ℝ) * ⟪y₀, Φ w⟫ = 0)).resolve_right (hpos w hw).ne'
    have h5 : (y : V) = 0 := by simpa [σ, h4] using h
    have h6 := y.2.1
    rw [h5, mem_sphere_zero_iff_norm, norm_zero] at h6
    exact zero_ne_one h6
  have hmem : ∀ p, ‖σ p‖⁻¹ • σ p ∈ halfSphere Φ G := by
    rintro ⟨t, y⟩
    refine ⟨?_, fun w hw => ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hσ0 _))]
    · rw [real_inner_smul_left]
      refine mul_nonneg (inv_nonneg.2 (norm_nonneg _)) ?_
      simp only [σ, inner_add_left, real_inner_smul_left]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (y.2.2 w hw))
        (mul_nonneg t.2.1 (hpos w hw).le)
  have hnorm : ∀ y ∈ Metric.sphere (0 : V) 1, ‖y‖⁻¹ • y = y := fun y hy => by
    rw [mem_sphere_zero_iff_norm.1 hy, inv_one, one_smul]
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨y₀, hy₀, fun w hw => (hpos w hw).le⟩, ⟨?_⟩⟩
  exact
    { toFun := fun p => ⟨‖σ p‖⁻¹ • σ p, hmem p⟩
      continuous_toFun :=
        ((hσ.norm.inv₀ fun p => norm_ne_zero_iff.2 (hσ0 p)).smul hσ).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simpa [σ] using hnorm y y.2.1)
      map_one_left := fun y => Subtype.ext (by simpa [σ] using hnorm y₀ hy₀) }

end Fibres

/-! ### The incidence space -/

section Incidence

variable {W V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The incidence space `X`**: the union of the sets `G × {y ∈ S(V) | ⟨y, Φ(·)⟩ ≥ 0 on G}` for the
members `G` of `𝒢`. -/
def incidenceSpace (𝒢 : Set (Set W)) (Φ : W → V) : Set (W × V) :=
  ⋃ G ∈ 𝒢, G ×ˢ halfSphere Φ G

theorem mem_incidenceSpace {𝒢 : Set (Set W)} {Φ : W → V} {p : W × V} :
    p ∈ incidenceSpace 𝒢 Φ ↔ ∃ G ∈ 𝒢, p.1 ∈ G ∧ p.2 ∈ halfSphere Φ G := by
  simp only [incidenceSpace, mem_iUnion, mem_prod, exists_prop]

/-- The fibre of the incidence space over `x` in terms of the smallest member `G` of `𝒢` that
contains `x`. -/
theorem mk_mem_incidenceSpace_iff {𝒢 : Set (Set W)} {Φ : W → V} {x : W} {G : Set W} (hG : G ∈ 𝒢)
    (hx : x ∈ G) (hmin : ∀ G' ∈ 𝒢, x ∈ G' → G ⊆ G') {y : V} :
    (x, y) ∈ incidenceSpace 𝒢 Φ ↔ y ∈ halfSphere Φ G := by
  rw [mem_incidenceSpace]
  exact ⟨fun ⟨G', hG', hx', hy⟩ => halfSphere_anti Φ (hmin G' hG' hx') hy,
    fun hy => ⟨G, hG, hx, hy⟩⟩

variable [TopologicalSpace W] [T2Space W] [FiniteDimensional ℝ V] {𝒢 : Set (Set W)} {Φ : W → V}

omit [T2Space W] in
theorem isCompact_incidenceSpace (hfin : 𝒢.Finite) (hcomp : ∀ G ∈ 𝒢, IsCompact G) :
    IsCompact (incidenceSpace 𝒢 Φ) :=
  hfin.isCompact_biUnion fun G hG => (hcomp G hG).prod (isCompact_halfSphere Φ G)

/-- The projection of the incidence space to the union of `𝒢`. -/
def incidenceProj (𝒢 : Set (Set W)) (Φ : W → V) (p : incidenceSpace 𝒢 Φ) : ↥(⋃₀ 𝒢) :=
  ⟨p.1.1, let ⟨G, hG, hx, _⟩ := mem_incidenceSpace.1 p.2; ⟨G, hG, hx⟩⟩

omit [T2Space W] [FiniteDimensional ℝ V] in
theorem continuous_incidenceProj : Continuous (incidenceProj 𝒢 Φ) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

variable (hfin : 𝒢.Finite) (hcomp : ∀ G ∈ 𝒢, IsCompact G)
  (hmin : ∀ x ∈ ⋃₀ 𝒢, ∃ G ∈ 𝒢, x ∈ G ∧ ∀ G' ∈ 𝒢, x ∈ G' → G ⊆ G')
  (hΦ : ContinuousOn Φ (⋃₀ 𝒢)) (hconv : ∀ G ∈ 𝒢, Convex ℝ (Φ '' G))

include hfin hcomp hmin hΦ hconv in
/-- **The projection of the incidence space** to the union `D` of the faces induces isomorphisms in
Čech cohomology if `Φ` has no zero on `D`. -/
theorem bijective_cohomology_incidenceSpace {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (h0 : 0 ∉ Φ '' ⋃₀ 𝒢) (n : ℕ) :
    Function.Bijective (cohomologyMap .rel M n (continuous_incidenceProj (𝒢 := 𝒢) (Φ := Φ))
      (punit_equivariant (incidenceProj 𝒢 Φ)) (empty_subset (incidenceProj 𝒢 Φ ⁻¹' ∅))).hom := by
  have hD : IsCompact (⋃₀ 𝒢) := hfin.isCompact_sUnion hcomp
  have : CompactSpace ↥(⋃₀ 𝒢) := isCompact_iff_compactSpace.1 hD
  have : CompactSpace (incidenceSpace 𝒢 Φ) :=
    isCompact_iff_compactSpace.1 (isCompact_incidenceSpace hfin hcomp)
  refine (vietorisBegle_of_acyclic (M := M) (N := n + 1) continuous_incidenceProj
    continuous_incidenceProj.isClosedMap isClosed_empty fun x j _ => ?_).1 n n.lt_succ_self
  obtain ⟨G, hG, hx, hGmin⟩ := hmin x.1 x.2
  have hGD : G ⊆ ⋃₀ 𝒢 := subset_sUnion_of_mem hG
  obtain ⟨y₀, hy₀, hpos⟩ := exists_inner_pos ⟨_, hx⟩ (hconv G hG)
    ((hcomp G hG).image_of_continuousOn (hΦ.mono hGD)).isClosed
    fun h => h0 (image_mono hGD h)
  have := contractibleSpace_halfSphere ⟨_, hx⟩ hy₀ hpos
  have : CompactSpace (halfSphere Φ G) :=
    isCompact_iff_compactSpace.1 (isCompact_halfSphere Φ G)
  let e : halfSphere Φ G ≃ₜ ↥(incidenceProj 𝒢 Φ ⁻¹' {x}) :=
    { toFun := fun y => ⟨⟨(x.1, y.1), (mk_mem_incidenceSpace_iff hG hx hGmin).2 y.2⟩,
        Subtype.ext rfl⟩
      invFun := fun p => ⟨p.1.1.2, by
        have h1 : p.1.1.1 = x.1 := congrArg Subtype.val p.2
        have h2 : (p.1.1.1, p.1.1.2) ∈ incidenceSpace 𝒢 Φ := p.1.2
        rw [h1] at h2
        exact (mk_mem_incidenceSpace_iff hG hx hGmin).1 h2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (congrArg Subtype.val p.2 : p.1.1.1 = x.1).symm rfl))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isIso_pointCohomologyMap_of_homeo M e
    (isIso_pointCohomologyMap_of_contractibleSpace M (halfSphere Φ G) j)

include hfin hcomp hmin hΦ hconv in
/-- **The topological core of the affine Tverberg theorem** (the proof of Theorem 2.1 of
arXiv:2609.12483 from Lemmas 3.2 and 3.3). Let `𝒢` be a finite set of compact sets with union `D`
such that every point of `D` lies in a smallest member of `𝒢`. Let `V` be a Euclidean space of
dimension `n + 1`, `n ≥ 1`, and let `Φ : D → V` be continuous such that the images of the members of
`𝒢` are convex. Let `k` be a field.

The conclusions of the two lemmas are assumptions here: `hD` says that `Ȟⁿ(D; k) = 0`, the statement
of Lemma 3.2. The set `Y` is the closed subset of the incidence space of Lemma 3.3 (I), and `hYf`
says that its fibres over the points of the unit sphere have the Čech cohomology of a point in the
degrees below `n`; this contains that the fibres are not empty and that `H̃ʲ(Y_y) = 0` for
`j ≤ n - 1`, the statement of Lemma 3.3 (II). Then `Φ` has a zero on `D`. -/
theorem zero_mem_image_of_isIso_fibres {k : Type} [Field k] {n : ℕ} (hn : 0 < n)
    (hV : finrank ℝ V = n + 1)
    (hD : Subsingleton (cohomology PUnit.{1} ↥(⋃₀ 𝒢) ∅ (Smith.fieldCoeff.{0, u} k) n))
    {Y : Set (W × V)} (hY : IsClosed Y) (hYX : Y ⊆ incidenceSpace 𝒢 Φ)
    (hYf : ∀ y ∈ Metric.sphere (0 : V) 1, ∀ j < n,
      IsIso (pointCohomologyMap ↥{x | (x, y) ∈ Y} (Smith.fieldCoeff.{0, u} k) j)) :
    0 ∈ Φ '' ⋃₀ 𝒢 := by
  by_contra h0
  set M := Smith.fieldCoeff.{0, u} k
  have hX := (Equiv.ofBijective _ (bijective_cohomology_incidenceSpace hfin hcomp hmin hΦ hconv M
    h0 n)).symm.subsingleton
  have hYcomp : IsCompact Y := (isCompact_incidenceSpace hfin hcomp).of_isClosed_subset hY hYX
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYcomp
  have hS : ∀ p ∈ incidenceSpace 𝒢 Φ, p.2 ∈ Metric.sphere (0 : V) 1 := fun p hp => by
    obtain ⟨G, -, -, h⟩ := mem_incidenceSpace.1 hp
    exact h.1
  let i : Y → incidenceSpace 𝒢 Φ := fun p => ⟨p.1, hYX p.2⟩
  let q : incidenceSpace 𝒢 Φ → Metric.sphere (0 : V) 1 := fun p => ⟨p.1.2, hS _ p.2⟩
  have hi : Continuous i := by fun_prop
  have hq : Continuous q := by fun_prop
  have hqi : Continuous fun p : Y => q (i p) := hq.comp hi
  have hinj := (vietorisBegle_of_acyclic (M := M) (N := n) hqi hqi.isClosedMap isClosed_empty
    fun y j hj => by
      let e : ↥{x | (x, y.1) ∈ Y} ≃ₜ ↥((fun p : Y => q (i p)) ⁻¹' {y}) :=
        { toFun := fun x => ⟨⟨(x.1, y.1), x.2⟩, Subtype.ext rfl⟩
          invFun := fun p => ⟨p.1.1.1, by
            have h1 : p.1.1.2 = y.1 := congrArg Subtype.val p.2
            have h2 : (p.1.1.1, p.1.1.2) ∈ Y := p.1.2
            rwa [h1] at h2⟩
          left_inv := fun _ => rfl
          right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl
            (congrArg Subtype.val p.2 : p.1.1.2 = y.1).symm))
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact isIso_pointCohomologyMap_of_homeo M e (hYf y.1 y.2 j hj)).2 hn
  have : Nontrivial M := inferInstanceAs (Nontrivial (ULift k))
  obtain ⟨a, b, hab⟩ := nontrivial_cohomology_sphere M hV hn
  refine hab (hinj ?_)
  rw [← cohomologyMap_apply_comp hi hq hqi (fun _ => rfl) (B₁ := ∅) (empty_subset _)
      (empty_subset _) _ a,
    ← cohomologyMap_apply_comp hi hq hqi (fun _ => rfl) (B₁ := ∅) (empty_subset _)
      (empty_subset _) _ b]
  exact congrArg _ (Subsingleton.elim _ _)

end Incidence

end TopComb.PolytopeTverberg
