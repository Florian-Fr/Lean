module

public import TauCeti.Topology.CWComplex.Classical.Sphere.MappingCone
public import TopComb.KTheory.HopfInvariantOne.BaseCohomology
public import TopComb.KTheory.HopfInvariantOne.KTheorySquare
public import TopComb.KTheory.HopfInvariantOne.ModDegrees

/-!
# Hopf invariant one

Let `q > 0` be even and let `T = S^q ∪_b e^{2q}` be the space which is obtained from the sphere
`S^q` by attaching a cell of dimension `2q` along a map `b : S^{2q-1} → S^q`. If the square of
a class in `H^q(T; ℤ/2)` is different from zero, then `q = 2`, `4` or `8`. This is the theorem of
Adams. The proof is the one of Adams and Atiyah: the integer `d` which describes the squares in the
K-theory and in the cohomology of `T` is the degree of one self-map of the sphere `S^{2q}`.

* `TopComb.KTheory.TwoCellSpace.cohomologyCup_eq_zero`: the statement for the one-point
  compactification of a complex vector space.
* `TopComb.KTheory.cohomologyCup_eq_zero_of_attach`: the statement for a compact Hausdorff space `T`
  with maps `S^q → T` and `D^{2q} → T` which describe `T` as `S^q ∪_b e^{2q}`.
* `TopComb.KTheory.cohomologyCup_self_eq_zero_of_sphereMappingCone`: the statement for the mapping
  cone `TauCeti.sphereMappingCone`.
* `TopComb.KTheory.exists_cone_cup_self_eq_zero`: a summary of the properties of the mapping cone.
* `TopComb.KTheory.eq_two_or_eq_four_or_eq_eight_of_cup_self_ne_zero`: **Hopf invariant one**.

## References

* J. F. Adams, *On the non-existence of elements of Hopf invariant one*, Ann. of Math. 72 (1960),
  20–104.
* J. F. Adams and M. F. Atiyah, *K-theory and the Hopf invariant*, Quart. J. Math. Oxford 17
  (1966), 31–38.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Topology Set Metric
open scoped OnePoint

namespace TopComb.KTheory

/-- **Hopf invariant one**, for the one-point compactification `S^V` of a complex vector space. Let
`T` be the space which is obtained from `S^V` by attaching a cell of dimension `n = 2 dim_ℝ V`. If
`dim_ℂ V` is not `1`, `2` or `4`, then all products `Hᵖ(T; ℤ/2) × H^q(T; ℤ/2) → Hⁿ(T; ℤ/2)`,
`p, q > 0`, are zero. -/
theorem TwoCellSpace.cohomologyCup_eq_zero {V E T : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace T] [T2Space T]
    [CompactSpace T] (X : TwoCellSpace V E T) (hE : finrank ℝ E = 2 * finrank ℝ V)
    (h₁ : finrank ℂ V ≠ 1) (h₂ : finrank ℂ V ≠ 2) (h₄ : finrank ℂ V ≠ 4) {p q n : ℕ} (hp : p ≠ 0)
    (hq : q ≠ 0) (hn : p + q = n) (hn' : n = 2 * finrank ℝ V)
    (x : CohomologyGroup (ZMod 2) (TopCat.of T) p) (y : CohomologyGroup (ZMod 2) (TopCat.of T) q) :
    cohomologyCup hn x y = 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ (Double V) := FiniteDimensional.complexToReal _
  have hV : 0 < finrank ℝ V := finrank_pos
  let φ : (V × V) ≃ₗ[ℂ] Double V := (WithLp.linearEquiv 2 ℂ (V × V)).symm
  have hW : finrank ℝ (Double V) = 2 * finrank ℝ V := by
    rw [← (φ.restrictScalars ℝ).finrank_eq, finrank_prod, two_mul]
  have : Nontrivial (Double V) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨D, F, hF, hF'⟩ := X.exists_diagonal (by omega) (φ.restrictScalars ℝ)
  obtain ⟨c, hc⟩ := X.exists_collapse (hE.trans hW.symm)
  have hcF : Function.FactorsThrough F c := fun t t' h ↦ by
    rcases hc.eq_of_map_eq _ _ h with rfl | ⟨⟨v, rfl⟩, ⟨v', rfl⟩⟩
    · rfl
    · rw [hF', hF']
  let f : C(OnePoint (Double V), OnePoint (Double V)) := hc.isQuotientMap.lift F hcF
  have hfc : f.comp c = F := hc.isQuotientMap.lift_comp F hcF
  have hf : f ∞ = ∞ := by
    have h1 : c (X.base ∞) = ∞ := hc.map_eq _ ⟨∞, rfl⟩
    exact (congrArg f h1.symm).trans
      ((congrArg (fun g : C(T, OnePoint (Double V)) ↦ g (X.base ∞)) hfc).trans (hF' ∞))
  obtain ⟨d, hd⟩ := X.even_onePointDegree φ D hc hf (by rwa [hfc]) h₁ h₂ h₄
  obtain ⟨s, hs⟩ := D.exists_cup_eq hp hq hn x y
  obtain ⟨H⟩ := hF
  have H' : TopCat.Homotopy (TopCat.ofHom D.toSmash) (TopCat.ofHom c ≫ TopCat.ofHom f) := by
    rw [← TopCat.ofHom_comp, hfc]
    exact H
  have h3 : cohomologyMap (K := ZMod 2) (TopCat.ofHom f) n s = 0 := by
    rw [cohomologyMap_eq_onePointDegree_smul (hW.trans hn'.symm), hd, ← two_mul, mul_smul,
      ← Int.cast_smul_eq_zsmul (ZMod 2)]
    exact zero_smul _ _
  rw [hs]
  refine (ConcreteCategory.congr_hom (H'.congr_singularCohomologyMap
    (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n) s).trans ?_
  rw [TopCat.singularCohomologyMap_comp]
  exact (congrArg (cohomologyMap (TopCat.ofHom c) n) h3).trans (map_zero _)

/-- **Hopf invariant one for a space `T = S^q ∪_b e^{2q}`.** Let `T` be a compact Hausdorff space
with an injective map `j : S^q → T` and a map `Φ : D^{2q} → T` with `Φ(x) = j(b(x))` for `|x| = 1`,
which is injective on the open ball with values in the complement of `j(S^q)`, and such that the
images cover `T`. If `q > 0` is even and `q ≠ 2, 4, 8`, then `x ⌣ x = 0` for all
`x ∈ H^q(T; ℤ/2)`. -/
theorem cohomologyCup_eq_zero_of_attach {q n : ℕ} (hq : Even q) (h₀ : q ≠ 0) (h₂ : q ≠ 2)
    (h₄ : q ≠ 4) (h₈ : q ≠ 8) (hn : q + q = n) {E F T : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (hE : finrank ℝ E = 2 * q) (hF : finrank ℝ F = q + 1) (j : C(sphere (0 : F) 1, T))
    (Φ : C(closedBall (0 : E) 1, T)) (b : C(sphere (0 : E) 1, sphere (0 : F) 1))
    (hj : Function.Injective j)
    (hb : ∀ x : sphere (0 : E) 1, Φ ⟨x, sphere_subset_closedBall x.2⟩ = j (b x))
    (hΦ : ∀ x y : closedBall (0 : E) 1, ‖(x : E)‖ < 1 → Φ x = Φ y → x = y)
    (hΦj : ∀ (x : closedBall (0 : E) 1) v, ‖(x : E)‖ < 1 → Φ x ≠ j v)
    (hT : ∀ t, (∃ v, j v = t) ∨ ∃ x, Φ x = t)
    (x : CohomologyGroup (ZMod 2) (TopCat.of T) q) : cohomologyCup hn x x = 0 := by
  obtain ⟨k, hk⟩ := hq
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let e₀ : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  let V := EuclideanSpace ℂ (Fin k)
  have hV : finrank ℂ V = k := finrank_euclideanSpace_fin
  have hV' : finrank ℝ V = q := by rw [finrank_real_of_complex, hV, hk, two_mul]
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨X, -⟩ := TwoCellSpace.exists_of_sphere (V := V) (by omega) j Φ b e₀ hj hb hΦ hΦj hT
  exact X.cohomologyCup_eq_zero (by rw [hE, hV']) (by omega) (by omega) (by omega) h₀ h₀ hn
    (by omega) x x

section Cone

open TauCeti

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (b : C(sphere (0 : E) 1, sphere (0 : F) 1))

/-- The inclusion `S(F) → S(F) ∪_b D(E)` in the mapping cone of `b : S(E) → S(F)`. -/
def coneBase : C(sphere (0 : F) 1, sphereMappingCone b) :=
  ⟨fun v ↦ ⟨((v : F), 0), (mem_sphereMappingCone b).2 (.inl ⟨v, v.2, rfl⟩)⟩, by fun_prop⟩

/-- The characteristic map `D(E) → S(F) ∪_b D(E)` of the cell of the mapping cone. -/
def coneCell : C(closedBall (0 : E) 1, sphereMappingCone b) :=
  ⟨fun x ↦ ⟨sphereMappingConeDiskMap b x, (mem_sphereMappingCone b).2 (.inr ⟨x, x.2, rfl⟩)⟩,
    ((continuous_sphereMappingConeDiskMap b).comp continuous_subtype_val).subtype_mk _⟩

theorem coneBase_injective : Function.Injective (coneBase b) := fun _ _ h ↦
  Subtype.ext (congrArg (fun p : sphereMappingCone b ↦ p.1.1) h)

theorem coneCell_coe (x : sphere (0 : E) 1) :
    coneCell b ⟨x, sphere_subset_closedBall x.2⟩ = coneBase b (b x) :=
  Subtype.ext (sphereMappingConeDiskMap_coe_sphere b x)

theorem coneCell_injective (x y : closedBall (0 : E) 1) (hx : ‖(x : E)‖ < 1)
    (h : coneCell b x = coneCell b y) : x = y := by
  have h1 : sphereMappingConeDiskMap b x = sphereMappingConeDiskMap b y := congrArg Subtype.val h
  have h2 : ‖(x : E)‖ = ‖(y : E)‖ := by
    rw [← norm_sphereMappingConeDiskMap_fst b, h1, norm_sphereMappingConeDiskMap_fst]
  have h3 := congrArg Prod.snd h1
  rw [sphereMappingConeDiskMap_snd, sphereMappingConeDiskMap_snd, ← h2] at h3
  exact Subtype.ext (smul_right_injective E (sub_ne_zero.2 hx.ne') h3)

theorem coneCell_ne_coneBase (x : closedBall (0 : E) 1) (v : sphere (0 : F) 1)
    (hx : ‖(x : E)‖ < 1) : coneCell b x ≠ coneBase b v := fun h ↦ by
  have h1 : sphereMappingConeDiskMap b x = ((v : F), 0) := congrArg Subtype.val h
  have h2 := norm_sphereMappingConeDiskMap_fst b (x : E)
  rw [h1, norm_eq_of_mem_sphere] at h2
  exact hx.ne h2.symm

theorem exists_coneBase_or_coneCell (t : sphereMappingCone b) :
    (∃ v, coneBase b v = t) ∨ ∃ x, coneCell b x = t := by
  obtain ⟨t, ht⟩ := t
  rcases (mem_sphereMappingCone b).1 ht with ⟨a, ha, h⟩ | ⟨x, hx, h⟩
  · exact .inl ⟨⟨a, ha⟩, Subtype.ext h⟩
  · exact .inr ⟨⟨x, hx⟩, Subtype.ext h⟩

theorem compactSpace_sphereMappingCone [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    CompactSpace (sphereMappingCone b) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ _
  have : ProperSpace F := FiniteDimensional.proper ℝ _
  have h : sphereMappingCone b = (fun a ↦ (a, 0)) '' sphere (0 : F) 1 ∪
      sphereMappingConeDiskMap b '' closedBall 0 1 := Set.ext fun p ↦ mem_sphereMappingCone b
  rw [← isCompact_iff_compactSpace, h]
  exact ((isCompact_sphere _ _).image (by fun_prop)).union
    ((isCompact_closedBall _ _).image (continuous_sphereMappingConeDiskMap b))

theorem isClosedEmbedding_coneBase [FiniteDimensional ℝ F] : IsClosedEmbedding (coneBase b) :=
  have : ProperSpace F := FiniteDimensional.proper ℝ _
  (coneBase b).continuous.isClosedEmbedding (coneBase_injective b)

/-- In the mapping cone of `b` the map `b` is homotopic to a constant map. -/
theorem coneBase_comp_nullhomotopic : ((coneBase b).comp b).Nullhomotopic := by
  refine ⟨coneCell b ⟨0, mem_closedBall_self zero_le_one⟩,
    ⟨⟨⟨fun p ↦ coneCell b (TwoCellSpace.polar E (unitInterval.symm p.1, p.2)), by fun_prop⟩,
      fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · refine Eq.trans (congrArg (coneCell b) (Subtype.ext ?_)) (coneCell_coe b x)
    change ((unitInterval.symm 0 : unitInterval) : ℝ) • (x : E) = x
    rw [unitInterval.symm_zero, Icc.coe_one, one_smul]
  · refine congrArg (coneCell b) (Subtype.ext ?_)
    change ((unitInterval.symm 1 : unitInterval) : ℝ) • (x : E) = 0
    rw [unitInterval.symm_one, Icc.coe_zero, zero_smul]

/-- **Cohomology of the mapping cone.** The restriction `Hᵐ(S(F) ∪_b D(E); K) → Hᵐ(S(F); K)` is
surjective for `m + 1 ≠ dim E`. -/
theorem cohomologyMap_coneBase_surjective {K : Type} [CommRing K] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [Nontrivial E] {m : ℕ} (hm : m + 1 ≠ finrank ℝ E) :
    Function.Surjective (cohomologyMap (K := K) (TopCat.ofHom (coneBase b)) m) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let e₀ : sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  have : Nontrivial F := ⟨b e₀, 0, by
    rw [← norm_ne_zero_iff, norm_eq_of_mem_sphere]
    exact one_ne_zero⟩
  have hF : 0 < finrank ℝ F := finrank_pos
  obtain ⟨X, τ, -, hX⟩ := TwoCellSpace.exists_of_sphere
    (V := EuclideanSpace ℝ (Fin (finrank ℝ F - 1)))
    (by rw [finrank_euclideanSpace_fin]; omega) (coneBase b) (coneCell b) b e₀
    (coneBase_injective b) (coneCell_coe b) (coneCell_injective b) (coneCell_ne_coneBase b)
    (exists_coneBase_or_coneCell b)
  let t : TopCat.of (OnePoint (EuclideanSpace ℝ (Fin (finrank ℝ F - 1)))) ≅
      TopCat.of (sphere (0 : F) 1) := TopCat.isoOfHomeo τ
  have h1 : TopCat.ofHom X.base = t.hom ≫ TopCat.ofHom (coneBase b) := TopCat.ext hX
  have h2 := X.cohomologyMap_base_surjective (K := K) hm
  have h3 : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) t.hom m) :=
    ((singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) m).map_isIso
      t.hom.op)
  intro y
  obtain ⟨z, hz⟩ := h2 (cohomologyMap t.hom m y)
  refine ⟨z, ((ConcreteCategory.isIso_iff_bijective _).1 h3).1 (Eq.trans ?_ hz)⟩
  rw [h1]
  exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) t.hom (TopCat.ofHom (coneBase b)) m) z).symm

/-- **Hopf invariant one** (Adams): if `q > 0` is even and different from `2`, `4` and `8`, then for
every map `b : S^{2q-1} → S^q` the squares `x ⌣ x` of the classes `x ∈ H^q(S^q ∪_b e^{2q}; ℤ/2)` are
zero. -/
theorem cohomologyCup_self_eq_zero_of_sphereMappingCone {q n : ℕ} (hq : Even q) (h₀ : q ≠ 0)
    (h₂ : q ≠ 2) (h₄ : q ≠ 4) (h₈ : q ≠ 8) (hn : q + q = n) [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hE : finrank ℝ E = 2 * q) (hF : finrank ℝ F = q + 1)
    (x : CohomologyGroup (ZMod 2) (TopCat.of (sphereMappingCone b)) q) :
    cohomologyCup hn x x = 0 :=
  have := compactSpace_sphereMappingCone b
  cohomologyCup_eq_zero_of_attach hq h₀ h₂ h₄ h₈ hn hE hF (coneBase b) (coneCell b) b
    (coneBase_injective b) (coneCell_coe b) (coneCell_injective b) (coneCell_ne_coneBase b)
    (exists_coneBase_or_coneCell b) x

/-- **Hopf invariant one** (Adams): let `q > 0` be even and `b : S^{2q-1} → S^q` a map. If
`x ⌣ x ≠ 0` for some `x ∈ H^q(S^q ∪_b e^{2q}; ℤ/2)`, then `q` is `2`, `4` or `8`. -/
theorem eq_two_or_eq_four_or_eq_eight_of_cup_self_ne_zero {q n : ℕ} (hq : Even q) (h₀ : q ≠ 0)
    (hn : q + q = n) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hE : finrank ℝ E = 2 * q)
    (hF : finrank ℝ F = q + 1) (x : CohomologyGroup (ZMod 2) (TopCat.of (sphereMappingCone b)) q)
    (hx : cohomologyCup hn x x ≠ 0) : q = 2 ∨ q = 4 ∨ q = 8 := by
  by_contra h
  simp only [not_or] at h
  exact hx (cohomologyCup_self_eq_zero_of_sphereMappingCone b hq h₀ h.1 h.2.1 h.2.2 hn hE hF x)

/-- **A space in which `b` is null-homotopic and all squares are zero.** Let `q > 0` be even and
different from `2`, `4` and `8`, and let `b : S^{2q-1} → S^q` be a map. There is a space `C`, the
mapping cone of `b`, with an embedding `i : S^q → C` such that `i ∘ b` is homotopic to a constant
map, every class of `H^q(S^q; ℤ/2)` extends to `C`, and `x ⌣ x = 0` for all `x ∈ H^q(C; ℤ/2)`. -/
theorem exists_cone_cup_self_eq_zero {q n : ℕ} (hq : Even q) (h₀ : q ≠ 0) (h₂ : q ≠ 2)
    (h₄ : q ≠ 4) (h₈ : q ≠ 8) (hn : q + q = n) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hE : finrank ℝ E = 2 * q) (hF : finrank ℝ F = q + 1) :
    ∃ (C : Type) (_ : TopologicalSpace C) (i : C(sphere (0 : F) 1, C)), IsClosedEmbedding i ∧
      (i.comp b).Nullhomotopic ∧
      Function.Surjective (cohomologyMap (K := ZMod 2) (TopCat.ofHom i) q) ∧
      ∀ x : CohomologyGroup (ZMod 2) (TopCat.of C) q, cohomologyCup hn x x = 0 :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  ⟨sphereMappingCone b, inferInstance, coneBase b, isClosedEmbedding_coneBase b,
    coneBase_comp_nullhomotopic b, cohomologyMap_coneBase_surjective b (by
      obtain ⟨k, hk⟩ := hq
      omega),
    cohomologyCup_self_eq_zero_of_sphereMappingCone b hq h₀ h₂ h₄ h₈ hn hE hF⟩

end Cone

end TopComb.KTheory
