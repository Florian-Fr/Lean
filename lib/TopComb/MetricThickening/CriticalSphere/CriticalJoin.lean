module

public import TopComb.MetricThickening.CriticalSphere.CriticalOuter
public import TopComb.MetricThickening.CriticalSphere.DiskJoin
public import TopComb.MetricThickening.CriticalSphere.SphereChordal
public import TopComb.Rips.Critical.RegularSimplex

@[expose] public section

/-!
# The homotopy type of the critical thickening as a join

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Topology CategoryTheory
open CategoryTheory.Limits
open scoped RealInnerProductSpace Classical ContinuousMap

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The critical thickening is obtained by attaching the smaller simplex disks to the
superlevel set of the barycenter norm. -/
def criticalJoinEquiv (hdim : 0 < Module.finrank ℝ E) [Nonempty (zeroMeanLaws E)] :
    CriticalThickening E ≃ₕ QuotientJoin (AngSphere E) (zeroMeanLaws E) := by
  let M := ↥(zeroMeanLaws E)
  let D := ↥(CriticalBall E)
  let Z := ↥(criticalOuterLaws E)
  let S := AngSphere E
  let X := CriticalThickening E
  let J := QuotientJoin S M
  let m₀ : M := Classical.choice inferInstance
  letI : Nonempty S := ⟨m₀.1.1.support_nonempty.choose⟩
  letI : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_zeroMeanLaws hdim)
  let i := TopCat.ofHom (sphereProdToBall : C(S × M, D × M))
  let j := TopCat.ofHom (⟨fun p : D × M => diskChart E p.1 p.2, continuous_diskChart⟩ : C(D × M,X))
  let k := TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(Z,X))
  have h₂ : ∀ p : S × M, j (i p) ∈ criticalOuterLaws E := by
    intro p
    change criticalDiskRadius E ≤ ‖sphereMean (diskChart E (sphereToBall p.1) p.2).1‖
    rw [sphereMean_diskChart hdim, norm_smul, Real.norm_of_nonneg (criticalDiskRadius_pos hdim).le]
    change criticalDiskRadius E ≤ criticalDiskRadius E * ‖(p.1 : E)‖
    rw [AngSphere.coe_norm, mul_one]
  let g := TopCat.ofHom (⟨fun p => ⟨j (i p), h₂ p⟩,
    (j.hom.continuous.comp i.hom.continuous).subtype_mk h₂⟩ : C(S × M, Z))
  have hj : IsClosedEmbedding j := by
    have hc : IsClosed (criticalDiskLaws E) := by
      change IsClosed {μ : X | ‖sphereMean μ.1‖ ≤ criticalDiskRadius E}
      exact isClosed_le (continuous_sphereMean.comp continuous_subtype_val).norm continuous_const
    exact hc.isClosedEmbedding_subtypeVal.comp (criticalDiskHomeomorph hdim).isClosedEmbedding
  have hk0 : IsClosed (criticalOuterLaws E) := by
    change IsClosed {μ : X | criticalDiskRadius E ≤ ‖sphereMean μ.1‖}
    exact isClosed_le continuous_const (continuous_sphereMean.comp continuous_subtype_val).norm
  have hk : IsClosedEmbedding k := hk0.isClosedEmbedding_subtypeVal
  have hw : i ≫ j = g ≫ k := rfl
  have hcover : range j ∪ range k = univ := by
    apply Set.eq_univ_of_forall
    intro μ
    rcases le_total ‖sphereMean μ.1‖ (criticalDiskRadius E) with h | h
    · obtain ⟨p, hp⟩ := diskChart_surjective hdim ⟨μ,h⟩
      exact Or.inl ⟨p,hp⟩
    · exact Or.inr ⟨⟨μ,h⟩,rfl⟩
  have hmeet (p : D × M) (μ : Z) (h : j p = k μ) : ∃ s, i s = p ∧ g s = μ := by
    have ha := criticalDiskRadius_pos hdim
    have hp : criticalDiskRadius E ≤ ‖sphereMean (j p).1‖ := h ▸ μ.2
    change criticalDiskRadius E ≤ ‖sphereMean (diskChart E p.1 p.2).1‖ at hp
    rw [sphereMean_diskChart hdim, norm_smul, Real.norm_of_nonneg ha.le] at hp
    have hz : ‖(p.1 : E)‖ = 1 :=
      le_antisymm (norm_criticalBall_le p.1)
        (le_of_mul_le_mul_left (by simpa only [mul_one] using hp) ha)
    let x : S := AngSphere.ofSphere ⟨p.1, Metric.mem_sphere.mpr (by rwa [dist_zero_right])⟩
    have h' : i (x,p.2) = p := rfl
    exact ⟨(x,p.2), h', Subtype.ext (by change j (i (x,p.2)) = k μ; rwa [h'])⟩
  have hP := IsPushout.of_isClosedEmbedding_of_range_union_range hw hj hk hcover hmeet
  let j' := TopCat.ofHom (ballJoinMap : C(D × M,J))
  let k' := TopCat.ofHom (QuotientJoin.inX m₀ : C(S,J))
  let a := TopCat.ofHom (ContinuousMap.fst : C(S × M,S))
  have hQ : IsPushout i a j' k' := isPushout_diskJoin m₀
  let e := criticalOuterHomotopyEquiv (E := E) hdim
  let f := TopCat.ofHom e.toFun
  let f' := TopCat.ofHom e.invFun
  have hf : g ≫ f = a := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro p
    change e.toFun (g p) = p.1
    rw [criticalOuterHomotopyEquiv_apply]
    apply AngSphere.ext
    rw [AngSphere.coe_normalize]
    change ‖sphereMean (diskChart E (sphereToBall p.1) p.2).1‖⁻¹ •
      sphereMean (diskChart E (sphereToBall p.1) p.2).1 = _
    rw [sphereMean_diskChart hdim]
    change ‖criticalDiskRadius E • (p.1 : E)‖⁻¹ • (criticalDiskRadius E • (p.1 : E)) = _
    rw [norm_smul, AngSphere.coe_norm, mul_one,
      Real.norm_of_nonneg (criticalDiskRadius_pos hdim).le,
      smul_smul, inv_mul_cancel₀ (criticalDiskRadius_pos hdim).ne', one_smul]
  let F := hP.desc j' (f ≫ k') (by rw [← Category.assoc, hf]; exact hQ.w)
  have hG := hP.exists_homotopic_id_of_homotopic_id hQ
    isEmbedding_sphereProdToBall hep_sphereProdToBall hf e.left_inv e.right_inv
    (F := F) (hP.inl_desc _ _ _) (hP.inr_desc _ _ _)
  exact ⟨F.hom, hG.choose.hom, hG.choose_spec.2.1, hG.choose_spec.2.2⟩

/-- The chordal critical thickening has the same join model. -/
def criticalChordalJoinEquiv (hdim : 0 < Module.finrank ℝ E) [Nonempty (zeroMeanLaws E)] :
    ComplexThickening (vietorisRipsLe (Metric.sphere (0 : E) 1) (regularSimplexChord E)) ≃ₕ
      QuotientJoin (AngSphere E) (zeroMeanLaws E) :=
  (criticalChordAngleHomeomorph hdim).toHomotopyEquiv.trans (criticalJoinEquiv hdim)


abbrev SphereAmbient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

def referenceSimplexVertex (n : ℕ) (i : Fin (n + 2)) : AngSphere (SphereAmbient n) :=
  AngSphere.ofSphere (Rips.RegularSimplex.vertex n i)

theorem referenceSimplexVertex_injective (n : ℕ) :
    Function.Injective (referenceSimplexVertex n) := by
  intro i j h
  by_contra hij
  have hh := Rips.RegularSimplex.inner_vertex_ne hij
  change ⟪(referenceSimplexVertex n i : SphereAmbient n),
    (referenceSimplexVertex n j : SphereAmbient n)⟫ = _ at hh
  rw [h, real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow] at hh
  have hneg : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

def referenceSimplex (n : ℕ) : Finset (AngSphere (SphereAmbient n)) :=
  Finset.univ.image (referenceSimplexVertex n)

theorem isRegular_referenceSimplex (n : ℕ) : IsRegularSphereSimplex (referenceSimplex n) := by
  constructor
  · rw [referenceSimplex, Finset.card_image_of_injective _ (referenceSimplexVertex_injective n)]
    simp [Nat.add_assoc]
  · simp only [referenceSimplex, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    have hh := Rips.RegularSimplex.inner_vertex_ne (fun hij : i = j => h (congrArg _ hij))
    simpa [SphereAmbient, referenceSimplexVertex] using hh

theorem referenceSimplex_mem (n : ℕ) :
    referenceSimplex n ∈ vietorisRipsLe (AngSphere (SphereAmbient n))
      (regularSimplexAngle (SphereAmbient n)) := by
  refine ⟨Finset.univ_nonempty.image _, ?_⟩
  intro x hx y hy
  by_cases h : x = y
  · rw [h, dist_self]
    exact arccos_nonneg _
  rw [AngSphere.dist_eq_arccos, (isRegular_referenceSimplex n).2 x hx y hy h]
  rfl

/-- The point of the simplex parameter space coming from the reference simplex. -/
def referenceUniformLaw (n : ℕ) : zeroMeanLaws (SphereAmbient n) :=
  regularUniformLawOfFace (by simp [SphereAmbient]) _ (referenceSimplex_mem n)
    (isRegular_referenceSimplex n)

/-- The angular critical thickening is homotopy equivalent to the join with the space of
uniform laws on regular simplices. -/
def theorem_5_4_geodesic_moduli (n : ℕ) :
    CriticalThickening (SphereAmbient n) ≃ₕ
      QuotientJoin (AngSphere (SphereAmbient n)) (zeroMeanLaws (SphereAmbient n)) :=
  letI : Nonempty (zeroMeanLaws (SphereAmbient n)) := ⟨referenceUniformLaw n⟩
  criticalJoinEquiv (by simp [SphereAmbient])

/-- The chordal critical thickening is homotopy equivalent to the same join. -/
def theorem_5_4_chordal_moduli (n : ℕ) :
    ComplexThickening (vietorisRipsLe (Metric.sphere (0 : SphereAmbient n) 1)
      (regularSimplexChord (SphereAmbient n))) ≃ₕ
      QuotientJoin (AngSphere (SphereAmbient n)) (zeroMeanLaws (SphereAmbient n)) :=
  (criticalChordAngleHomeomorph (by simp [SphereAmbient])).toHomotopyEquiv.trans
    (theorem_5_4_geodesic_moduli n)

end TopComb.CriticalSphere
