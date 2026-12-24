module

public import Mathlib.Analysis.Complex.Isometry
public import TopComb.EquivariantHopf.RepresentationSpheres.MarkSigns
public import TopComb.EquivariantHopf.RepresentationSpheres.SingleOrbitType
public import TopComb.EquivariantHopf.RepresentationSpheres.SphereDegrees

/-!
# Power maps between spheres of sums of characters

Let `χᵢ` and `ψᵢ = χᵢ ^ mᵢ` be characters of a group `G`. The power maps with the exponents `mᵢ` on
the coordinates give a `G`-map from the unit sphere of `⊕ χᵢ` to the unit sphere of `⊕ ψᵢ` of degree
`∏ mᵢ`. If `G` is finite and commutative, all `χᵢ` and `ψᵢ` have the same kernel `K`, and
`∏ mᵢ ≡ ± 1` modulo `|G / K|`, then the unit spheres are `G`-homotopy equivalent.

* `TopComb.diagonalRep`: the representation `⊕ χᵢ` on `ℂⁿ`;
* `TopComb.RadialMap.degree_pows`: the degree of the power maps;
* `TopComb.gHomotopyEquivalent_diagonalRep`: the homotopy equivalence.
-/

@[expose] public section

noncomputable section

open Set Metric Module MulAction

namespace TopComb

open HomotopyRep ConeCohomology HomotopySphere

/-- The product of the power maps with exponents `tᵢ` has degree `∏ tᵢ`. -/
theorem RadialMap.degree_pows {ι : Type} [Fintype ι] (t : ι → ℤ) :
    (RadialMap.pows t).degree = ∏ i, t i := by
  let u := Fintype.equivFin ι
  have h1 := RadialMap.degree_prod_pows (E := EuclideanSpace ℂ (Fin 0)) (by
    rw [finrank_zero_of_subsingleton]; exact zero_ne_one) (RadialMap.id _) (t ∘ u.symm)
  rw [RadialMap.degree_prod_of_subsingleton, RadialMap.degree_id, one_mul] at h1
  rw [← u.symm.prod_comp t]
  refine Eq.trans ?_ h1
  exact (RadialMap.degree_conj (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ u) (RadialMap.pows t)
    (RadialMap.pows (t ∘ u.symm)) fun x ↦ rfl).symm

section Diagonal

variable {G ι : Type*} [Group G] [Fintype ι]

/-- The sum of the characters `χᵢ`, as an orthogonal representation on `ℂⁿ`. -/
def diagonalRep (χ : ι → G →* Circle) : G →* (EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι) where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 fun i ↦ rotation (χ i g)
  map_one' := by
    ext x i
    change (χ i 1 : ℂ) * x i = x i
    rw [map_one, Circle.coe_one, one_mul]
  map_mul' g h := by
    ext x i
    change (χ i (g * h) : ℂ) * x i = χ i g * (χ i h * x i)
    rw [map_mul, Circle.coe_mul, mul_assoc]

/-- The action on the coordinates. -/
@[simp]
theorem diagonalRep_apply (χ : ι → G →* Circle) (g : G) (x : EuclideanSpace ℂ ι) (i : ι) :
    diagonalRep χ g x i = χ i g * x i := rfl

variable {χ ψ : ι → G →* Circle} {m : ι → ℤ}

/-- The power maps are equivariant from `⊕ χᵢ` to `⊕ χᵢ ^ mᵢ`. -/
theorem pows_diagonalRep (h : ∀ i g, ψ i g = χ i g ^ m i) (g : G) (x : EuclideanSpace ℂ ι) :
    RadialMap.pows m (diagonalRep χ g x) = diagonalRep ψ g (RadialMap.pows m x) := by
  ext i
  rw [RadialMap.pows_apply, diagonalRep_apply, diagonalRep_apply, RadialMap.pow_mul,
    RadialMap.pows_apply, h, Circle.coe_zpow]

/-- The `G`-map of unit spheres given by the power maps. -/
def powersGMap (h : ∀ i g, ψ i g = χ i g ^ m i) :
    GMap G (RepSphere (diagonalRep χ)) (RepSphere (diagonalRep ψ)) :=
  ⟨(RadialMap.pows m).sphereMap, fun g x ↦ Subtype.ext (pows_diagonalRep h g x.1)⟩

/-- A vector is fixed by `g` if and only if `χᵢ(g) = 1` for all nonzero coordinates `xᵢ`. -/
theorem diagonalRep_eq_self_iff (g : G) (x : EuclideanSpace ℂ ι) :
    diagonalRep χ g x = x ↔ ∀ i, x i ≠ 0 → g ∈ (χ i).ker := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [diagonalRep_apply, MonoidHom.mem_ker, ← Circle.coe_eq_one]
  exact ⟨fun h h0 ↦ mul_right_cancel₀ h0 (h.trans (one_mul _).symm), fun h ↦ by
    by_cases h0 : x i = 0
    · rw [h0, mul_zero]
    · rw [h h0, one_mul]⟩

/-- If all characters have the kernel `K`, then `K` is the isotropy group of all points of the unit
sphere. -/
theorem stabilizer_diagonalRep {K : Subgroup G} (h : ∀ i, (χ i).ker = K)
    (x : RepSphere (diagonalRep χ)) : stabilizer G x = K := by
  ext g
  rw [mem_stabilizer_iff]
  refine Subtype.ext_iff.trans ?_
  refine (diagonalRep_eq_self_iff g x.1).trans ⟨fun hg ↦ ?_, fun hg i _ ↦ (h i).ge hg⟩
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ 0 := by
    by_contra! h0
    have h1 := mem_sphere_zero_iff_norm.1 x.2
    rw [show x.1 = 0 from PiLp.ext h0, norm_zero] at h1
    exact zero_ne_one h1
  exact (h i).le (hg i hi)

end Diagonal

section Equivalence

variable {G ι : Type} [CommGroup G] [Finite G] [Fintype ι] {χ ψ : ι → G →* Circle} {m : ι → ℤ}
  {K : Subgroup G}

/-- If the characters `χᵢ` and `ψᵢ = χᵢ ^ mᵢ` have the kernel `K` and `∏ mᵢ ≡ ± 1` modulo `|G / K|`,
then the unit spheres of `⊕ χᵢ` and `⊕ ψᵢ` are `G`-homotopy equivalent. -/
theorem gHomotopyEquivalent_diagonalRep (h : ∀ i g, ψ i g = χ i g ^ m i)
    (hχ : ∀ i, (χ i).ker = K) (hψ : ∀ i, (ψ i).ker = K) (δ : ℤˣ)
    (hm : ∏ i, m i ≡ δ [ZMOD Nat.card (G ⧸ K)]) :
    GHomotopyEquivalent G (RepSphere (diagonalRep χ)) (RepSphere (diagonalRep ψ)) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain rfl : χ = ψ := Subsingleton.elim _ _
    exact .of_homeomorph (.refl _) fun _ _ ↦ rfl
  have hX := (ordinary_repSphere (diagonalRep χ)).toGeometric
  have hY := (ordinary_repSphere (diagonalRep ψ)).toGeometric
  have hd : RepSphere.dim (diagonalRep ψ) = RepSphere.dim (diagonalRep χ) := by
    funext H
    refine congrArg (fun S : Submodule ℝ (EuclideanSpace ℂ ι) ↦ finrank ℝ S)
      (Submodule.ext fun v ↦ forall₂_congr fun g _ ↦ ?_)
    rw [diagonalRep_eq_self_iff, diagonalRep_eq_self_iff]
    simp only [hχ, hψ]
  rw [hd] at hY
  have hK : RepSphere.dim (diagonalRep χ) K = finrank ℝ (EuclideanSpace ℂ ι) := by
    have : RepSphere.fixedSpace (diagonalRep χ) K = ⊤ := eq_top_iff.2 fun v _ g hg ↦
      (diagonalRep_eq_self_iff g v).2 fun i _ ↦ (hχ i).ge hg
    rw [RepSphere.dim, this, finrank_top]
  have hr : 2 ≤ finrank ℝ (EuclideanSpace ℂ ι) := by
    rw [← finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ ι), Complex.finrank_real_complex,
      finrank_euclideanSpace]
    have := Fintype.card_pos (α := ι)
    omega
  obtain ⟨oX⟩ := exists_repOrientation' hX
  obtain ⟨oY⟩ := exists_repOrientation' hY
  -- the fixed sets of `K` are the unit spheres of `ℂⁿ`
  let e {χ : ι → G →* Circle} (hχ : ∀ i, (χ i).ker = K) :
      fixedPoints K (RepSphere (diagonalRep χ)) ≃ₜ sphere (0 : EuclideanSpace ℂ ι) 1 :=
    (Homeomorph.setCongr (eq_univ_of_forall fun x g ↦
      mem_stabilizer_iff.1 ((stabilizer_diagonalRep hχ x).ge g.2))).trans (Homeomorph.Set.univ _)
  have hiX := hX.spheres K (isClosed_discrete _)
  have hiY := hY.spheres K (isClosed_discrete _)
  obtain ⟨a⟩ := nonempty_equiv_int hiX
  obtain ⟨b⟩ := nonempty_equiv_int hiY
  let f := powersGMap h
  have h1 : Associated (degreeFunction oX oY f K) (∏ i, m i) := by
    refine (associated_degreeFunction_coneDegree oX oY f hiX hiY a b).trans ?_
    refine (associated_coneDegree hiX a b ((e hχ).trans (e hψ).symm).toHomotopyEquiv _).trans ?_
    refine .of_eq ?_
    rw [← RadialMap.degree_pows, ← RadialMap.coneDegree_sphereMap (by omega), hK]
    refine ConeCohomology.degree_conj _ (e hχ).toHomotopyEquiv _ _ ?_
    have h2 : (e hχ).toHomotopyEquiv.toFun.comp
        (((e hχ).trans (e hψ).symm).toHomotopyEquiv.invFun.comp (fixedPointsMap f.1 f.2 K)) =
        (RadialMap.pows m).sphereMap.comp (e hχ).toHomotopyEquiv.toFun :=
      ContinuousMap.ext fun x ↦ (e hχ).apply_symm_apply _
    rw [h2]
  obtain ⟨u, hu⟩ := h1.symm
  have hW : Nat.card (NormalizerQuotient K) = Nat.card (G ⧸ K) :=
    BurnsideRing.card_weylGroup_of_comm K
  refine gHomotopyEquivalent_of_stabilizer hX hY oX oY (stabilizer_diagonalRep hχ)
    (stabilizer_diagonalRep hψ) (hK ▸ hr) f (δ * u) ?_
  rw [hW, ← hu, Units.val_mul]
  exact hm.mul_right _

end Equivalence

end TopComb
