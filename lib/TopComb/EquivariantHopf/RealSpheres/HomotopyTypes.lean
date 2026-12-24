module

public import TopComb.EquivariantHopf.RealSpheres.KernelParts
public import TopComb.EquivariantHopf.RepresentationSpheres.KernelSummands

/-!
# Homotopy equivalent unit spheres of real representations

Let `V` and `W` be real orthogonal representations of a finite commutative group `G`. If `S(V)` and
`S(W)` are `G`-homotopy equivalent, then `S(V(H))` and `S(W(H))` are `G`-homotopy equivalent for all
subgroups `H` (`TopComb.RealRep.gHomotopyEquivalent_partSphere`; T. tom Dieck, *Transformation
Groups*, II(5.19), Exercise 1).

If `G / H` has at most two elements, `G` acts on `V(H)` by `± 1`, and `S(V(H))` is determined by the
dimension of `V(H)`. Let `P` be the set of these groups. The orthogonal sum of `V` and `V(P)` is
isomorphic to a unitary representation, which has the same summands as `V` for the groups `H ∉ P`.
The join of `S(V)` and `S(V(P))` is the unit sphere of this representation, so that the statement
for `H ∉ P` follows from the one for unitary representations
(`TopComb.UnitaryRep.gHomotopyEquivalent_kernelPart`).
-/

@[expose] public section

noncomputable section

open Module Metric MulAction
open scoped InnerProductSpace

namespace TopComb

/-! ### Sums of characters as unitary representations -/

section Diagonal

variable {G : Type*} [Group G] {J : Type} [Fintype J]

/-- The sum of the characters `χⱼ` as a unitary representation. -/
def unitaryDiagonalRep (χ : J → G →* Circle) :
    G →* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) where
  toFun g :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ (χ j g : ℂ) * x j
      invFun := fun x ↦ WithLp.toLp 2 fun j ↦ (χ j g⁻¹ : ℂ) * x j
      map_add' := fun x y ↦ PiLp.ext fun j ↦ mul_add _ _ _
      map_smul' := fun c x ↦ PiLp.ext fun j ↦ mul_left_comm _ _ _
      left_inv := fun x ↦ PiLp.ext fun j ↦ by
        change (χ j g⁻¹ : ℂ) * (χ j g * x j) = x j
        rw [← mul_assoc, ← Circle.coe_mul, ← map_mul, inv_mul_cancel, map_one, Circle.coe_one,
          one_mul]
      right_inv := fun x ↦ PiLp.ext fun j ↦ by
        change (χ j g : ℂ) * (χ j g⁻¹ * x j) = x j
        rw [← mul_assoc, ← Circle.coe_mul, ← map_mul, mul_inv_cancel, map_one, Circle.coe_one,
          one_mul]
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
        change ‖(χ j g : ℂ) * x j‖ ^ 2 = _
        rw [norm_mul, Circle.norm_coe, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun x ↦ PiLp.ext fun j ↦ by
    change (χ j 1 : ℂ) * x j = x j
    rw [map_one, Circle.coe_one, one_mul]
  map_mul' g h := LinearIsometryEquiv.ext fun x ↦ PiLp.ext fun j ↦ by
    change (χ j (g * h) : ℂ) * x j = χ j g * (χ j h * x j)
    rw [map_mul, Circle.coe_mul, mul_assoc]

theorem unitaryDiagonalRep_basisFun (χ : J → G →* Circle) (g : G) (j : J) :
    unitaryDiagonalRep χ g (EuclideanSpace.basisFun J ℂ j) =
      (χ j g : ℂ) • EuclideanSpace.basisFun J ℂ j := by
  classical
  refine PiLp.ext fun i ↦ ?_
  change (χ i g : ℂ) * EuclideanSpace.basisFun J ℂ j i = χ j g * EuclideanSpace.basisFun J ℂ j i
  rw [EuclideanSpace.basisFun_apply]
  by_cases h : i = j
  · rw [h]
  · rw [PiLp.single_eq_of_ne 2 h, mul_zero, mul_zero]

theorem gHomotopyEquivalent_unitaryDiagonalRep (χ : J → G →* Circle) :
    GHomotopyEquivalent G (UnitaryRep.Sphere (unitaryDiagonalRep χ)) (RepSphere (diagonalRep χ)) :=
  .of_homeomorph (Homeomorph.refl (sphere (0 : EuclideanSpace ℂ J) 1)) fun _ _ ↦ rfl

/-- If the unit spheres of two sums of characters of a finite commutative group are `G`-homotopy
equivalent, then so are the unit spheres of the sums of those characters which have the
kernel `K`. -/
theorem gHomotopyEquivalent_diagonalRep_part {G : Type} [CommGroup G] [Finite G] {J J' : Type}
    [Fintype J] [Fintype J'] {χ : J → G →* Circle} {χ' : J' → G →* Circle}
    (h : GHomotopyEquivalent G (RepSphere (diagonalRep χ)) (RepSphere (diagonalRep χ')))
    (K : Subgroup G) [DecidablePred fun j ↦ (χ j).ker = K]
    [DecidablePred fun j ↦ (χ' j).ker = K] :
    GHomotopyEquivalent G (RepSphere (diagonalRep fun j : {j // (χ j).ker = K} ↦ χ j))
      (RepSphere (diagonalRep fun j : {j // (χ' j).ker = K} ↦ χ' j)) :=
  ((UnitaryRep.gHomotopyEquivalent_partSphere (unitaryDiagonalRep_basisFun χ) K).symm.trans
    (UnitaryRep.gHomotopyEquivalent_kernelPart
      (((gHomotopyEquivalent_unitaryDiagonalRep χ).trans h).trans
        (gHomotopyEquivalent_unitaryDiagonalRep χ').symm) K)).trans
    (UnitaryRep.gHomotopyEquivalent_partSphere (unitaryDiagonalRep_basisFun χ') K)

end Diagonal

namespace RealRep

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)}

/-! ### The groups `H` with `g² ∈ H` for all `g` -/

variable (G) in
/-- The set of the subgroups which contain all squares. For a subgroup `H` with cyclic `G / H` this
means that `G / H` has at most two elements. -/
def squareSubgroups : Set (Subgroup G) := {H | ∀ g : G, g ^ 2 ∈ H}

theorem ker_mem_squareSubgroups {χ : G →* Circle} :
    χ.ker ∈ squareSubgroups G ↔ ∀ g, χ g ^ 2 = 1 :=
  forall_congr' fun g ↦ by rw [MonoidHom.mem_ker, map_pow]

section Coordinates

variable {J J' : Type} [Fintype J] [Fintype J'] {χ : J → G →* Circle}
  {e : V →ₗᵢ[ℝ] EuclideanSpace ℂ J}

/-- If `H` contains all squares, an element `g` acts on `V(H)` as `1` for `g ∈ H` and as `-1` for
`g ∉ H`. -/
theorem IsCoordinates.map_eq_of_square (C : IsCoordinates ρ χ e) {H : Subgroup G}
    (hH : H ∈ squareSubgroups G) (g : G) {v : V} (hv : v ∈ kernelPart ρ H) :
    (g ∈ H → ρ g v = v) ∧ (g ∉ H → ρ g v = -v) := by
  have h0 := C.mem_kernelSum_iff.1 hv
  refine ⟨fun hg ↦ ext (e := e) fun j ↦ ?_, fun hg ↦ ext (e := e) fun j ↦ ?_⟩
  · rw [C.map]
    by_cases hj : (χ j).ker = H
    · rw [← hj] at hg
      rw [show χ j g = 1 from hg, Circle.coe_one, one_mul]
    · rw [h0 j hj, mul_zero]
  · rw [C.map, map_neg, PiLp.neg_apply]
    by_cases hj : (χ j).ker = H
    · rw [← hj] at hg hH
      have h1 := congrArg ((↑) : Circle → ℂ) (ker_mem_squareSubgroups.1 hH g)
      rw [Circle.coe_pow, Circle.coe_one, sq] at h1
      rw [(mul_self_eq_one_iff.1 h1).resolve_left fun h ↦ hg (Circle.ext h), neg_one_mul]
    · rw [h0 j hj, mul_zero, neg_zero]

/-- **The associated unitary representation.** Let `P` be the set of the subgroups which contain all
squares. The orthogonal sum of `V` and `V(P)` is isomorphic to the sum of the characters `χⱼ` on
`ℂᴶ`, by `(v, t) ↦ e(v) + i e(t)`. Therefore the join of `S(V)` and `S(V(P))` is the unit sphere of
`ℂᴶ`. -/
theorem IsCoordinates.gHomotopyEquivalent_diagonalRep [FiniteDimensional ℝ V]
    (C : IsCoordinates ρ χ e) :
    GHomotopyEquivalent G (PairJoin (RepSphere ρ) (SumSphere ρ (squareSubgroups G)))
      (RepSphere (diagonalRep χ)) := by
  classical
  let f₀ : WithLp 2 (V × kernelSum ρ (squareSubgroups G)) →ₗ[ℝ] EuclideanSpace ℂ J :=
    { toFun := fun p ↦ e p.fst + Complex.I • e (p.snd : V)
      map_add' := fun p q ↦ by
        change e (p.fst + q.fst) + Complex.I • e ((p.snd : V) + q.snd) = _
        rw [map_add, map_add, smul_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun c p ↦ by
        change e (c • p.fst) + Complex.I • e (c • (p.snd : V)) = _
        rw [map_smul, map_smul, RingHom.id_apply, smul_add, smul_comm Complex.I c] }
  have hf₀ (p) (j : J) : f₀ p j = e p.fst j + Complex.I * e (p.snd : V) j := rfl
  have hreal (v : V) (j : J) (hj : (χ j).ker ∈ squareSubgroups G) : (e v j).im = 0 :=
    (C.mem_range _).1 ⟨v, rfl⟩ j (ker_mem_squareSubgroups.1 hj)
  let f : WithLp 2 (V × kernelSum ρ (squareSubgroups G)) →ₗᵢ[ℝ] EuclideanSpace ℂ J :=
    { toLinearMap := f₀
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          ← e.norm_map, ← Submodule.norm_coe, ← e.norm_map (p.snd : V), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hf₀]
        by_cases hj : (χ j).ker ∈ squareSubgroups G
        · rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
            Complex.normSq_apply]
          simp [hreal _ j hj]
        · rw [C.mem_kernelSum_iff.1 p.snd.2 j hj]
          simp }
  let a := LinearIsometryEquiv.ofSurjective f fun z ↦ by
    obtain ⟨v, hv⟩ := (C.mem_range (WithLp.toLp 2 fun j ↦
      if (χ j).ker ∈ squareSubgroups G then ((z j).re : ℂ) else z j)).2 fun j hj ↦ by
        change (if (χ j).ker ∈ squareSubgroups G then ((z j).re : ℂ) else z j).im = 0
        rw [ite_eq_left (ker_mem_squareSubgroups.2 hj), Complex.ofReal_im]
    obtain ⟨t, ht⟩ := (C.mem_range (WithLp.toLp 2 fun j ↦
      if (χ j).ker ∈ squareSubgroups G then ((z j).im : ℂ) else 0)).2 fun j hj ↦ by
        change (if (χ j).ker ∈ squareSubgroups G then ((z j).im : ℂ) else 0).im = 0
        rw [ite_eq_left (ker_mem_squareSubgroups.2 hj), Complex.ofReal_im]
    have hv' (j) : e v j = if (χ j).ker ∈ squareSubgroups G then ((z j).re : ℂ) else z j := by
      rw [hv]
    have ht' (j) : e t j = if (χ j).ker ∈ squareSubgroups G then ((z j).im : ℂ) else 0 := by
      rw [ht]
    refine ⟨WithLp.toLp 2 (v, ⟨t, C.mem_kernelSum_iff.2 fun j hj ↦
      (ht' j).trans (ite_eq_right hj)⟩), PiLp.ext fun j ↦ ?_⟩
    change e v j + Complex.I * e t j = z j
    rw [hv', ht']
    split_ifs
    · rw [mul_comm, Complex.re_add_im]
    · rw [mul_zero, add_zero]
  refine .trans (.of_homeomorph (RepSphere.joinHomeomorph _ _) (RepSphere.joinHomeomorph_smul _ _))
    (.of_homeomorph (RepSphere.congr _ _ a) (RepSphere.congr_smul _ _ a fun g p ↦
      PiLp.ext fun j ↦ ?_))
  change e (ρ g p.fst) j + Complex.I * e (ρ g (p.snd : V)) j =
    χ j g * (e p.fst j + Complex.I * e (p.snd : V) j)
  rw [C.map, C.map]
  ring

/-- If `H` does not contain all squares, then `V(H)` is isomorphic to the sum of the characters `χⱼ`
with kernel `H`. -/
theorem IsCoordinates.gHomotopyEquivalent_part (C : IsCoordinates ρ χ e) {H : Subgroup G}
    (hH : H ∉ squareSubgroups G) [DecidablePred fun j ↦ (χ j).ker = H] :
    GHomotopyEquivalent G (PartSphere ρ H)
      (RepSphere (diagonalRep fun j : {j // (χ j).ker = H} ↦ χ j)) := by
  let f : kernelPart ρ H →ₗᵢ[ℝ] EuclideanSpace ℂ {j // (χ j).ker = H} :=
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ e (v : V) j
      map_add' := fun v w ↦ PiLp.ext fun j ↦ by
        change e ((v : V) + w) j = e (v : V) j + e (w : V) j
        rw [map_add, PiLp.add_apply]
      map_smul' := fun c v ↦ PiLp.ext fun j ↦ by
        change e (c • (v : V)) j = c • e (v : V) j
        rw [map_smul, PiLp.smul_apply]
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe, ← e.norm_map,
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        change ∑ j : {j // (χ j).ker = H}, ‖e (v : V) j‖ ^ 2 = _
        have h1 := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
          (p := fun j ↦ (χ j).ker = H) fun j ↦ ‖e (v : V) j‖ ^ 2
        rw [Finset.subtype_univ] at h1
        refine h1.trans (Finset.sum_filter_of_ne fun j _ hj ↦ ?_)
        by_contra h2
        exact hj (by rw [C.mem_kernelSum_iff.1 v.2 j h2, norm_zero, sq, mul_zero]) }
  let a := LinearIsometryEquiv.ofSurjective f fun z ↦ by
    obtain ⟨v, hv⟩ := (C.mem_range (WithLp.toLp 2 fun j ↦
      if h : (χ j).ker = H then z ⟨j, h⟩ else 0)).2 fun j hj ↦ by
        change (if h : (χ j).ker = H then z ⟨j, h⟩ else 0).im = 0
        rw [dite_eq_right fun h : (χ j).ker = H ↦ hH (h ▸ ker_mem_squareSubgroups.2 hj),
          Complex.zero_im]
    have hv' (j) : e v j = if h : (χ j).ker = H then z ⟨j, h⟩ else 0 := by rw [hv]
    exact ⟨⟨v, C.mem_kernelSum_iff.2 fun j hj ↦ (hv' j).trans (dite_eq_right hj)⟩,
      PiLp.ext fun j ↦ (hv' j).trans (dite_eq_left j.2)⟩
  exact .of_homeomorph (RepSphere.congr _ _ a) (RepSphere.congr_smul _ _ a fun g v ↦
    PiLp.ext fun j ↦ C.map g _ j)

end Coordinates

section Commutative

variable {G : Type*} [CommGroup G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- If `H` contains all squares, then `S(V(H))` depends only on the dimension of `V(H)`. -/
theorem gHomotopyEquivalent_partSphere_of_square {H : Subgroup G} (hH : H ∈ squareSubgroups G)
    (h : finrank ℝ (kernelPart ρ H) = finrank ℝ (kernelPart σ H)) :
    GHomotopyEquivalent G (PartSphere ρ H) (PartSphere σ H) := by
  obtain ⟨J, _, χ, e, C⟩ := exists_isCoordinates ρ
  obtain ⟨J', _, χ', e', C'⟩ := exists_isCoordinates σ
  let a : kernelPart ρ H ≃ₗᵢ[ℝ] kernelPart σ H :=
    ((stdOrthonormalBasis ℝ (kernelPart ρ H)).reindex (finCongr h)).repr.trans
      (stdOrthonormalBasis ℝ (kernelPart σ H)).repr.symm
  refine .of_homeomorph (RepSphere.congr _ _ a) (RepSphere.congr_smul _ _ a fun g v ↦ ?_)
  have h1 := C.map_eq_of_square hH g v.2
  have h2 := C'.map_eq_of_square hH g (a v).2
  by_cases hg : g ∈ H
  · rw [show subRep ρ _ _ g v = v from Subtype.ext (h1.1 hg)]
    exact (Subtype.ext (h2.1 hg)).symm
  · rw [show subRep ρ _ _ g v = -v from Subtype.ext (h1.2 hg), map_neg]
    exact (Subtype.ext (h2.2 hg)).symm

variable (ρ) in
/-- If `G / H` is not cyclic, then `V(H) = 0`, for a finite group `G`. -/
theorem kernelPart_eq_bot [Finite G] {H : Subgroup G} (hH : ¬IsCyclic (G ⧸ H)) :
    kernelPart ρ H = ⊥ := by
  obtain ⟨J, _, χ, e, C⟩ := exists_isCoordinates ρ
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ IsCoordinates.ext (e := e) fun j ↦ ?_
  rw [map_zero]
  refine C.mem_kernelSum_iff.1 hv j fun h ↦ hH ?_
  rw [Set.mem_singleton_iff] at h
  subst h
  exact isCyclic_of_injective_ringHom (Circle.coeHom.comp (QuotientGroup.kerLift (χ j)))
    (Circle.coe_injective.comp (QuotientGroup.kerLift_injective (χ j)))

variable (ρ) in
theorem isEmpty_partSphere [Finite G] {H : Subgroup G} (hH : ¬IsCyclic (G ⧸ H)) :
    IsEmpty (PartSphere ρ H) := by
  refine ⟨fun x ↦ ?_⟩
  have h1 : x.1 = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1 ((kernelPart_eq_bot ρ hH).le x.1.2))
  have h2 := mem_sphere_zero_iff_norm.1 x.2
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

end Commutative

section Finite

variable {G : Type} [CommGroup G] [Finite G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- **The summands of homotopy equivalent representation spheres** (T. tom Dieck, *Transformation
Groups*, II(5.19), Exercise 1, the "only if" part, for real representations). If `S(V)` and `S(W)`
are `G`-homotopy equivalent, then `S(V(H))` and `S(W(H))` are `G`-homotopy equivalent for every
subgroup `H` of the finite commutative group `G`. -/
theorem gHomotopyEquivalent_partSphere (h : GHomotopyEquivalent G (RepSphere ρ) (RepSphere σ))
    (H : Subgroup G) : GHomotopyEquivalent G (PartSphere ρ H) (PartSphere σ H) := by
  classical
  have hs (L : Subgroup G) (hL : L ∈ squareSubgroups G) :=
    gHomotopyEquivalent_partSphere_of_square hL (finrank_kernelPart_eq h L)
  by_cases hH : H ∈ squareSubgroups G
  · exact hs H hH
  have h1 := gHomotopyEquivalent_kernelSum (Set.toFinite (squareSubgroups G)).toFinset
    fun L hL ↦ hs L ((Set.Finite.mem_toFinset _).1 hL)
  rw [Set.Finite.coe_toFinset] at h1
  obtain ⟨J, _, χ, e, C⟩ := exists_isCoordinates ρ
  obtain ⟨J', _, χ', e', C'⟩ := exists_isCoordinates σ
  have h2 := (C.gHomotopyEquivalent_diagonalRep.symm.trans
    (PairJoin.gHomotopyEquivalent h h1)).trans C'.gHomotopyEquivalent_diagonalRep
  exact ((C.gHomotopyEquivalent_part hH).trans (gHomotopyEquivalent_diagonalRep_part h2 H)).trans
    (C'.gHomotopyEquivalent_part hH).symm

/-- **Homotopy equivalent representation spheres** (T. tom Dieck, *Transformation Groups*, II(5.19),
Exercise 1, for real representations). The unit spheres `S(V)` and `S(W)` are `G`-homotopy
equivalent if and only if `S(V(H))` and `S(W(H))` are `G`-homotopy equivalent for each `H` such that
`G / H` is cyclic. -/
theorem gHomotopyEquivalent_iff : GHomotopyEquivalent G (RepSphere ρ) (RepSphere σ) ↔
    ∀ H : Subgroup G, IsCyclic (G ⧸ H) →
      GHomotopyEquivalent G (PartSphere ρ H) (PartSphere σ H) := by
  refine ⟨fun h H _ ↦ gHomotopyEquivalent_partSphere h H, fun h ↦
    gHomotopyEquivalent_of_kernelPart fun H ↦ ?_⟩
  by_cases hH : IsCyclic (G ⧸ H)
  · exact h H hH
  · have := isEmpty_partSphere ρ hH
    have := isEmpty_partSphere σ hH
    exact .of_homeomorph .empty fun _ x ↦ isEmptyElim x

end Finite

end RealRep

end TopComb
