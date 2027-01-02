import SphericalRips.RipsMarkLadderTet

/-!
# The tetrahedral square at `p = 5`: the regular tetrahedron at `a = 1/3`

Manuscript, Section `sec:marked`, proof of Theorem `thm:marked` (`p = 5`). At `a = 1/3` the marked
lift of the regular triangle law `t₀` is the uniform law on the regular tetrahedron `Δ₀` with
vertices the pole `e₀` and `ringPt (1/3) yᵢ` (`tetLS`, `key_tetLS`). Its class in
`Q₃ = SO(3)/A₄` is `κ r⁻¹ A₄` for a rotation `κ` about the pole (`exists_kappa`: the rotation
carrying the reference tetrahedron to `Δ₀` sends some vertex, hence after an element of `A₄` the
vertex `r e₀`, to `e₀`). Hence `[g, k C₃] ↦ g k L_{1/3}(t₀)` is the regular tetrahedron of
`forget [g, κ k C₃]` (`tetraLift_eq`), and the tetrahedral square commutes up to homotopy
(`tetraSquare`). Consequences: `s2WIdent`, `s2WIdentFive`, `tetraGeneratesSeven`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory Topology Real Set
open scoped RealInnerProductSpace
open TopComb.Rips.Plateau TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
open TopComb.Discontinuity

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.Marked
open SphericalRips.CircLaw SphericalRips.MarkLift

/-! ### Rotated labelled simplices -/

/-- An element of `SO(3)` as a rotation of the library's sphere `S²`. -/
def toRot (r : SO3) : Rotation 2 := r

theorem rot_soCast_eq (r : SO3) (v : Eu 3) :
    rot 3 (soCast r) v =
      Matrix.toEuclideanLin (toRot r : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) v := by
  rw [rot_apply]; rfl

/-- The rotation of a labelled regular tetrahedron. -/
def rotLS (r : SO3) (b : LabelledSimplex 2 (Fin (2 + 2))) : LabelledSimplex 2 (Fin (2 + 2)) :=
  ⟨fun i => rotatePoint (toRot r) (b.vertex i), fun i j h => by
    change ⟪rotationIsometry (toRot r) (b.vertex i : SphereAmbient 2),
      rotationIsometry (toRot r) (b.vertex j : SphereAmbient 2)⟫ = _
    rw [LinearIsometry.inner_map_map]
    exact b.inner_vertex h⟩

theorem law_rotLS (r : SO3) (b : LabelledSimplex 2 (Fin (2 + 2))) :
    LabelledSimplex.law (card_fin_vert 2) (rotLS r b) =
      rotateLaw (toRot r) (LabelledSimplex.law (card_fin_vert 2) b) := by
  classical
  apply zeroMean_eq_of_support_eq
  rw [support_rotateLaw, LabelledSimplex.support_law, LabelledSimplex.support_law,
    Finset.image_image]
  rfl

theorem simplexTup_rotLS (r : SO3) (b : LabelledSimplex 2 (Fin (2 + 2))) :
    simplexTup (N := 6) (rotLS r b) =
      ((fun j => rot 3 (soCast r) ((simplexTup (N := 6) b).1 j)), (simplexTup (N := 6) b).2) := by
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [simplexTup]
  split_ifs <;> exact (rot_soCast_eq r _).symm

/-- **Rotations of the uniform regular-tetrahedron laws.** -/
theorem key_simplexInclPF_rotateLaw (r : SO3) (b : LabelledSimplex 2 (Fin (2 + 2))) :
    (simplexInclPF (rotateLaw (toRot r) (LabelledSimplex.law (card_fin_vert 2) b))).key =
      (simplexInclPF (LabelledSimplex.law (card_fin_vert 2) b)).key.map
        fun q => (rot 3 (soCast r) q.1, q.2) := by
  rw [← law_rotLS, simplexInclPF_law, simplexInclPF_law, BLaw.key_mk, BLaw.key_mk]
  change lawKey (simplexTup (rotLS r b)) = _
  rw [simplexTup_rotLS]
  exact lawKey_rot (soCast r) _ _

/-! ### The lifted regular tetrahedron -/

/-- The vertices of the regular triangle `t₀`. -/
abbrev yT (i : Fin (1 + 2)) : Eu 2 := ((triLab (angle 1)).vertex i : Eu 2)

theorem norm_yT (i : Fin (1 + 2)) : ‖yT i‖ = 1 := AngSphere.coe_norm _

theorem inner_yT {i j : Fin (1 + 2)} (h : i ≠ j) : ⟪yT i, yT j⟫ = -1 / 2 := by
  exact ((triLab (angle 1)).inner_vertex h).trans (by norm_num)

/-- The pole, as a point of the library's sphere. -/
def apexA : AngSphere (SphereAmbient 2) := ⟨apexPt, mem_sphere_zero_iff_norm.2 norm_apexPt⟩

/-- A lifted ring point at height `-1/3`. -/
def ringA (i : Fin (1 + 2)) : AngSphere (SphereAmbient 2) :=
  ⟨MarkLift.ringPt (1 / 3) (yT i),
    mem_sphere_zero_iff_norm.2 (MarkLift.norm_ringPt (by norm_num) (norm_yT i))⟩

theorem inner_ringA {i j : Fin (1 + 2)} (h : i ≠ j) :
    ⟪(ringA i : SphereAmbient 2), (ringA j : SphereAmbient 2)⟫ = -1 / 3 := by
  change ⟪MarkLift.ringPt (1 / 3) (yT i), MarkLift.ringPt (1 / 3) (yT j)⟫ = _
  rw [MarkLift.inner_ringPt (by norm_num), inner_yT h]
  norm_num

theorem inner_apexA_ringA (i : Fin (1 + 2)) :
    ⟪(apexA : SphereAmbient 2), (ringA i : SphereAmbient 2)⟫ = -1 / 3 := by
  change ⟪apexPt, MarkLift.ringPt (1 / 3) (yT i)⟫ = _
  rw [MarkLift.inner_apexPt_ringPt]; norm_num

/-- **The regular tetrahedron `Δ₀`**: the pole and the lifted regular triangle at `a = 1/3`. -/
def tetLS : LabelledSimplex 2 (Fin (2 + 2)) :=
  ⟨Fin.cases apexA ringA, by
    intro i j h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl h
    · change ⟪(apexA : SphereAmbient 2), (ringA j' : SphereAmbient 2)⟫ = _
      rw [inner_apexA_ringA]; norm_num
    · change ⟪(ringA i' : SphereAmbient 2), (apexA : SphereAmbient 2)⟫ = _
      rw [real_inner_comm, inner_apexA_ringA]; norm_num
    · change ⟪(ringA i' : SphereAmbient 2), (ringA j' : SphereAmbient 2)⟫ = _
      rw [inner_ringA fun e => h (by rw [e])]; norm_num⟩

theorem tetLS_zero : tetLS.vertex 0 = apexA := rfl

theorem tetLS_succ (i : Fin (1 + 2)) : tetLS.vertex i.succ = ringA i := rfl

/-- **The lift of `t₀` at `a = 1/3` is the uniform law on `Δ₀`.** -/
theorem key_tetLS :
    (simplexInclPF (LabelledSimplex.law (card_fin_vert 2) tetLS)).key =
      liftKey (1 / 3) triC.key := by
  rw [simplexInclPF_law, BLaw.key_mk, triC, BLaw.key_mk]
  rw [← lawKey_lift (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  refine lawKey_eq_of_lawFun_eq' fun f => ?_
  change ∑ i, (simplexTup (N := 6) tetLS).2 i * f ((simplexTup (N := 6) tetLS).1 i,
    (simplexTup (N := 6) tetLS).2 i) = ∑ i : Fin (5 + 1),
      liftW (1 / 3) (simplexTup (N := 5) (triLab (angle 1))).2 i *
        f (liftTup (1 / 3) (simplexTup (N := 5) (triLab (angle 1))).1 i,
          liftW (1 / 3) (simplexTup (N := 5) (triLab (angle 1))).2 i)
  rw [sum_simplexTup (N := 6) (by norm_num) tetLS (fun a => a.2 * f a) fun _ => zero_mul _,
    Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [liftTup_zero, liftW_zero, liftTup_succ, liftW_succ]
  rw [sum_simplexTup (N := 5) (by norm_num) (triLab (angle 1))
    (fun a => a.2 / (1 + 1 / 3) * f (MarkLift.ringPt (1 / 3) a.1, a.2 / (1 + 1 / 3)))
    fun _ => by simp]
  simp only
  have h2 : vw 2 = 1 / 4 := by norm_num [vw]
  have h1 : vw 1 / (1 + 1 / 3) = 1 / 4 := by norm_num [vw]
  have h0 : (1 : ℝ) / 3 / (1 + 1 / 3) = 1 / 4 := by norm_num
  rw [h2, h1, h0]
  rfl

/-! ### The class of `Δ₀` in `Q₃` -/

/-- A rotation of the library's sphere `S²` as an element of `SO(3)`. -/
def ofRot (r : Rotation 2) : SO3 := r

theorem exists_alt (j : Fin (2 + 2)) : ∃ σ : alternatingGroup (Fin (2 + 2)), σ.1 0 = j := by
  revert j; decide

theorem rotatePoint_alt (σ : alternatingGroup (Vertices 2)) (j : Vertices 2) (hσ : σ.1 0 = j) :
    rotatePoint (alternatingRotation 2 σ) (referenceSimplexVertex 2 0) =
      referenceSimplexVertex 2 j := by
  apply AngSphere.ext
  rw [coe_rotatePoint]
  have := congrArg (fun L : SphereAmbient 2 →ₗ[ℝ] SphereAmbient 2 ↦ L ((reference 2).ambient 0))
    (toEuclideanLin_frameMatrix (reference 2) (reference 2) σ.1)
  simp only [frameMap_vertex, hσ] at this
  exact this

theorem support_referenceUniformLaw :
    (referenceUniformLaw 2).1.1.weights.support = referenceSimplex 2 := by
  change (regularUniformLawOfFace _ _ _ _).1.1.weights.support = _
  rw [support_regularUniformLawOfFace]

/-- **`Δ₀` is `κ r⁻¹ Δ_ref` for a rotation `κ` about the pole.** -/
theorem exists_kappa : ∃ κ : K, rotateLaw (toRot ((κ : SO3) * rv⁻¹)) (referenceUniformLaw 2) =
    LabelledSimplex.law (card_fin_vert 2) tetLS := by
  classical
  obtain ⟨h₀, hh₀⟩ := rotateLaw_reference_surjective 2 (LabelledSimplex.law (card_fin_vert 2) tetLS)
  have hmem : apexA ∈ (rotateLaw h₀ (referenceUniformLaw 2)).1.1.weights.support := by
    change apexA ∈
      ((fun g : Rotation 2 => rotateLaw g (referenceUniformLaw 2)) h₀).1.1.weights.support
    rw [hh₀, LabelledSimplex.support_law]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  rw [support_rotateLaw, support_referenceUniformLaw] at hmem
  obtain ⟨v, hv, hvA⟩ := Finset.mem_image.1 hmem
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨σ, hσ⟩ := exists_alt j
  have hσv := rotatePoint_alt σ j hσ
  set κ' : SO3 := ofRot h₀ * ofRot (alternatingRotation 2 σ) * rv with hκ'
  have hK : κ' ∈ K := by
    rw [MarkRel.mem_K_iff]
    have e1 : rot 3 (soCast rv) apexPt = ((referenceSimplexVertex 2 0 : AngSphere _) : Eu 3) := by
      rw [← MarkRel.coe_smul_pole, rv_smul]; rfl
    have e2 : rot 3 (soCast (ofRot (alternatingRotation 2 σ)))
        ((referenceSimplexVertex 2 0 : AngSphere _) : Eu 3) =
        ((referenceSimplexVertex 2 j : AngSphere _) : Eu 3) := by
      rw [rot_soCast_eq, ← hσv]; rfl
    have e3 : rot 3 (soCast (ofRot h₀)) ((referenceSimplexVertex 2 j : AngSphere _) : Eu 3) =
        apexPt := by
      rw [rot_soCast_eq]
      exact congrArg Subtype.val hvA
    change rot 3 (soCast (ofRot h₀) * soCast (ofRot (alternatingRotation 2 σ)) * soCast rv)
      apexPt = apexPt
    rw [MarkRel.rot_mul_apply, MarkRel.rot_mul_apply, e1, e2, e3]
  refine ⟨⟨κ', hK⟩, ?_⟩
  have e : toRot (κ' * rv⁻¹) = h₀ * alternatingRotation 2 σ := by
    rw [hκ', mul_inv_cancel_right]; rfl
  change rotateLaw (toRot (κ' * rv⁻¹)) (referenceUniformLaw 2) = _
  rw [e, rotateLaw_mul, (mem_simplexRotationGroup_iff _).1 ⟨σ, rfl⟩]
  exact hh₀

/-! ### The tetrahedral square -/

theorem liftKey_kS (a : ℝ) (k : K) (κm : Multiset (Eu 2 × ℝ)) :
    liftKey a (κm.map fun b => (rot 2 (kRot k) b.1, b.2)) =
      (liftKey a κm).map fun b => (rot 3 (kS k) b.1, b.2) := by
  unfold liftKey
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · symm
    rw [Multiset.map_congr rfl fun x hx => ?_, Multiset.map_id']
    obtain ⟨hx1, -⟩ := Multiset.mem_filter.1 hx
    rw [Multiset.mem_singleton] at hx1
    subst hx1
    simp only [rot_kS_apexPt]
  · refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp_apply, rot_kS_ringPt]

theorem qLaw_mk (h : SO3) :
    qLaw (QuotientGroup.mk (toRot h)) = rotateLaw (toRot h) (referenceUniformLaw 2) := rfl

/-- **At `a = 1/3`, `[g, k C₃] ↦ g k L_{1/3}(t₀)` is the regular tetrahedron of
`forget [g, κ k C₃]`.** -/
theorem tetraLift_eq (κ : K) (hκ : rotateLaw (toRot ((κ : SO3) * rv⁻¹)) (referenceUniformLaw 2) =
    LabelledSimplex.law (card_fin_vert 2) tetLS) (x : Amark) :
    tetraLift x = qFive (forgetApex (rotK κ x)) := by
  induction x using Bun.ind with
  | h g c =>
    induction c using QuotientGroup.induction_on with
    | H k =>
      apply Subtype.ext
      apply BLaw.eq_of_key_eq
      have hr : rotK κ (Bun.mk g (QuotientGroup.mk k)) = Bun.mk g (QuotientGroup.mk (κ * k)) := by
        rw [rotK, Bun.map_mk]; rfl
      have hg : g * ((κ * k : K) : SO3) * rv⁻¹ = (g * (k : SO3)) * ((κ : SO3) * rv⁻¹) := by
        rw [mul_comm_K]; simp only [Subgroup.coe_mul]; group
      change (forgetC (BLaw.cond pentFree_of_atMostFour (bunLift liftData_tri
        (_, Bun.map orbTri orbTri_smul (Bun.mk g (QuotientGroup.mk k)))))).key =
        (forgetC (simplexInclPF (qLaw (forgetApex (rotK κ (Bun.mk g (QuotientGroup.mk k))))))).key
      rw [hr]
      change _ = (forgetC (simplexInclPF (qLaw (QuotientGroup.mk
        (toRot (g * ((κ * k : K) : SO3) * rv⁻¹)))))).key
      rw [key_forgetC, key_cond, Bun.map_mk, key_bunLift, orbTri, orbitC3_mk, key_kSmul,
        key_forgetC, hg, qLaw_mk, show toRot (g * (k : SO3) * ((κ : SO3) * rv⁻¹)) =
          toRot (g * (k : SO3)) * toRot ((κ : SO3) * rv⁻¹) from rfl, rotateLaw_mul, hκ,
        key_simplexInclPF_rotateLaw, key_tetLS]
      change (liftKey (1 / 3) _).map _ = _
      rw [liftKey_kS, Multiset.map_map]
      refine Multiset.map_congr rfl fun b _ => ?_
      simp only [Function.comp_apply]
      rw [show soCast (g * (k : SO3)) = soCast g * kS k from rfl, MarkRel.rot_mul_apply]

/-- **The tetrahedral square at `p = 5` commutes up to homotopy** (Theorem `thm:marked`). -/
theorem tetraSquare : TetraSquare := by
  obtain ⟨κ, hκ⟩ := exists_kappa
  exact tetraSquare_of κ (tetraLift_eq κ hκ)

/-- **The homology form of Theorem `thm:marked`**: `Y^{(5)}`, `Y^{(7)}` and `Y^{(9)}_0` have, in
degrees at least three, the integral homology of the marked-apex models `W₅`, `W₇`, `W₉` of the
circle law spaces `T_p = C_p(u_p)`. -/
theorem s2WIdent : S2Hom.S2WIdent := s2WIdent_of tetraSquare

/-- **The pentagonal identification with its triangle degree** (`S2WIdentFive`). -/
theorem s2WIdentFive : S2Hom.S2WIdentFive := s2WIdentFive_of tetraSquare

/-- **The regular-tetrahedron class generates `H₃(B₈(r₇)) ≅ ℤ/4`.** -/
theorem tetraGeneratesSeven : TetraGeneratesSeven := tetraGeneratesSeven_of tetraSquare

end SphericalRips.MarkLadder
