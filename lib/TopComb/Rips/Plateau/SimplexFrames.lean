module

public import TopComb.Rips.Plateau.BinaryBound
public import TopComb.Rips.Plateau.LabelledSimplices
public import TopComb.StiefelWhitney.LineMultiples

/-!
# The bundle of affine coordinates over the space of labelled simplices

Let `ι` be a set with `N = m + 2` elements and `P` the space of the regular simplices inscribed in
`S^m` with vertices labelled by `ι`. A simplex `b ∈ P` gives the linear isomorphism
`T_b : U → ℝ^{m+1}`, `T_b(c) = ∑ cᵢ bᵢ`, where `U ⊆ ℝ^ι` is the space of the vectors with coordinate
sum zero. It satisfies `T_{σ b}(σ c) = T_b(c)` and `T_{-b} = -T_b`. So for a subgroup `W` of
`Perm ι` the flat bundle of the representation `U` over `P / (W × {±1})` is the multiple `(m + 1) λ`
of the line bundle `λ` of the double cover `P / W → P / (W × {±1})`.

* `LabelledSimplex.heightLE_cover_of_odd_choose`: if `W` has `t` orbits on `ι`, then `W` fixes a
  subspace of `U` of dimension `t - 1`, and `w₁(λ)ʲ = 0` for every `j > N - t` with odd
  `C(N - 1, j)`;
* `heightLE_simplexSpace_of_odd_choose`: for a Sylow 2-subgroup `W` this gives
  `ω(F_m)ʲ = 0` for `N - s₂(N) < j < N` and odd `C(N - 1, j)`.

This is the part of the proof of Proposition 5.2 of S. Lim, F. Mémoli, Q. Wang, *The First Plateau
for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355, for numbers `m + 2` that are not powers
of two (Appendix A.1). The proof there uses the Whitney formula for the bundle `U ⊗ λ`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces Topology MulAction Module
open scoped RealInnerProductSpace

namespace TopComb.Rips.Plateau

open CriticalSphere Height Height.DoubleCover

/-- The space of the vectors of `ℝ^ι` with coordinate sum zero. -/
def sumZero (ι : Type) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (ℝ ∙ (WithLp.toLp 2 fun _ => 1 : EuclideanSpace ℝ ι))ᗮ

variable {m : ℕ} {ι : Type} [Fintype ι]

theorem mem_sumZero {c : EuclideanSpace ℝ ι} : c ∈ sumZero ι ↔ ∑ i, c i = 0 := by
  rw [sumZero, Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simp

theorem finrank_sumZero (hι : Fintype.card ι = m + 2) : finrank ℝ (sumZero ι) = m + 1 := by
  have : Nonempty ι := LabelledSimplex.nonempty_of_card hι
  have : Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 1 + 1) := ⟨by rw [finrank_euclideanSpace, hι]⟩
  refine Submodule.finrank_orthogonal_span_singleton fun h => ?_
  exact one_ne_zero (congrArg (fun c : EuclideanSpace ℝ ι => c (Classical.arbitrary ι)) h)

/-- The permutation of the coordinates on the space of the vectors with coordinate sum zero:
`(σ c)_i = c_{σ⁻¹ i}`. -/
def permSumZero (σ : Equiv.Perm ι) (c : sumZero ι) : sumZero ι :=
  ⟨WithLp.toLp 2 fun i => c.1 (σ⁻¹ i), mem_sumZero.2 (by
    change ∑ i, c.1 (σ⁻¹ i) = 0
    rw [Equiv.sum_comp σ⁻¹ fun i => c.1 i]
    exact mem_sumZero.1 c.2)⟩

theorem permSumZero_apply (σ : Equiv.Perm ι) (c : sumZero ι) (i : ι) :
    (permSumZero σ c).1 i = c.1 (σ⁻¹ i) := rfl

theorem sumZero_ext {c d : sumZero ι} (h : ∀ i, c.1 i = d.1 i) : c = d :=
  Subtype.ext (PiLp.ext h)

/-- The orthogonal representation of the group of the permutations on the space of the vectors with
coordinate sum zero. -/
def permRep (ι : Type) [Fintype ι] : Equiv.Perm ι →* (sumZero ι ≃ₗᵢ[ℝ] sumZero ι) where
  toFun σ :=
    { toFun := permSumZero σ
      invFun := permSumZero σ⁻¹
      map_add' := fun _ _ => sumZero_ext fun _ => rfl
      map_smul' := fun _ _ => sumZero_ext fun _ => rfl
      left_inv := fun c => sumZero_ext fun i => congrArg c.1 (σ.symm_apply_apply i)
      right_inv := fun c => sumZero_ext fun i => congrArg c.1 (σ.apply_symm_apply i)
      norm_map' := fun c => by
        change ‖(permSumZero σ c).1‖ = ‖c.1‖
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        exact congrArg Real.sqrt (Equiv.sum_comp σ⁻¹ fun i => ‖c.1 i‖ ^ 2) }
  map_one' := LinearIsometryEquiv.ext fun _ => sumZero_ext fun _ => rfl
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ => sumZero_ext fun _ => rfl

theorem permRep_apply (σ : Equiv.Perm ι) (c : sumZero ι) (i : ι) :
    (permRep ι σ c).1 i = c.1 (σ⁻¹ i) := rfl

/-- **Vectors fixed by a subgroup.** If the subgroup `W` of `Perm ι` has at least `k + 2` orbits, it
fixes a subspace of dimension at least `k + 1` in the space of the vectors with sum zero. -/
theorem exists_fixed_isometry (W : Subgroup (Equiv.Perm ι)) {t : ℕ}
    (ht : 2 ≤ t) (hW : t ≤ Nat.card (orbitRel.Quotient W ι)) :
    ∃ k, t ≤ k + 2 ∧ ∃ L : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] sumZero ι,
      ∀ σ ∈ W, ∀ v, permRep ι σ (L v) = L v := by
  classical
  let Ω := orbitRel.Quotient W ι
  have : Fintype Ω := Fintype.ofFinite Ω
  change t ≤ Nat.card Ω at hW
  let π : ι → Ω := Quotient.mk _
  -- the vectors that are fixed by `W`
  let E : Submodule ℝ (sumZero ι) :=
    { carrier := {c | ∀ σ ∈ W, permRep ι σ c = c}
      add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ]
      zero_mem' := fun σ _ => map_zero _
      smul_mem' := fun r c hc σ hσ => by rw [map_smul, hc σ hσ] }
  let s : (Ω → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj (π i)
  have hs (f : Ω → ℝ) : s f = ∑ i, f (π i) := by simp [s]
  let j : LinearMap.ker s →ₗ[ℝ] E :=
    { toFun := fun f =>
        ⟨⟨WithLp.toLp 2 fun i => f.1 (π i), mem_sumZero.2 ((hs f.1).symm.trans f.2)⟩,
        fun σ hσ => sumZero_ext fun i => congrArg f.1 (Quotient.sound ⟨⟨σ⁻¹, W.inv_mem hσ⟩, rfl⟩)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := fun f g h => by
    refine Subtype.ext (funext fun ω => ?_)
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective ω
    exact congrArg (fun c : E => c.1.1 i) h
  have h1 := LinearMap.finrank_range_add_finrank_ker s
  have h2 : finrank ℝ (LinearMap.range s) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range s)
  have h3 := LinearMap.finrank_le_finrank_of_injective hj
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h1
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 := ⟨finrank ℝ E - 1, by omega⟩
  refine ⟨k, by omega, E.subtypeₗᵢ.comp
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hk)).repr.symm.toLinearIsometry, ?_⟩
  intro σ hσ v
  exact (((stdOrthonormalBasis ℝ E).reindex (finCongr hk)).repr.symm v).2 σ hσ

namespace LabelledSimplex

/-- The linear map `T_b(c) = ∑ cᵢ bᵢ`. -/
def frame (b : LabelledSimplex m ι) : sumZero ι →ₗ[ℝ] SphereAmbient m where
  toFun c := ∑ i, c.1 i • (b.vertex i : SphereAmbient m)
  map_add' c d := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
  map_smul' r c := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

theorem frame_apply (b : LabelledSimplex m ι) (c : sumZero ι) :
    b.frame c = ∑ i, c.1 i • (b.vertex i : SphereAmbient m) := rfl

/-- The coordinates of `c` are determined by the products of `T_b(c)` with the vertices. -/
theorem inner_vertex_frame (b : LabelledSimplex m ι) (c : sumZero ι) (i : ι) :
    ⟪(b.vertex i : SphereAmbient m), b.frame c⟫ = c.1 i * (1 + 1 / ((m : ℝ) + 1)) := by
  classical
  have h1 : ∑ j ∈ Finset.univ.erase i, c.1 j = -c.1 i := by
    have h := mem_sumZero.1 c.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    linarith
  rw [frame_apply, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj => by
      rw [inner_smul_right, b.inner_vertex (Finset.ne_of_mem_erase hj).symm],
    ← Finset.sum_mul, h1, inner_smul_right, real_inner_self_eq_norm_sq, AngSphere.coe_norm]
  ring

theorem frame_injective (b : LabelledSimplex m ι) : Function.Injective b.frame := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => sumZero_ext fun i => ?_
  have h := b.inner_vertex_frame c i
  rw [hc, inner_zero_right] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (by positivity)

theorem coe_units_smul (e : ℤˣ) (x : AngSphere (SphereAmbient m)) :
    ((e • x : AngSphere (SphereAmbient m)) : SphereAmbient m) =
      ((e : ℤ) : ℝ) • (x : SphereAmbient m) := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp
  · rw [neg_one_units_smul, AngSphere.coe_neg]
    simp

/-- `T_{(σ, e) b}(σ c) = e T_b(c)`. -/
theorem frame_smul (g : Equiv.Perm ι × ℤˣ) (b : LabelledSimplex m ι) (c : sumZero ι) :
    (g • b).frame (permRep ι g.1 c) = ((g.2 : ℤ) : ℝ) • b.frame c := by
  rw [frame_apply, frame_apply, Finset.smul_sum,
    ← Equiv.sum_comp g.1⁻¹ fun i => ((g.2 : ℤ) : ℝ) • c.1 i • (b.vertex i : SphereAmbient m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vertex_smul, coe_units_smul, permRep_apply, smul_comm]

variable (hι : Fintype.card ι = m + 2)

/-- The orbit space of the labelled simplices for a subgroup of `Perm ι × {±1}`. -/
def quotientMap (Γ : Subgroup (Equiv.Perm ι × ℤˣ)) :
    C(LabelledSimplex m ι, orbitRel.Quotient Γ (LabelledSimplex m ι)) :=
  ⟨Quotient.mk _, continuous_quot_mk⟩

include hι in
theorem isQuotientCoveringMap_quotientMap (hm : 1 ≤ m) (Γ : Subgroup (Equiv.Perm ι × ℤˣ)) :
    IsQuotientCoveringMap (quotientMap (m := m) Γ) Γ :=
  have := isCancelSMul_subgroup hι hm Γ
  IsFreeAction.isQuotientCoveringMap_of_finite fun _ _ => IsCancelSMul.eq_one_of_smul

include hι in
/-- **Height bounds from orbits.** If the subgroup `W` of `Perm ι` has `t ≥ 2` orbits, then the
class `w₁` of the double cover `P / W → P / (W × {±1})` satisfies `w₁ʲ = 0` for every
`j > (m + 2) - t` with odd `C(m + 1, j)`. -/
theorem heightLE_cover_of_odd_choose (hm : 1 ≤ m) {W : Subgroup (Equiv.Perm ι)} {t j : ℕ}
    (ht : 2 ≤ t) (hW : t ≤ Nat.card (orbitRel.Quotient W ι)) (hj : m + 2 < j + 1 + t)
    (hodd : Odd ((m + 1).choose (j + 1))) : Z2.HeightLE (CoverOfSubgroup m W) j := by
  classical
  have hq := isQuotientCoveringMap_quotientMap hι hm (W.prod (⊤ : Subgroup ℤˣ))
  refine (Z2.heightLE_iff_of_cover
    (AssociatedCover.isQuotientCoveringMap_toBase (signHom W) hq)).2 ?_
  obtain ⟨k, hk, L, hL⟩ := exists_fixed_isometry W ht hW
  have hr := finrank_sumZero hι
  have hr' : finrank ℝ (sumZero ι) = finrank ℝ (SphereAmbient m) := by
    rw [hr, finrank_sphereAmbient]
  have : Nontrivial (sumZero ι) := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let ρ : ↥(W.prod (⊤ : Subgroup ℤˣ)) →* (sumZero ι ≃ₗᵢ[ℝ] sumZero ι) :=
    (permRep ι).comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _))
  let T : C(LabelledSimplex m ι, sumZero ι →L[ℝ] SphereAmbient m) :=
    ⟨fun b => LinearMap.toContinuousLinearMap b.frame, continuous_clm_apply.2 fun c =>
      continuous_finsetSum _ fun i _ =>
        (AngSphere.continuous_coe.comp (continuous_vertex i)).const_smul (c.1 i)⟩
  exact RepresentationBundle.mono_w₁_eq_zero_of_fixed hq (signHom W) ρ hr' T
    (fun b => b.frame_injective) (fun g b c => frame_smul g.1 b c) L
    (fun g v => hL g.1.1 g.2.1 v) (i := j + 1) (by omega) (by rwa [hr])

end LabelledSimplex

/-- **The height of `F_m`, first case.** If `(m + 2) - s₂(m + 2) < j < m + 2` and `C(m + 1, j)` is
odd, then `ω(F_m)ʲ = 0`, that is, the Stiefel–Whitney height of `F_m` is at most `j - 1`. -/
theorem heightLE_simplexSpace_of_odd_choose {m j : ℕ} (hm : 1 ≤ m)
    (h1 : m + 2 - binaryOnes (m + 2) < j) (h2 : j < m + 2) (hodd : Odd ((m + 1).choose j)) :
    Z2.HeightLE (SimplexSpace m) (j - 1) := by
  classical
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hι : Fintype.card (Fin (m + 2)) = m + 2 := Fintype.card_fin _
  let Q : Sylow 2 (Equiv.Perm (Fin (m + 2))) := default
  let W : Subgroup (Equiv.Perm (Fin (m + 2))) := Q
  have hW : Odd W.index := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Q.not_dvd_index
  have : Fintype (orbitRel.Quotient W (Fin (m + 2))) := Fintype.ofFinite _
  have ht := binaryOnes_le_card_orbits (G := W) (α := Fin (m + 2)) Q.isPGroup
  rw [hι, ← Nat.card_eq_fintype_card] at ht
  exact LabelledSimplex.heightLE_of_odd_index hι hm hW
    (LabelledSimplex.heightLE_cover_of_odd_choose hι hm (by omega) ht (by omega) hodd)

/-- **The height of `F_m` if `m + 2` is not a power of two**: `swh(F_m) ≤ κ_bin(m + 2) - 1`. -/
theorem heightLE_simplexSpace_of_kappaBin_lt {m : ℕ} (hm : 1 ≤ m)
    (h : kappaBin (m + 2) < m + 2) :
    Z2.HeightLE (SimplexSpace m) (kappaBin (m + 2) - 1) := by
  rcases kappaBin_spec (m + 2) with h1 | h1
  · exact absurd h1 h.ne
  · exact heightLE_simplexSpace_of_odd_choose hm h1.1 h1.2.1 h1.2.2

/-- The height of `F₄` is at most `4`. -/
theorem heightLE_simplexSpace_four : Z2.HeightLE (SimplexSpace 4) 4 := by
  have h := heightLE_simplexSpace_of_kappaBin_lt (m := 4) (by norm_num) (by
    change kappaBin 6 < 6
    rw [kappaBin_six]
    norm_num)
  rwa [show kappaBin (4 + 2) = 5 from kappaBin_six] at h

end TopComb.Rips.Plateau
