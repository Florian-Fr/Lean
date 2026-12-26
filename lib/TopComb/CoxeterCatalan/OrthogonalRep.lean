module

public import TopComb.CoxeterCatalan.Lattice
public import TauCeti.GroupTheory.Coxeter.Geometric.Sign
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite Coxeter groups as reflection groups

Every finite Coxeter group acts on a Euclidean space as a reflection group: an inner product that is
invariant under the geometric representation is found by averaging over the group. Thus the results
about finite reflection groups hold for finite Coxeter systems.

* `TopComb.CoxeterCatalan.IsOrthogonalRep cs ρ e`: the group of the Coxeter system `cs` acts by
  isometries, `ρ`, on a Euclidean space with a basis `e` of unit vectors such that the simple
  reflection `s i` acts as the reflection at `e i`, and the vector `ρ w (e i)` has only nonnegative
  coordinates if `s i` is not a right descent of `w`.
* `TopComb.CoxeterCatalan.exists_isOrthogonalRep`: **every finite Coxeter system has such a
  representation.**
* `TopComb.CoxeterCatalan.IsOrthogonalRep.roots_range`: the roots of the image are the vectors
  `ρ w (e i)`.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.isReflection_iff`: an element is a reflection of the
  Coxeter system if and only if it acts as a reflection.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.isCoxeterElement_wordProd`: the products of all simple
  reflections in any order act as Coxeter elements.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitres 4 à 6, Hermann, 1968.
* J. E. Humphreys, *Reflection groups and Coxeter groups*, Cambridge University Press, 1990.
-/

@[expose] public section

open Module Submodule Set
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V}

/-- **Orthogonal representations of a Coxeter system**: the simple reflections act as the
reflections at the vectors of a basis `e` of unit vectors, and the vector `ρ w (e i)` has only
nonnegative coordinates if `s i` is not a right descent of `w`. -/
structure IsOrthogonalRep (cs : CoxeterSystem M G) (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (e : B → V) :
    Prop where
  injective : Function.Injective ρ
  linearIndependent : LinearIndependent ℝ e
  span_eq_top : span ℝ (range e) = ⊤
  norm_eq_one : ∀ i, ‖e i‖ = 1
  map_simple : ∀ i, ρ (cs.simple i) = vrefl (e i)
  mem_of_not_isRightDescent : ∀ w i, ¬cs.IsRightDescent w i → ρ w (e i) ∈ span ℝ≥0 (range e)

/-! ### Existence -/

/-- An isometric involution that is `-1` on `v` and changes every vector by a multiple of `v` is the
reflection at `v`. -/
theorem eq_vrefl_of_forall {f : V ≃ₗᵢ[ℝ] V} {v : V} (hv : v ≠ 0) (h : f v = -v)
    (h' : ∀ u, ∃ a : ℝ, f u = u - a • v) : f = vrefl v := by
  refine LinearIsometryEquiv.ext fun u => ?_
  obtain ⟨a, ha⟩ := h' u
  have h₁ : ⟪f v, f u⟫ = ⟪v, u⟫ := f.inner_map_map v u
  have h₂ : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 hv
  rw [h, ha, inner_neg_left, inner_sub_right, real_inner_smul_right] at h₁
  rw [ha, vrefl_apply]
  congr 2
  rw [eq_div_iff h₂]
  linarith

section Average

variable (cs) [Fintype G] [Fintype B]

/-- The inner product on the space of the geometric representation of a finite Coxeter group that is
the average of the standard inner product. -/
@[instance_reducible]
noncomputable def averageCore : InnerProductSpace.Core ℝ (B →₀ ℝ) where
  inner u v := ∑ w : G, ∑ i, cs.geometricRepresentation w u i * cs.geometricRepresentation w v i
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  add_left u v y := by
    simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left u v a := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, conj_trivial, Finset.mul_sum]
  definite u h := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _] at h
    have h₁ := h 1 (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h₁
    refine Finsupp.ext fun i => ?_
    have h₂ := mul_self_eq_zero.1 (h₁ i (Finset.mem_univ _))
    rwa [map_one, one_apply_eq_self] at h₂

theorem averageCore_inner_map (w : G) (u v : B →₀ ℝ) :
    (averageCore cs).inner (cs.geometricRepresentation w u) (cs.geometricRepresentation w v) =
      (averageCore cs).inner u v := by
  change (∑ w' : G, ∑ i, cs.geometricRepresentation w' (cs.geometricRepresentation w u) i *
    cs.geometricRepresentation w' (cs.geometricRepresentation w v) i) =
    ∑ w' : G, ∑ i, cs.geometricRepresentation w' u i * cs.geometricRepresentation w' v i
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun w' => ?_
  simp only [Equiv.coe_mulRight, map_mul, mul_apply_eq_comp]

end Average

/-- **Every finite Coxeter group is a reflection group.** A finite Coxeter system has an orthogonal
representation on `ℝᵇ`, where `b` is the number of the simple reflections. -/
theorem exists_isOrthogonalRep (cs : CoxeterSystem M G) [Finite G] [Fintype B] :
    ∃ (ρ : G →* (EuclideanSpace ℝ B ≃ₗᵢ[ℝ] EuclideanSpace ℝ B)) (e : B → EuclideanSpace ℝ B),
      IsOrthogonalRep cs ρ e := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let core := averageCore cs
  let _ : NormedAddCommGroup (B →₀ ℝ) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (B →₀ ℝ) := InnerProductSpace.ofCore core.toCore
  have hinner (w : G) (u v : B →₀ ℝ) :
      ⟪cs.geometricRepresentation w u, cs.geometricRepresentation w v⟫ = ⟪u, v⟫ :=
    averageCore_inner_map cs w u v
  have hfin : finrank ℝ (B →₀ ℝ) = Fintype.card B := by simp
  let φ : (B →₀ ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ B :=
    ((stdOrthonormalBasis ℝ (B →₀ ℝ)).reindex
      ((finCongr hfin).trans (Fintype.equivFin B).symm)).repr
  -- the action by isometries
  let ρ₀ (w : G) : (B →₀ ℝ) ≃ₗᵢ[ℝ] (B →₀ ℝ) :=
    { toFun := cs.geometricRepresentation w
      invFun := cs.geometricRepresentation w⁻¹
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun u => by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun u => by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      norm_map' := fun u => by
        change ‖cs.geometricRepresentation w u‖ = ‖u‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, hinner] }
  have hρ₀ (w : G) (u : B →₀ ℝ) : ρ₀ w u = cs.geometricRepresentation w u := rfl
  let ρ : G →* (EuclideanSpace ℝ B ≃ₗᵢ[ℝ] EuclideanSpace ℝ B) :=
    { toFun := fun w => (φ.symm.trans (ρ₀ w)).trans φ
      map_one' := by
        refine LinearIsometryEquiv.ext fun u => ?_
        change φ (cs.geometricRepresentation 1 (φ.symm u)) = u
        rw [map_one, one_apply_eq_self, φ.apply_symm_apply]
      map_mul' := fun w w' => by
        refine LinearIsometryEquiv.ext fun u => ?_
        change φ (cs.geometricRepresentation (w * w') (φ.symm u)) =
          φ (cs.geometricRepresentation w (φ.symm (φ (cs.geometricRepresentation w' (φ.symm u)))))
        rw [map_mul, mul_apply_eq_comp, φ.symm_apply_apply] }
  have hρ (w : G) (u : B →₀ ℝ) : ρ w (φ u) = φ (cs.geometricRepresentation w u) := by
    change φ (cs.geometricRepresentation w (φ.symm (φ u))) = _
    rw [φ.symm_apply_apply]
  let b (i : B) : B →₀ ℝ := Finsupp.single i 1
  have hb0 (i : B) : b i ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hn (i : B) : 0 < ‖b i‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hb0 i))
  let e (i : B) : EuclideanSpace ℝ B := φ (‖b i‖⁻¹ • b i)
  have hli : LinearIndependent ℝ e := by
    have h₁ : LinearIndependent ℝ b := Finsupp.linearIndependent_single_one ℝ B
    have h₂ := h₁.units_smul fun i => Units.mk0 ‖b i‖⁻¹ (hn i).ne'
    exact h₂.map' φ.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  have hcone {u : B →₀ ℝ} (hu : 0 ≤ u) : φ u ∈ span ℝ≥0 (range e) := by
    have h₁ : φ u = ∑ i, (⟨u i * ‖b i‖, mul_nonneg (hu i) (norm_nonneg _)⟩ : ℝ≥0) • e i := by
      have h₂ : u = ∑ i, u i • b i := by
        refine Finsupp.ext fun j => ?_
        simp [b]
      conv_lhs => rw [h₂, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (u i * ‖b i‖) • φ (‖b i‖⁻¹ • b i)
      rw [← map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hb0 i)), mul_one]
    rw [h₁]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (mem_range_self i))
  refine ⟨ρ, e, ?_, hli, ?_, fun i => ?_, fun i => ?_, fun w i hi => ?_⟩
  · refine (injective_iff_map_eq_one ρ).2 fun w hw => ?_
    refine cs.geometricRepresentation_injective (LinearMap.ext fun u => φ.injective ?_)
    rw [← hρ, hw, map_one]
    rfl
  · exact hli.span_eq_top_of_card_eq_finrank' (by simp)
  · change ‖φ (‖b i‖⁻¹ • b i)‖ = 1
    rw [φ.norm_map]
    exact norm_smul_inv_norm (hb0 i)
  · refine eq_vrefl_of_forall (hli.ne_zero i) ?_ fun u => ?_
    · change ρ (cs.simple i) (φ (‖b i‖⁻¹ • b i)) = -φ (‖b i‖⁻¹ • b i)
      rw [hρ, cs.geometricRepresentation_simple, map_smul, M.geometricReflection_apply_single_self,
        smul_neg, map_neg]
    · refine ⟨2 * M.geometricForm (b i) (φ.symm u) * ‖b i‖, ?_⟩
      obtain ⟨u, rfl⟩ := φ.surjective u
      change _ = _ - _ • φ (‖b i‖⁻¹ • b i)
      rw [hρ, cs.geometricRepresentation_simple, M.geometricReflection_apply, φ.symm_apply_apply,
        map_sub, ← map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hb0 i)),
        mul_one]
  · change ρ w (φ (‖b i‖⁻¹ • b i)) ∈ _
    rw [hρ, map_smul]
    exact hcone (smul_nonneg (hn i).le ((cs.geometricRepresentation_single_pos_iff w i).2 hi).le)

/-! ### Roots, reflections and Coxeter elements -/

namespace IsOrthogonalRep

variable (h : IsOrthogonalRep cs ρ e)
include h

/-- If `s i` is a right descent of `w`, then `ρ w (e i)` has only nonpositive coordinates. -/
theorem neg_mem_of_isRightDescent {w : G} {i : B} (hi : cs.IsRightDescent w i) :
    -ρ w (e i) ∈ span ℝ≥0 (range e) := by
  have h₁ := h.mem_of_not_isRightDescent (w * cs.simple i) i
    (cs.isRightDescent_iff_not_isRightDescent_mul.1 hi)
  rwa [map_mul, mul_apply, h.map_simple, vrefl_self (h.linearIndependent.ne_zero i),
    map_neg] at h₁

/-- **Every root is positive or negative.** -/
theorem mem_or_neg_mem (w : G) (i : B) :
    ρ w (e i) ∈ span ℝ≥0 (range e) ∨ -ρ w (e i) ∈ span ℝ≥0 (range e) := by
  by_cases hi : cs.IsRightDescent w i
  · exact Or.inr (h.neg_mem_of_isRightDescent hi)
  · exact Or.inl (h.mem_of_not_isRightDescent w i hi)

theorem mem_roots (w : G) (i : B) : ρ w (e i) ∈ roots ρ.range :=
  ⟨by rw [(ρ w).norm_map, h.norm_eq_one], by
    rw [vrefl_map, ← h.map_simple, ← map_inv, ← map_mul, ← map_mul]
    exact ⟨_, rfl⟩⟩

theorem mem_roots_basis (i : B) : e i ∈ roots ρ.range := by
  simpa using h.mem_roots 1 i

theorem range_le_closure {S : Set V} (hS : ∀ i, e i ∈ S) :
    ρ.range ≤ Subgroup.closure (vrefl '' S) := by
  rintro _ ⟨w, rfl⟩
  induction w using cs.simple_induction with
  | simple i =>
    rw [h.map_simple]
    exact Subgroup.subset_closure ⟨_, hS i, rfl⟩
  | one => exact map_one ρ ▸ one_mem _
  | mul w w' h₁ h₂ => exact map_mul ρ w w' ▸ mul_mem h₁ h₂

theorem isReflectionGroup : IsReflectionGroup ρ.range := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) (h.range_le_closure h.mem_roots_basis)
  rintro _ ⟨v, hv, rfl⟩
  exact hv.2

/-- **The roots** of the image of an orthogonal representation of a finite Coxeter group are the
vectors `ρ w (e i)`. -/
theorem roots_range [Finite G] : roots ρ.range = {v | ∃ w i, ρ w (e i) = v} := by
  have : Finite ρ.range := Set.finite_range ρ
  refine roots_eq_of_closure ?_ ?_ ?_ (h.range_le_closure fun i => ⟨1, i, by simp⟩)
  · rintro _ ⟨w, i, rfl⟩
    exact h.mem_roots w i
  · rintro _ ⟨w, i, rfl⟩
    refine ⟨w * cs.simple i, i, ?_⟩
    rw [map_mul, mul_apply, h.map_simple,
      vrefl_self (h.linearIndependent.ne_zero i), map_neg]
  · rintro _ ⟨w, rfl⟩ _ ⟨w', i, rfl⟩
    exact ⟨w * w', i, by rw [map_mul, mul_apply]⟩

/-- **Reflections.** An element of a finite Coxeter group is conjugate to a simple reflection if and
only if it acts as a reflection. -/
theorem isReflection_iff [Finite G] {t : G} :
    cs.IsReflection t ↔ ρ t ∈ vrefl '' roots ρ.range := by
  constructor
  · rintro ⟨w, i, rfl⟩
    exact ⟨_, h.mem_roots w i, by rw [vrefl_map, ← h.map_simple, map_mul, map_mul, map_inv]⟩
  · rintro ⟨v, hv, hvt⟩
    rw [h.roots_range] at hv
    obtain ⟨w, i, rfl⟩ := hv
    refine ⟨w, i, h.injective ?_⟩
    rw [← hvt, vrefl_map, ← h.map_simple, map_mul, map_mul, map_inv]

/-- There is a vector in the open fundamental chamber. -/
theorem exists_inner_eq_one [FiniteDimensional ℝ V] : ∃ x : V, ∀ i, ⟪e i, x⟫ = 1 := by
  let b : Basis B ℝ V := Basis.mk h.linearIndependent h.span_eq_top.ge
  let f : V →ₗ[ℝ] ℝ := b.constr ℝ fun _ => (1 : ℝ)
  refine ⟨(InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap, fun i => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have h₁ : b i = e i := Basis.mk_apply _ _ i
  change f (e i) = 1
  rw [← h₁]
  exact b.constr_basis ℝ _ i

omit h in
/-- The positive cone of the list of all simple roots. -/
theorem posCone_map {ω : List B} (hω' : ∀ i, i ∈ ω) :
    posCone (ω.map e) = span ℝ≥0 (range e) := by
  have hset : {v | v ∈ ω.map e} = range e := by
    ext v
    simp only [mem_ofPred_eq, List.mem_map, mem_range]
    exact ⟨fun ⟨i, _, h₁⟩ => ⟨i, h₁⟩, fun ⟨i, h₁⟩ => ⟨i, hω' i, h₁⟩⟩
  rw [posCone, hset]

/-- **The simple roots.** A list of all vectors of the basis, each once, is a simple list. -/
theorem isSimpleList [Finite G] {x : V} (hx : ∀ i, ⟪e i, x⟫ = 1) {ω : List B} (hω : ω.Nodup)
    (hω' : ∀ i, i ∈ ω) : (∀ v ∈ roots ρ.range, ⟪v, x⟫ ≠ 0) ∧ IsSimpleList ρ.range x (ω.map e) := by
  have hset : {v | v ∈ ω.map e} = range e := by
    ext v
    simp only [mem_ofPred_eq, List.mem_map, mem_range]
    exact ⟨fun ⟨i, _, h₁⟩ => ⟨i, h₁⟩, fun ⟨i, h₁⟩ => ⟨i, hω' i, h₁⟩⟩
  have hpos : ∀ v ∈ ω.map e, 0 < ⟪v, x⟫ := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact (hx i).symm ▸ one_pos
  have hcone : posCone (ω.map e) = span ℝ≥0 (range e) := posCone_map hω'
  have hroot : ∀ v ∈ roots ρ.range, v ∈ posCone (ω.map e) ∨ -v ∈ posCone (ω.map e) := by
    intro v hv
    rw [h.roots_range] at hv
    obtain ⟨w, i, rfl⟩ := hv
    rw [hcone]
    exact h.mem_or_neg_mem w i
  refine ⟨fun v hv => ?_, ⟨hω.map h.linearIndependent.injective, ?_, fun v hv => ?_, hpos,
    fun v hv hvx _ => (hroot v hv).resolve_right fun h₁ => ?_⟩⟩
  · rcases hroot v hv with h₁ | h₁
    · exact (inner_pos_of_mem_posCone hpos h₁ (ne_zero_of_mem_roots hv)).ne'
    · have := inner_pos_of_mem_posCone hpos h₁ (neg_ne_zero.2 (ne_zero_of_mem_roots hv))
      rw [inner_neg_left] at this
      exact (neg_pos.1 this).ne
  · rw [hset]
    exact h.linearIndependent.linearIndepOn_id
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    exact h.mem_roots_basis i
  · have := inner_nonneg_of_mem_posCone hpos h₁
    rw [inner_neg_left] at this
    linarith

theorem map_wordProd (ω : List B) : ρ (cs.wordProd ω) = coxElt (ω.map e) := by
  induction ω with
  | nil => simp [coxElt]
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, ih, h.map_simple, coxElt, coxElt, List.map_cons, List.map_cons,
      List.prod_cons]

/-- **Coxeter elements.** The product of all simple reflections in any order acts as a Coxeter
element of the reflection group. -/
theorem isCoxeterElement_wordProd [Finite G] [FiniteDimensional ℝ V] {ω : List B} (hω : ω.Nodup)
    (hω' : ∀ i, i ∈ ω) : IsCoxeterElement ρ.range (ρ (cs.wordProd ω)) := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨h₁, h₂⟩ := h.isSimpleList hx hω hω'
  refine ⟨x, ω.map e, h₁, h₂, ?_, (h.map_wordProd ω).symm⟩
  have h₃ : span ℝ {v | v ∈ ω.map e} = ⊤ := by
    rw [eq_top_iff, ← h.span_eq_top]
    refine span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact List.mem_map.2 ⟨i, hω' i, rfl⟩
  refine h₃.trans (eq_top_iff.2 ?_).symm
  rw [← h₃]
  exact span_mono h₂.mem_roots

/-- **Reflection length in Coxeter groups.** The least number of reflections with product `w` is the
codimension of the space of the fixed vectors of `w`. (R. W. Carter, *Conjugacy classes in the Weyl
group*, 1972.) -/
theorem setWordLength_eq [Finite G] [FiniteDimensional ℝ V] (w : G) :
    Monoid.setWordLength {t | cs.IsReflection t} w = movedRank (ρ w) := by
  have : Finite ρ.range := Set.finite_range ρ
  rw [← h.isReflectionGroup.setWordLength_eq ⟨w, rfl⟩, Monoid.setWordLength_def,
    Monoid.setWordLength_def]
  congr 1
  ext n
  constructor
  · rintro ⟨l, ⟨hl, rfl⟩, rfl⟩
    refine ⟨l.map ρ, ⟨fun a ha => ?_, (map_list_prod ρ l).symm⟩, List.length_map _⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact h.isReflection_iff.1 (hl t ht)
  · rintro ⟨l, ⟨hl, hl'⟩, rfl⟩
    obtain ⟨m, rfl⟩ : l ∈ range (List.map ρ) := by
      rw [range_list_map]
      intro a ha
      obtain ⟨v, hv, rfl⟩ := hl a ha
      exact hv.2
    rw [← map_list_prod] at hl'
    exact ⟨m, ⟨fun t ht => h.isReflection_iff.2 (hl _ (List.mem_map_of_mem ht)), h.injective hl'⟩,
      (List.length_map _).symm⟩

end IsOrthogonalRep

end TopComb.CoxeterCatalan
