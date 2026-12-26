module

public import TopComb.Polytopes.Levels
public import TopComb.Polytopes.TightFaces
public import TopComb.CoxeterComplex.SymmetricGroup

/-!
# The permutohedron

The permutohedron is the convex hull of the points `(σ 0, …, σ (n - 1))` for the permutations `σ` of
`{0, …, n - 1}`. Its nonempty faces correspond to the chains of proper nonempty subsets of
`{0, …, n - 1}`, that is, to the ordered set partitions, with the opposite order: the face of a chain
`C` is given by the equations `∑ i ∈ A, x i = 0 + 1 + ⋯ + (|A| - 1)` for `A ∈ C`.

* `TopComb.Polytopes.tightSystem_permutohedron`: the description of the faces.
* `TopComb.Polytopes.extremePoints_permutohedron`, `TopComb.Polytopes.ncard_extremePoints_permutohedron`:
  the vertices are the given points, and their number is `n!`.
* `TopComb.Polytopes.affineDim_permutohedron`: the dimension is `n - 1`.
* `TopComb.Polytopes.coxeterFaceOrderIso`: **the proper nonempty faces of the permutohedron are the
  faces of the Coxeter complex of the symmetric group, with the opposite order**.
* `TopComb.Polytopes.nonempty_homeomorph_coxeterComplex_permutohedron`: the order complex of the
  proper nonempty faces is homeomorphic to the Coxeter complex.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995.
-/

@[expose] public section

open Set Convex TauCeti TauCeti.BraidGroup TauCeti.AbstractSimplicialComplex TopComb.Coxeter

namespace TopComb.Polytopes

variable {n : ℕ}

/-- The point `(σ 0, …, σ (n - 1))`. -/
def permPoint (σ : Equiv.Perm (Fin n)) : Fin n → ℝ := fun i => ((σ i : ℕ) : ℝ)

theorem permPoint_injective : Function.Injective (permPoint (n := n)) := fun _ _ h =>
  Equiv.ext fun i => Fin.ext (Nat.cast_injective (R := ℝ) (congrFun h i))

/-- **The permutohedron**: the convex hull of the points `(σ 0, …, σ (n - 1))`. -/
def permutohedron (n : ℕ) : Set (Fin n → ℝ) := convexHull ℝ (range (permPoint (n := n)))

theorem permPoint_mem (σ : Equiv.Perm (Fin n)) : permPoint σ ∈ permutohedron n :=
  subset_convexHull ℝ _ (mem_range_self σ)

theorem isPolytope_permutohedron (n : ℕ) : IsPolytope (permutohedron n) := by
  have h := isPolytope_convexHull_finset (finite_range (permPoint (n := n))).toFinset
  rwa [Finite.coe_toFinset] at h

private theorem sum_range_le (B : Finset ℕ) :
    ∑ k ∈ Finset.range B.card, k ≤ ∑ k ∈ B, k ∧
      (∑ k ∈ B, k = ∑ k ∈ Finset.range B.card, k → B = Finset.range B.card) := by
  set R := Finset.range B.card with hR
  have h1 := Finset.sum_inter_add_sum_sdiff B R (fun k => k)
  have h2 := Finset.sum_inter_add_sum_sdiff R B (fun k => k)
  rw [Finset.inter_comm] at h2
  have hc : (B \ R).card = (R \ B).card := Finset.card_sdiff_comm (by simp [hR])
  have h3 : (B \ R).card * B.card ≤ ∑ k ∈ B \ R, k := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun k hk => ?_
    simpa [hR] using (Finset.mem_sdiff.1 hk).2
  have h4 : ∑ k ∈ R \ B, (k + 1) ≤ (R \ B).card * B.card := by
    rw [← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    exact Finset.mem_range.1 (Finset.mem_sdiff.1 hk).1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h4
  rw [hc] at h3
  refine ⟨by omega, fun h => ?_⟩
  have h5 : (R \ B).card = 0 := by omega
  exact (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1
    (Finset.card_eq_zero.1 h5)) (by simp [hR])).symm

/-- The least sum `0 + 1 + ⋯ + (|A| - 1)` of the coordinates in `A`. -/
def permBound (A : Finset (Fin n)) : ℝ := ((∑ k ∈ Finset.range A.card, k : ℕ) : ℝ)

theorem permBound_le (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    permBound A ≤ ∑ i ∈ A, permPoint σ i ∧
      (∑ i ∈ A, permPoint σ i = permBound A ↔ ∀ a, a ∈ A ↔ (σ a : ℕ) < A.card) := by
  let e : Fin n ↪ ℕ := σ.toEmbedding.trans Fin.valEmbedding
  have he : ∀ i, e i = (σ i : ℕ) := fun _ => rfl
  have h1 : ∑ i ∈ A, permPoint σ i = ((∑ k ∈ A.map e, k : ℕ) : ℝ) := by
    rw [Finset.sum_map]
    push_cast
    rfl
  have h2 := sum_range_le (A.map e)
  rw [Finset.card_map] at h2
  rw [h1, permBound, Nat.cast_le, Nat.cast_inj]
  refine ⟨h2.1, fun h a => ?_, fun h => ?_⟩
  · have h3 := h2.2 h
    rw [← Finset.mem_range, ← he, ← h3, Finset.mem_map']
  · congr 1
    ext k
    rw [Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (h a).1 ha
    · intro hk
      have hkn : k < n := hk.trans_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n))
      exact ⟨σ.symm ⟨k, hkn⟩, (h _).2 (by simpa using hk), by simp [he]⟩

/-- The sum of the coordinates in `A`, as a linear functional. -/
def permSum (A : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ A, LinearMap.proj i

@[simp] theorem permSum_apply (A : Finset (Fin n)) (x : Fin n → ℝ) :
    permSum A x = ∑ i ∈ A, x i := by
  simp [permSum]

theorem sum_of_mem_permutohedron {x : Fin n → ℝ} (hx : x ∈ permutohedron n) :
    ∑ i, x i = ∑ i : Fin n, ((i : ℕ) : ℝ) := by
  have h : permutohedron n ⊆ {x | permSum Finset.univ x = ∑ i : Fin n, ((i : ℕ) : ℝ)} := by
    refine convexHull_min ?_ (convex_hyperplane (permSum Finset.univ).isLinear _)
    rintro _ ⟨σ, rfl⟩
    rw [mem_ofPred_eq, permSum_apply]
    exact Equiv.sum_comp σ fun i : Fin n => ((i : ℕ) : ℝ)
  simpa using h hx

theorem permBound_le_of_mem (A : Finset (Fin n)) {x : Fin n → ℝ} (hx : x ∈ permutohedron n) :
    permBound A ≤ permSum A x := by
  have h : permutohedron n ⊆ {x | permBound A ≤ permSum A x} := by
    refine convexHull_min ?_ (convex_halfSpace_ge (permSum A).isLinear _)
    rintro _ ⟨σ, rfl⟩
    rw [mem_ofPred_eq, permSum_apply]
    exact (permBound_le σ A).1
  exact h hx

/-- **The faces of the permutohedron correspond to the chains of proper nonempty subsets.** -/
theorem tightSystem_permutohedron (n : ℕ) :
    TightSystem (permutohedron n) (fun A : ProperSubset n => permSum A.1) (fun A => permBound A.1)
      {C | IsChain (· ≤ ·) (C : Set (ProperSubset n))} := by
  have hadapt : ∀ C : Finset (ProperSubset n), IsChain (· ≤ ·) (C : Set (ProperSubset n)) →
      ∃ τ : Equiv.Perm (Fin n), ∀ A ∈ C, ∀ a, a ∈ A.1 ↔ (τ a : ℕ) < A.1.card := by
    intro C hC
    obtain ⟨σ, hσ⟩ := exists_perm_of_isChain (s := C.map (.subtype _)) (by
      intro x hx y hy _
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact hC.total hp hq)
    refine ⟨σ.symm, fun A hA a => ?_⟩
    have := hσ A.1 (Finset.mem_map_of_mem _ hA) (σ.symm a)
    rwa [Equiv.apply_symm_apply] at this
  have hmem : ∀ (C : Finset (ProperSubset n)) (τ : Equiv.Perm (Fin n)),
      (∀ A ∈ C, ∀ a, a ∈ A.1 ↔ (τ a : ℕ) < A.1.card) →
      permPoint τ ∈ tightFace (permutohedron n) (fun A : ProperSubset n => permSum A.1)
        (fun A => permBound A.1) C := fun C τ hτ =>
    ⟨permPoint_mem τ, fun A hA => (permSum_apply _ _).trans ((permBound_le τ A.1).2.2 (hτ A hA))⟩
  refine ⟨isPolytope_permutohedron n, fun A x hx => permBound_le_of_mem A.1 hx, fun C hC => ?_,
    fun C hC A hA => ?_, fun l => ?_⟩
  · obtain ⟨τ, hτ⟩ := hadapt C hC
    exact ⟨_, hmem C τ hτ⟩
  · obtain ⟨τ, hτ⟩ := hadapt C hC
    by_cases hτA : ∀ a, a ∈ A.1 ↔ (τ a : ℕ) < A.1.card
    · have hpos : 0 < A.1.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 A.2.1)
      have hlt : A.1.card < n := by
        have := (Finset.card_lt_iff_ne_univ A.1).2 A.2.2
        rwa [Fintype.card_fin] at this
      let u : Fin n := ⟨A.1.card - 1, by omega⟩
      let v : Fin n := ⟨A.1.card, hlt⟩
      have hswap : ∀ (m : ℕ), m ≠ A.1.card → ∀ b : Fin n, (Equiv.swap u v b : ℕ) < m ↔ (b : ℕ) < m := by
        intro m hm b
        by_cases hbu : b = u
        · rw [hbu, Equiv.swap_apply_left]
          simp only [u, v]
          omega
        · by_cases hbv : b = v
          · rw [hbv, Equiv.swap_apply_right]
            simp only [u, v]
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
      refine ⟨permPoint (τ.trans (Equiv.swap u v)), hmem C _ fun B hB a => ?_, fun h => ?_⟩
      · rw [hτ B hB a, Equiv.trans_apply, hswap]
        intro hBA
        refine hA ?_
        have : B = A := Subtype.ext (Finset.ext fun a => by rw [hτ B hB a, hτA a, hBA])
        exact this ▸ hB
      · rw [permSum_apply] at h
        have h1 := (permBound_le _ A.1).2.1 h (τ.symm u)
        have h2 := hτA (τ.symm u)
        rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h1
        rw [Equiv.apply_symm_apply] at h2
        have h3 : (u : ℕ) = A.1.card - 1 := rfl
        have h4 : (v : ℕ) = A.1.card := rfl
        rw [h3] at h2
        rw [h4] at h1
        have := h1.1 (h2.2 (by omega))
        omega
    · exact ⟨_, hmem C τ hτ, fun h => hτA ((permBound_le τ A.1).2.1 ((permSum_apply _ _).symm.trans h))⟩
  · obtain ⟨r, μ, hμ, hl⟩ := exists_levels_functional l
    set L := levels fun i => l (Pi.single i 1)
    have hprop : ∀ A ∈ L, A ≠ ⊥ ∧ A ≠ ⊤ := fun A hA =>
      ⟨(mem_levels.1 hA).1.ne_empty, (mem_levels.1 hA).2.1⟩
    refine ⟨L.subtype _, ?_, fun A => μ A.1, r * ∑ i : Fin n, ((i : ℕ) : ℝ), ?_, fun x hx => ?_⟩
    · intro A hA B hB _
      rcases (isChain_levels _).total (Finset.mem_subtype.1 hA) (Finset.mem_subtype.1 hB) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact fun A hA => hμ A.1 (Finset.mem_subtype.1 hA)
    · rw [hl x, sum_of_mem_permutohedron hx]
      congr 1
      simp only [permSum_apply]
      rw [Finset.sum_subtype_of_mem (fun A => μ A * ∑ i ∈ A, x i) hprop]

theorem isChain_of_subset (C : Finset (ProperSubset n)) (hC : IsChain (· ≤ ·) (C : Set (ProperSubset n)))
    (D : Finset (ProperSubset n)) (hD : D ⊆ C) : IsChain (· ≤ ·) (D : Set (ProperSubset n)) :=
  hC.mono (Finset.coe_subset.2 hD)

/-- The chain of the `n - 1` initial segments of the permutation `σ`. -/
private theorem exists_maximal_chain (σ : Equiv.Perm (Fin n)) :
    ∃ C : Finset (ProperSubset n), IsChain (· ≤ ·) (C : Set (ProperSubset n)) ∧ C.card = n - 1 ∧
      ∀ A ∈ C, ∀ a, a ∈ A.1 ↔ (σ a : ℕ) < A.1.card := by
  refine ⟨Finset.univ.image fun i => permSubset i σ.symm, ?_, ?_, ?_⟩
  · intro A hA B hB _
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
    exact permSubset_le_or_le _ i j
  · rw [Finset.card_image_of_injective _ fun i j h => ((permSubset_eq_iff i j _ _).1 h).1,
      Finset.card_univ, Fintype.card_fin]
  · intro A hA a
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
    have hc : (permSubset i σ.symm).1.card = i.val + 1 := by
      rw [permSubset, Finset.card_map, card_initialSegment]
    rw [hc, mem_permSubset, Nat.lt_succ_iff]
    rfl

/-- **The dimension of the permutohedron** is `n - 1`. -/
theorem affineDim_permutohedron (n : ℕ) : affineDim (permutohedron n) = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Fin 0 → ℝ) := inferInstance
    exact affineDim_eq_zero_iff_subsingleton.2 fun x _ y _ => Subsingleton.elim x y
  refine le_antisymm ?_ ?_
  · have hle : vectorSpan ℝ (permutohedron n) ≤ LinearMap.ker (permSum (Finset.univ : Finset (Fin n))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, permSum_apply,
        sum_of_mem_permutohedron ha, sum_of_mem_permutohedron hb, sub_self]
    have hsurj : LinearMap.range (permSum (Finset.univ : Finset (Fin n))) = ⊤ := by
      refine LinearMap.range_eq_top.2 fun r => ⟨Pi.single ⟨0, hn⟩ r, ?_⟩
      simp
    have h := LinearMap.finrank_range_add_finrank_ker (permSum (Finset.univ : Finset (Fin n)))
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h
    have := Submodule.finrank_mono hle
    rw [affineDim]
    omega
  · obtain ⟨C, hC, hcard, -⟩ := exists_maximal_chain (1 : Equiv.Perm (Fin n))
    have := (tightSystem_permutohedron n).affineDim_add_card isChain_of_subset hC
    omega

/-- **The face of a chain** `C` has the dimension `n - 1 - |C|`. -/
theorem affineDim_tightFace_permutohedron {C : Finset (ProperSubset n)}
    (hC : IsChain (· ≤ ·) (C : Set (ProperSubset n))) :
    affineDim (tightFace (permutohedron n) (fun A : ProperSubset n => permSum A.1)
      (fun A => permBound A.1) C) + C.card = n - 1 := by
  rw [(tightSystem_permutohedron n).affineDim_add_card isChain_of_subset hC, affineDim_permutohedron]

/-- **The vertices of the permutohedron** are the points `(σ 0, …, σ (n - 1))`. -/
theorem extremePoints_permutohedron (n : ℕ) :
    (permutohedron n).extremePoints ℝ = range (permPoint (n := n)) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨C, hC, hcard, hσ⟩ := exists_maximal_chain σ
  obtain ⟨v, hv⟩ := ((tightSystem_permutohedron n).exists_eq_singleton_iff isChain_of_subset hC).2
    (hcard.trans (affineDim_permutohedron n).symm)
  have hmem : permPoint σ ∈ tightFace (permutohedron n) (fun A : ProperSubset n => permSum A.1)
      (fun A => permBound A.1) C :=
    ⟨permPoint_mem σ, fun A hA => (permSum_apply _ _).trans ((permBound_le σ A.1).2.2 (hσ A hA))⟩
  rw [hv, mem_singleton_iff] at hmem
  rw [hmem, ← isFace_singleton_iff (isPolytope_permutohedron n), ← hv]
  exact (tightSystem_permutohedron n).isFace_tightFace hC

/-- **The permutohedron has `n!` vertices.** -/
theorem ncard_extremePoints_permutohedron (n : ℕ) :
    ((permutohedron n).extremePoints ℝ).ncard = n.factorial := by
  rw [extremePoints_permutohedron, ← image_univ, ncard_image_of_injective _ permPoint_injective,
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-! ### The Coxeter complex -/

/-- The proper nonempty faces of the permutohedron are the simplices of the order complex of the
proper nonempty subsets, with the opposite order. -/
noncomputable def permutohedronFaceOrderIso (n : ℕ) :
    (TauCeti.SetLike.Face (orderComplex (ProperSubset n)))ᵒᵈ ≃o ProperFace (permutohedron n) :=
  OrderIso.trans (OrderIso.dual
    { toFun := fun C => ⟨C.1, (mem_orderComplex_iff.1 C.2).2, (mem_orderComplex_iff.1 C.2).1⟩
      invFun := fun C => ⟨C.1, mem_orderComplex_iff.2 ⟨C.2.2, C.2.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl })
    ((tightSystem_permutohedron n).properFaceOrderIso (by simp))

/-- **The proper nonempty faces of the permutohedron are the simplices of the Coxeter complex of the
symmetric group**, with the opposite order. -/
noncomputable def coxeterFaceOrderIso (n : ℕ) :
    (TauCeti.SetLike.Face (coxeterComplex (permCoxeterSystem n)))ᵒᵈ ≃o
      ProperFace (permutohedron n) :=
  OrderIso.trans (OrderIso.dual
    { toFun := fun σ => ⟨σ.1.map permVertexEquiv.toEmbedding, by
        have h : σ.1.image permVertexEquiv ∈
            (orderComplex (ProperSubset n)).toPreAbstractSimplicialComplex := by
          rw [← map_coxeterComplex_perm]
          exact PreAbstractSimplicialComplex.mem_map_iff.2 ⟨σ.1, σ.2, rfl⟩
        rw [Finset.map_eq_image]
        exact h⟩
      invFun := fun C => ⟨C.1.map permVertexEquiv.symm.toEmbedding, by
        classical
        have h : C.1 ∈ (orderComplex (ProperSubset n)).toPreAbstractSimplicialComplex := C.2
        rw [← map_coxeterComplex_perm] at h
        obtain ⟨σ, hσ, hσC⟩ := PreAbstractSimplicialComplex.mem_map_iff.1 h
        rw [← hσC, Finset.map_eq_image, Finset.image_image]
        simpa using hσ⟩
      left_inv := fun σ => Subtype.ext (by simp [Finset.map_map])
      right_inv := fun C => Subtype.ext (by simp [Finset.map_map])
      map_rel_iff' := Finset.map_subset_map })
    (permutohedronFaceOrderIso n)

/-- **The boundary of the permutohedron is the Coxeter complex of the symmetric group**, as a space:
the order complex of the proper nonempty faces and the Coxeter complex are homeomorphic. -/
theorem nonempty_homeomorph_coxeterComplex_permutohedron (n : ℕ) :
    Nonempty ((orderComplex (ProperFace (permutohedron n))).Realization ≃ₜ
      (coxeterComplex (permCoxeterSystem n)).Realization) := by
  classical
  obtain ⟨e⟩ := nonempty_homeomorph_orderComplex_perm (m := n)
  exact ⟨(Nerve.orderComplexHomeomorphOfOrderIso (permutohedronFaceOrderIso n).symm).trans
    ((Nerve.orderComplexDualHomeomorph _).symm.trans
      ((AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph _).trans e.symm))⟩

end TopComb.Polytopes
