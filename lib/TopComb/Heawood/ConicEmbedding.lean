module

public import TopComb.Heawood.ConicParity
public import TopComb.Heawood.VanKampen.JoinBound

/-!
# Robustly conic complexes in manifolds

Let `k ≥ 1`, let `K` be a finite simplicial complex, given as a family of faces that is closed under
subsets, and let `a` be a homological `ℤ/2`-embedding of the `k`-skeleton of `K` in a manifold `M`
of dimension `2k` without boundary, which need not be compact or connected.

* `TopComb.Heawood.imageForm`: the form `B(z, z') = Ω_M(a_*[z], a_*[z'])` on the `k`-dimensional
  cycles of `K`, where `Ω_M` is the intersection form of `M` modulo two;
* `TopComb.Heawood.isIntersectionForm_imageForm`: the form `B` is symmetric and has the two
  properties of intersection forms;
* `TopComb.Heawood.finrank_range_imageForm_le`: the rank of `B` is at most `β_k(M)`, the dimension
  of `H_k(M; ℤ/2)`;
* `TopComb.Heawood.conic_embedding_bound`: if `K` is robustly `(k+1)`-conic and `β_k(M)` is finite,
  then `β_k(M) ≥ a_{k+1} f_k(K) - b_{k+1} f_{k-1}(K)`;
* `TopComb.Heawood.exists_conic_embedding_bound`: the same with unspecified constants `a > 0` and
  `b ≤ 3` that depend only on `k`.

Here `TopComb.ExteriorRank.faceCount K d` is the number of faces with `d` vertices, that is,
`f_{d-1}(K)`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.BorelDiagonal TopComb.ExteriorRank TopComb TopComb.InvolutionDegree
    TopComb.EquivariantDiagonal
open scoped BigOperators Classical

namespace TopComb.Heawood

variable {V : Type} {M : Type} [TopologicalSpace M] {k : ℕ}

/-- The complex `L` is the `k`-skeleton of the family of faces `K`. -/
def IsSkeleton (K : Set (Finset V)) (k : ℕ) (L : PreAbstractSimplicialComplex V) : Prop :=
  ∀ s : Finset V, s ∈ L.faces ↔ s.Nonempty ∧ s ∈ K ∧ s.card ≤ k + 1

section Order

variable [LinearOrder V] {K : Set (Finset V)} {L : PreAbstractSimplicialComplex V}
  {a : ∀ q, Finset V → InvolutionDegree.Chain M q} {f : ∀ q, EquivariantDiagonal.Cochain (M × M) q}

/-- The values of an equivariant diagonal cocycle on the products of the images of two faces. -/
theorem isFacePairing_pairValue (hL : IsSkeleton K k L) (hf : IsEquivDiagonal (k + k) f)
    (ha : IsHomologicalEmbedding L k a) :
    IsFacePairing (RobustAdapter.truncated K (k + 1)) k (pairValue f a) where
  empty_left _ := pairValue_empty_left
  empty_right _ := pairValue_empty_right
  disjoint s hs t ht hs' ht' h := pairValue_disjoint hf ha (fun s hs => ((hL s).1 hs).2.2)
    ((hL s).2 ⟨hs', hs⟩) ((hL t).2 ⟨ht', ht⟩) h
  vertex v hv := pairValue_vertex hf ha ((hL _).2 ⟨singleton_nonempty v, hv⟩)
  boundary s hs t ht hs' ht' h := pairValue_boundary hf.equiv ha ((hL s).2 ⟨hs', hs⟩)
    ((hL t).2 ⟨ht', ht⟩) (by omega)

/-- The linear extension of the images of the faces with `q + 1` vertices. -/
def imageMap (a : ∀ q, Finset V → InvolutionDegree.Chain M q) (q : ℕ) :
    (Finset V →₀ ZMod 2) →ₗ[ZMod 2] InvolutionDegree.Chain M q :=
  Finsupp.linearCombination (ZMod 2) (a q)

/-- The intersection number as a bilinear map on chains of degree `k`. -/
def chainForm (M : Type) [TopologicalSpace M] (k : ℕ) :
    InvolutionDegree.Chain M k →ₗ[ZMod 2] InvolutionDegree.Chain M k →ₗ[ZMod 2] ZMod 2 :=
  (cross (rfl : k + k = k + k)).compr₂ (ev (diagonalCocycle M (k + k)))

/-- **The intersection form on cycles**: `B(z, z') = Ω_M(a_*[z], a_*[z'])` for `k`-dimensional
cycles `z` and `z'` of `K`. -/
def imageForm (K : Set (Finset V)) (k : ℕ) (a : ∀ q, Finset V → InvolutionDegree.Chain M q) :
    LinearMap.BilinForm (ZMod 2) (cycleSpace (ZMod 2) K (k + 1)) :=
  (chainForm M k).compl₁₂ (imageMap a k ∘ₗ (cycleSpace (ZMod 2) K (k + 1)).subtype)
    (imageMap a k ∘ₗ (cycleSpace (ZMod 2) K (k + 1)).subtype)

theorem imageForm_apply (z z' : cycleSpace (ZMod 2) K (k + 1)) :
    imageForm K k a z z' = intersectionNumber (imageMap a k z) (imageMap a k z') := rfl

theorem mem_of_mem_support {d : ℕ} (z : cycleSpace (ZMod 2) K d) {s : Finset V}
    (hs : s ∈ (z : Finset V →₀ ZMod 2).support) : s ∈ K ∧ s.card = d :=
  (Finsupp.mem_supported _ _).1 z.2.1 hs

/-- The form in terms of the function on pairs of faces. -/
theorem imageForm_eq (hf : IsEquivDiagonal (k + k) f) (z z' : cycleSpace (ZMod 2) K (k + 1)) :
    imageForm K k a z z' = linEval (facePart k (pairValue f a) 0) z z' := by
  change chainForm M k (Finsupp.linearCombination _ _ _) (Finsupp.linearCombination _ _ _) = _
  rw [linEval_expand, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 := (mem_of_mem_support z hs).2
  have h2 := (mem_of_mem_support z' ht).2
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, facePart,
    ite_eq_left (by omega), pairValue_eq h1 h2 rfl, hf.top_eq]
  change (z' : Finset V →₀ ZMod 2) t * ((z : Finset V →₀ ZMod 2) s * ev _ (cross rfl _ _)) = _
  ring

/-- The image of a cycle is a cycle. -/
theorem isCyc_imageMap (hL : IsSkeleton K k L) (ha : IsHomologicalEmbedding L k a)
    (z : cycleSpace (ZMod 2) K (k + 1)) : IsCyc k (imageMap a k z) := by
  cases k with
  | zero => trivial
  | succ l =>
    change bd M l (Finsupp.linearCombination _ _ _) = 0
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    have h1 : ∀ s ∈ (z : Finset V →₀ ZMod 2).support,
        bd M l ((z : Finset V →₀ ZMod 2) s • a (l + 1) s) =
          imageMap a l ((z : Finset V →₀ ZMod 2) s • chainBd (e s)) := by
      intro s hs
      obtain ⟨h1, h2⟩ := mem_of_mem_support z hs
      rw [map_smul, map_smul, ha.bd_eq l s ((hL s).2 ⟨card_pos.1 (by omega), h1, h2.le⟩) h2,
        chainBd_e, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [imageMap, e, Finsupp.linearCombination_single, one_smul]
    rw [Finset.sum_congr rfl h1, ← map_sum]
    have h2 : ∑ s ∈ (z : Finset V →₀ ZMod 2).support,
        (z : Finset V →₀ ZMod 2) s • chainBd (e s) = chainBd (z : Finset V →₀ ZMod 2) := by
      conv_rhs => rw [← Finsupp.sum_single (z : Finset V →₀ ZMod 2), Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← map_smul, e, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h2, chainBd_eq_setChain_bd, LinearMap.mem_ker.1 z.2.2, map_zero]

theorem coe_faceBoundary_eq (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {d : ℕ} {A : Finset V} (hA : A ∈ K)
    (hc : A.card = d + 1) :
    (faceBoundary (ZMod 2) K d A : Finset V →₀ ZMod 2) = chainBd (e A) := by
  rw [coe_faceBoundary hK hA hc, chainBd_eq_setChain_bd, e, TopComb.SetChain.bd_single_one]

/-- **The intersection form has the properties of intersection forms.** -/
theorem isIntersectionForm_imageForm [Fintype V] (hk : 1 ≤ k) (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    (hL : IsSkeleton K k L) (hf : IsEquivDiagonal (k + k) f) (ha : IsHomologicalEmbedding L k a) :
    IsIntersectionForm K (k + 1) (imageForm K k a) := by
  have hw := isFacePairing_pairValue hL hf ha
  have hsymm : ∀ z z', imageForm K k a z z' = imageForm K k a z' z := by
    intro z z'
    have h1 := isCyc_imageMap hL ha z
    have h2 := isCyc_imageMap hL ha z'
    rw [imageForm_apply, imageForm_apply]
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    change ev _ _ = ev _ _
    rw [← hf.top_eq]
    exact ev_cross_comm rfl hf.equiv h1 h2
  refine ⟨hsymm, fun A hA C hC hAc hCc h => ?_, fun J hJ hJc v hv => ?_⟩
  · rw [imageForm_eq hf, coe_faceBoundary_eq hK hA hAc, coe_faceBoundary_eq hK hC hCc]
    exact hw.eval_disjoint hK hA hC hAc hCc h
  · have hc : (J.erase v).card = 2 * (k + 1) := by rw [card_erase_of_mem hv]; omega
    obtain ⟨b, hb⟩ : (J.erase v).Nonempty := card_pos.1 (by omega)
    have hJ' : insert v (J.erase v) = J := insert_erase hv
    rw [sum_splittings hc hb,
      ← hw.eval_splittings hk hK (notMem_erase v J) (by rwa [hJ']) hc hb]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 (mem_filter.1 hA).1
    have h1 : insert v A ∈ K := hK J hJ _ (insert_subset hv (hA1.trans (erase_subset _ _)))
    have h2 : insert v (J.erase v \ A) ∈ K :=
      hK J hJ _ (insert_subset hv (sdiff_subset.trans (erase_subset _ _)))
    have h3 : (insert v A).card = k + 1 + 1 := by
      rw [card_insert_of_notMem fun h => notMem_erase v J (hA1 h), hA2]
    have h4 : (insert v (J.erase v \ A)).card = k + 1 + 1 := by
      rw [card_insert_of_notMem fun h => notMem_erase v J (mem_sdiff.1 h).1,
        card_sdiff_of_subset hA1]
      omega
    change imageForm K k a _ _ = _
    rw [imageForm_eq hf, coe_faceBoundary_eq hK h1 h3, coe_faceBoundary_eq hK h2 h4]

/-- **The rank of the intersection form on cycles** is at most the dimension of `H_k(M; ℤ/2)`. -/
theorem finrank_range_imageForm_le [Fintype V] (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    (hL : IsSkeleton K k L) (ha : IsHomologicalEmbedding L k a)
    (h : ∃ φ : EquivariantDiagonal.Cochain (M × M) (k + k), IsDiagonalCocycle φ)
    [Module.Finite (ZMod 2) (H M k)] :
    Module.finrank (ZMod 2) (LinearMap.range (imageForm K k a)) ≤
      Module.finrank (ZMod 2) (H M k) := by
  let β := cycleSpaceBasis (F := ZMod 2) hK (k + 1)
  choose c hc using fun i => (isCyc_imageMap hL ha (β i)).exists_isCls
  let l : cycleSpace (ZMod 2) K (k + 1) →ₗ[ZMod 2] H M k := β.constr (ZMod 2) c
  let g : H M k →ₗ[ZMod 2] Module.Dual (ZMod 2) (cycleSpace (ZMod 2) K (k + 1)) :=
    (intersectionForm M k).compl₂ l
  have h1 : imageForm K k a = g ∘ₗ l := by
    refine β.ext fun i => β.ext fun j => ?_
    change _ = intersectionForm M k (l (β i)) (l (β j))
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis, intersectionForm_eq h (hc i) (hc j)]
    rfl
  rw [h1, LinearMap.range_comp]
  exact (Submodule.finrank_map_le g _).trans (Submodule.finrank_le _)

end Order

/-- **Robustly conic complexes in manifolds.** Let `k ≥ 1`, and let `K` be a robustly
`(k+1)`-conic complex whose `k`-skeleton has a homological `ℤ/2`-embedding in a manifold `M` of
dimension `2k` with finite `H_k(M; ℤ/2)`.  Then
`β_k(M) ≥ a_{k+1} f_k(K) - b_{k+1} f_{k-1}(K)`. -/
theorem conic_embedding_bound (hk : 1 ≤ k) [Fintype V] [DecidableEq V] {K : Set (Finset V)}
    (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) (hc : RobustlyConic K (k + 1))
    {L : PreAbstractSimplicialComplex V} (hL : IsSkeleton K k L) [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M] [Module.Finite (ZMod 2) (H M k)]
    {a : ∀ q, Finset V → InvolutionDegree.Chain M q} (ha : IsHomologicalEmbedding L k a) :
    coeffA (k + 1) * (faceCount K (k + 1) : ℝ) - coeffB (k + 1) * (faceCount K k : ℝ) ≤
      Module.finrank (ZMod 2) (H M k) := by
  have o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain rfl : ‹DecidableEq V› = o.toDecidableEq := Subsingleton.elim _ _
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * k))) = k + k := by simp; omega
  obtain ⟨f, hf⟩ := VanKampen.exists_isEquivDiagonal (M := M) (EuclideanSpace ℝ (Fin (2 * k))) hE
    (by omega)
  have h1 := EquivariantDiagonal.exists_isDiagonalCocycle (M := M)
    (E := EuclideanSpace ℝ (Fin (2 * k))) hE (by omega)
  refine (rank_conicForm_self hK hc (by omega) le_rfl _
    (isIntersectionForm_imageForm hk hK hL hf ha)).trans ?_
  exact_mod_cast finrank_range_imageForm_le hK hL ha h1

/-- **Robustly conic complexes in manifolds, with unspecified constants.** For every `k ≥ 1` there
are constants `a > 0` and `b ≤ 3` such that `β_k(M) ≥ a f_k(K) - b f_{k-1}(K)` for every robustly
`(k+1)`-conic complex `K` whose `k`-skeleton has a homological `ℤ/2`-embedding in a manifold `M` of
dimension `2k` with finite `H_k(M; ℤ/2)`. -/
theorem exists_conic_embedding_bound (hk : 1 ≤ k) : ∃ a b : ℝ, 0 < a ∧ b ≤ 3 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Set (Finset V)), (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) →
      RobustlyConic K (k + 1) → ∀ L : PreAbstractSimplicialComplex V, IsSkeleton K k L →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) M] [Module.Finite (ZMod 2) (H M k)]
        (c : ∀ q, Finset V → InvolutionDegree.Chain M q), IsHomologicalEmbedding L k c →
        a * (faceCount K (k + 1) : ℝ) - b * (faceCount K k : ℝ) ≤
          Module.finrank (ZMod 2) (H M k) :=
  ⟨coeffA (k + 1), coeffB (k + 1), coeffA_pos _ k.succ_pos, (coeffB_bounds _ k.succ_pos).2,
    fun _ _ _ _ hK hc _ hL _ _ _ _ _ _ ha => conic_embedding_bound hk hK hc hL ha⟩

end TopComb.Heawood
