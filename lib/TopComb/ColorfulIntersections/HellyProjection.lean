module

public import TopComb.ColorfulIntersections.Defs
public import TopComb.Leray.TopologicalHelly
public import PaperLib.Geometry.Convex.Tverberg

/-!
# Colorful intersections, the colorful Helly theorem and projections

Two consequences of the colorful Helly theorem for `m ≤ d + 1` families of convex sets in `ℝ^d` with
the colorful intersection property, from Remark 1.2 of arXiv:2403.14909 (M. G. Dobbins,
A. F. Holmsen, D. Lee, *Colorful intersections and Tverberg partitions*). They hold for every number
`k` of parts.

* `ColorfulIntersectionProperty.exists_transversal_of_projection`: a projection to `ℝ^(m - 1)` and
  the colorful Helly theorem give a flat of dimension `d - m + 1` that meets all members of one of
  the families.
* `ColorfulIntersectionProperty.exists_hasTverbergPartition_of_projection`: if the families have
  `n > (d - m + 2) (k - 1)` members, Tverberg's theorem in this flat gives a Tverberg partition of
  one of the families into `k` parts.
* `ColorfulIntersectionProperty.exists_hasTverbergPartition_of_card_eq_finrank`: the case `m = d`,
  where the flat is a line and the condition is `n > 2 (k - 1)`.
-/

@[expose] public section

open Function Set Module

namespace TopComb.ColorfulIntersections

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- If a flat of dimension `s` meets all members of a family of more than `(s + 1) (k - 1)` sets,
the family has a Tverberg partition into `k` parts, by Tverberg's theorem in the flat. -/
theorem hasTverbergPartition_of_transversal {ι : Type*} [Fintype ι] {C : ι → Set E} {k : ℕ}
    (hk : 1 ≤ k) {A : AffineSubspace ℝ E} (hA : ∀ v, ((A : Set E) ∩ C v).Nonempty)
    (hcard : (k - 1) * (finrank ℝ A.direction + 1) < Fintype.card ι) :
    HasTverbergPartition C k := by
  choose x hxA hxC using hA
  obtain ⟨v₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (Nat.zero_le _ |>.trans_lt hcard)
  let u (v : ι) : A.direction := ⟨x v -ᵥ x v₀, AffineSubspace.vsub_mem_direction (hxA v) (hxA v₀)⟩
  obtain ⟨P, hdisj, -, hU, hP⟩ := Convex.tverberg_partition hk hcard u
  have hmem (v : ι) : ∃ j, v ∈ P j := mem_iUnion.1 (hU ▸ mem_univ v)
  choose φ hφ using hmem
  have hpart : HasTverbergPartition (fun v => {u v}) k := by
    refine hasTverbergPartition_of_nonempty φ (hP.mono (iInter_mono fun j => convexHull_mono ?_))
    rintro _ ⟨v, hv, rfl⟩
    refine mem_iUnion₂.2 ⟨v, ?_, rfl⟩
    by_contra h
    exact Set.disjoint_left.1 (hdisj h) (hφ v) hv
  let f : A.direction →ᵃ[ℝ] E :=
    A.direction.subtype.toAffineMap + AffineMap.const ℝ A.direction (x v₀)
  refine (hpart.image f).mono fun v => ?_
  rw [image_singleton, singleton_subset_iff]
  simpa [f, u] using hxC v

variable {k m n : ℕ} {C : Fin m → Fin n → Set E}

/-- If `1 ≤ m ≤ d + 1` families of `n` convex sets in a real vector space of dimension `d` have the
colorful intersection property, there is a flat of dimension `d - m + 1` that meets all members of
one of the families: the colorful Helly theorem for a projection to `ℝ^(m - 1)`
(Remark 1.2 of arXiv:2403.14909). -/
theorem ColorfulIntersectionProperty.exists_transversal_of_projection
    (hC : ColorfulIntersectionProperty C) (hconv : ∀ i v, Convex ℝ (C i v)) (hm : 1 ≤ m)
    (hmd : m ≤ finrank ℝ E + 1) :
    ∃ i, ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction = finrank ℝ E + 1 - m ∧
      ∀ v, ((A : Set E) ∩ C i v).Nonempty := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  let f : E →ₗ[ℝ] (Fin l → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Fin.castLE (Nat.le_of_succ_le_succ hmd)) ∘ₗ
      (finBasis ℝ E).equivFun.toLinearMap
  have hf : Surjective f := by
    refine Surjective.comp (g := LinearMap.funLeft ℝ ℝ (Fin.castLE (Nat.le_of_succ_le_succ hmd)))
      ?_ (finBasis ℝ E).equivFun.surjective
    exact LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective _)
  obtain ⟨i, q, hq⟩ := Leray.colorful_helly_of_convex (E := Fin l → ℝ) (κ := Fin (l + 1))
    (ι := fun _ => Fin n) (by simp) (F := fun i v => f '' C i v)
    (fun i v => (hconv i v).linear_image f) (hC.image f)
  obtain ⟨x, hx⟩ := hf q
  refine ⟨i, AffineSubspace.mk' x (LinearMap.ker f), ?_, fun v => ?_⟩
  · have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hf, finrank_top, finrank_fin_fun] at h
    rw [AffineSubspace.direction_mk']
    omega
  · obtain ⟨y, hy, hyq⟩ := mem_iInter.1 hq v
    refine ⟨y, ?_, hy⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hyq, hx,
      sub_self]

/-- **Tverberg partitions by projection** (Remark 1.2 of arXiv:2403.14909). For `1 ≤ m ≤ d + 1`
families of `n > (d - m + 2) (k - 1)` convex sets in a real vector space of dimension `d` with the
colorful intersection property, one of the families has a Tverberg partition into `k` parts, for
every `k ≥ 1`. -/
theorem ColorfulIntersectionProperty.exists_hasTverbergPartition_of_projection
    (hC : ColorfulIntersectionProperty C) (hconv : ∀ i v, Convex ℝ (C i v)) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hmd : m ≤ finrank ℝ E + 1) (hn : (finrank ℝ E + 2 - m) * (k - 1) < n) :
    ∃ i, HasTverbergPartition (C i) k := by
  obtain ⟨i, A, hA, hAC⟩ := hC.exists_transversal_of_projection hconv hm hmd
  refine ⟨i, hasTverbergPartition_of_transversal hk hAC ?_⟩
  rw [hA, Fintype.card_fin, mul_comm]
  rwa [show finrank ℝ E + 1 - m + 1 = finrank ℝ E + 2 - m by omega]

/-- The theorem of Dobbins, Holmsen and Lee for `m = d` families and all `k ≥ 1`
(Remark 1.2 of arXiv:2403.14909): if `d ≥ 1` families of `n > 2 (k - 1)` convex sets in a real
vector space of dimension `d` have the colorful intersection property, one of them has a Tverberg
partition into `k` parts. -/
theorem ColorfulIntersectionProperty.exists_hasTverbergPartition_of_card_eq_finrank
    (hC : ColorfulIntersectionProperty C) (hconv : ∀ i v, Convex ℝ (C i v)) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hE : finrank ℝ E = m) (hn : 2 * (k - 1) < n) :
    ∃ i, HasTverbergPartition (C i) k :=
  hC.exists_hasTverbergPartition_of_projection hconv hk hm (by omega)
    (by rwa [show finrank ℝ E + 2 - m = 2 by omega])

end TopComb.ColorfulIntersections
