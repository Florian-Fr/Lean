module

public import Mathlib.Topology.Instances.Real.Lemmas
import TopComb.SparseKomiya.Cover
import TopComb.Subdivisions.Representation

/-!
# A sparse colorful covering theorem for products of simplices

The points of the product of simplices `Δ_J ^ R` are the matrices `x : R → J → ℝ` whose rows `x t`
lie in the standard simplex on the finite set `J`. Its nonempty faces correspond to the families
`S : R → Finset J` of nonempty sets: the face of `S` consists of the points `x` with `x t j = 0` for
`j ∉ S t`.

* `exists_injective_balanced`: let `A i S` be sets of matrices, for `n > |R| (|J| - 1)` colors `i`
  and `S : R → Finset J`, all of them closed or all of them open. If for any `n - |R| (|J| - 1)`
  colors every point `x` of the product lies in a set `A i S` with one of these colors and with
  nonempty sets `S t ⊆ {j | 0 < x t j}`, then there are `|R| (|J| - 1) + 1` distinct colors
  `π a`, families `S a`, and a common point `x` of the sets `A (π a) (S a)`, such that the center of
  the product is a convex combination of the barycenters of the faces of the families `S a`.

This is the sparse colorful Komiya theorem `IsWeaklyKomiyaCover.exists_injective_mem_convexHull` for
the polytope `Δ_J ^ R`, in the form used in Section 5 of D. McGinnis and S. Zerbib, *A sparse
colorful polytopal KKM theorem*, arXiv:2112.14421.
-/

public section

noncomputable section

open Set TopComb.Polytope TopComb.Subdivisions

namespace TopComb.SparseKomiya

variable {R J : Type*} [Fintype R] [Fintype J]

/-- **The product of simplices** `Δ_J ^ R`: the matrices with nonnegative entries and row sums `1`.
The row `x t` can be read as a division of the unit interval into consecutive pieces of lengths
`x t j`. -/
@[expose] def IsDivision (x : R → J → ℝ) : Prop := ∀ t, (∀ j, 0 ≤ x t j) ∧ ∑ j, x t j = 1

/-- The product of simplices in the Euclidean space of matrices. -/
private def prodSimplex (R J : Type*) [Fintype J] : Set (EuclideanSpace ℝ (R × J)) :=
  {X | IsDivision fun t j => X (t, j)}

/-- The face of a family `S : R → Finset J`. -/
private def familyFace (S : R → Finset J) : Set (EuclideanSpace ℝ (R × J)) :=
  {X | X ∈ prodSimplex R J ∧ ∀ t, ∀ j ∉ S t, X (t, j) = 0}

open scoped Classical in
/-- The barycenter of the face of a family `S`. -/
private def familyCenter (S : R → Finset J) : EuclideanSpace ℝ (R × J) :=
  WithLp.toLp 2 fun q => if q.2 ∈ S q.1 then 1 / ((S q.1).card : ℝ) else 0

omit [Fintype R] [Fintype J] in
open scoped Classical in
private theorem familyCenter_apply (S : R → Finset J) (t : R) (j : J) :
    familyCenter S (t, j) = if j ∈ S t then 1 / ((S t).card : ℝ) else 0 := rfl

omit [Fintype R] in
private theorem familyCenter_mem {S : R → Finset J} (hS : ∀ t, (S t).Nonempty) :
    familyCenter S ∈ familyFace S := by
  classical
  refine ⟨fun t => ⟨fun j => ?_, ?_⟩, fun t j hj => ?_⟩
  · simp only [familyCenter_apply]
    split_ifs <;> positivity
  · simp only [familyCenter_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast (hS t).card_pos.ne')
  · rw [familyCenter_apply, ite_eq_right hj]

omit [Fintype R] in
private theorem convexHull_range_single [DecidableEq J] :
    convexHull ℝ (range fun j : J => (Pi.single j 1 : J → ℝ)) =
      {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} := by
  ext x
  rw [mem_convexHull_range_iff]
  have h : ∀ w : J → ℝ, ∑ j, w j • (Pi.single j 1 : J → ℝ) = w := fun w => by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  constructor
  · rintro ⟨w, hw⟩
    rw [← hw.sum_smul, h]
    exact ⟨hw.nonneg, hw.sum_eq⟩
  · exact fun hx => ⟨x, hx.1, hx.2, h x⟩

private theorem isPolytope_prodSimplex : Convex.IsPolytope (prodSimplex R J) := by
  classical
  let Φ : (R → J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (R × J) :=
    { toFun := fun x => WithLp.toLp 2 fun q => x q.1 q.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin : (univ.pi fun _ : R => range fun j : J => (Pi.single j 1 : J → ℝ)).Finite :=
    Finite.pi fun _ => finite_range _
  refine ⟨(hfin.image Φ).toFinset, ?_⟩
  rw [Finite.coe_toFinset, ← LinearMap.image_convexHull, convexHull_pi]
  simp only [convexHull_range_single]
  ext X
  constructor
  · rintro ⟨x, hx, rfl⟩ t
    exact hx t (mem_univ t)
  · intro hX
    exact ⟨fun t j => X (t, j), fun t _ => hX t, rfl⟩

/-- The product of simplices has dimension at most `|R| (|J| - 1)`. -/
private theorem affineDim_prodSimplex_lt [Nonempty J] :
    Convex.affineDim (prodSimplex R J) < Fintype.card R * (Fintype.card J - 1) + 1 := by
  classical
  let L : EuclideanSpace ℝ (R × J) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun X t => ∑ j, X (t, j)
      map_add' := fun X Y => by funext t; simp [Finset.sum_add_distrib]
      map_smul' := fun a X => by funext t; simp [Finset.mul_sum] }
  have hL : Function.Surjective L := fun z => by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    refine ⟨WithLp.toLp 2 fun q => if q.2 = j₀ then z q.1 else 0, ?_⟩
    funext t
    simp [L]
  have hsub : vectorSpan ℝ (prodSimplex R J) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    change L (X - Y) = 0
    rw [map_sub, sub_eq_zero]
    funext t
    exact (hX t).2.trans (hY t).2.symm
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hL, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_euclideanSpace, Fintype.card_prod] at hrk
  rw [Convex.affineDim_def, Nat.lt_succ_iff, Nat.mul_sub_one]
  exact (Submodule.finrank_mono hsub).trans (by omega)

/-- The face of a family is a face, exposed by the sum of the coordinates in the family. -/
private theorem isFace_familyFace (S : R → Finset J) :
    Convex.IsFace (prodSimplex R J) (familyFace S) := by
  classical
  rw [Convex.isFace_iff]
  rintro ⟨Z, hZ⟩
  let l : EuclideanSpace ℝ (R × J) →L[ℝ] ℝ := ∑ t, ∑ j ∈ S t, EuclideanSpace.proj (t, j)
  have hl : ∀ X, l X = ∑ t, ∑ j ∈ S t, X (t, j) := fun X => by simp [l]
  have hrow : ∀ X ∈ prodSimplex R J, ∀ t, ∑ j ∈ S t, X (t, j) + ∑ j ∈ (S t)ᶜ, X (t, j) = 1 :=
    fun X hX t => (Finset.sum_add_sum_compl _ _).trans (hX t).2
  have hle : ∀ X ∈ prodSimplex R J, ∀ t, ∑ j ∈ S t, X (t, j) ≤ 1 := fun X hX t => by
    have := Finset.sum_nonneg fun j (_ : j ∈ (S t)ᶜ) => (hX t).1 j
    linarith [hrow X hX t]
  have hface : ∀ X ∈ familyFace S, l X = Fintype.card R := fun X hX => by
    rw [hl, Finset.sum_congr rfl fun t _ => (Finset.sum_subset (Finset.subset_univ (S t))
      fun j _ hj => hX.2 t j hj).trans (hX.1 t).2]
    simp
  refine ⟨l, Subset.antisymm (fun X hX => ⟨hX.1, fun Y hY => ?_⟩) ?_⟩
  · rw [hface X hX, hl]
    exact (Finset.sum_le_sum fun t _ => hle Y hY t).trans (by simp)
  · rintro X ⟨hX, hmax⟩
    refine ⟨hX, fun t j hj => ?_⟩
    have h1 : ∑ t : R, (1 : ℝ) ≤ ∑ t, ∑ j ∈ S t, X (t, j) := by
      rw [← hl]
      simpa [hface Z hZ] using hmax Z hZ.1
    have h2 := (Finset.sum_eq_sum_iff_of_le fun t _ => hle X hX t).1
      (le_antisymm (Finset.sum_le_sum fun t _ => hle X hX t) h1) t (Finset.mem_univ t)
    have h3 : ∑ j ∈ (S t)ᶜ, X (t, j) = 0 := by linarith [hrow X hX t]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hX t).1 j).1 h3 j (Finset.mem_compl.2 hj)

/-- A face that contains a point `X` with positive coordinates in the family `S` contains the face
of `S`. -/
private theorem familyFace_subset {σ : Set (EuclideanSpace ℝ (R × J))}
    (hσ : Convex.IsFace (prodSimplex R J) σ) {X : EuclideanSpace ℝ (R × J)} (hX : X ∈ σ)
    {S : R → Finset J} (hS : ∀ t, ∀ j ∈ S t, 0 < X (t, j)) : familyFace S ⊆ σ := by
  classical
  intro Z hZ
  obtain ⟨l, hl⟩ := Convex.isFace_iff.1 hσ ⟨X, hX⟩
  rw [hl] at hX ⊢
  refine ⟨hZ.1, fun Y hY => (hX.2 Y hY).trans ?_⟩
  -- the segment from `Z` to `X` can be prolonged inside the product
  obtain ⟨ε, hε, h0⟩ : ∃ ε : ℝ, (∀ q, 0 < X q → ε < X q) ∧ 0 < ε := by
    refine Filter.Eventually.exists (f := nhdsWithin (0 : ℝ) (Ioi 0)) (.and ?_ ?_)
    · refine Filter.eventually_all.2 fun q => ?_
      by_cases hq : 0 < X q
      · exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds
          ((continuous_id.tendsto (0 : ℝ)).eventually (gt_mem_nhds hq))).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h hq
    · exact self_mem_nhdsWithin
  have hP : X + ε • (X - Z) ∈ prodSimplex R J := fun t => by
    refine ⟨fun j => ?_, ?_⟩
    · have hZ1 : Z (t, j) ≤ 1 := by
        rw [← (hZ.1 t).2]
        exact Finset.single_le_sum (fun j _ => (hZ.1 t).1 j) (Finset.mem_univ j)
      have hXj := (hX.1 t).1 j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      by_cases hj : 0 < X (t, j)
      · have := hε _ hj
        nlinarith [mul_le_mul_of_nonneg_left hZ1 h0.le, mul_nonneg h0.le hXj]
      · rw [hZ.2 t j fun h => hj (hS t j h)]
        nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, (hX.1 t).2,
        (hZ.1 t).2]
      ring
  have h1 := hX.2 _ hP
  rw [map_add, map_smul, map_sub, smul_eq_mul] at h1
  by_contra hlt
  nlinarith [mul_pos h0 (sub_pos.2 (not_le.1 hlt))]

open scoped Classical in
/-- The family of the coordinates that are positive at some point of a set. -/
private def support (σ : Set (EuclideanSpace ℝ (R × J))) (t : R) : Finset J :=
  Finset.univ.filter fun j => ∃ Y ∈ σ, 0 < Y (t, j)

omit [Fintype R] in
private theorem support_familyFace {S : R → Finset J} (hS : ∀ t, (S t).Nonempty) :
    support (familyFace S) = S := by
  classical
  funext t
  ext j
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨Y, hY, hpos⟩
    by_contra hj
    exact hpos.ne' (hY.2 t j hj)
  · intro hj
    refine ⟨_, familyCenter_mem hS, ?_⟩
    rw [familyCenter_apply, ite_eq_left hj]
    have : 0 < (S t).card := (hS t).card_pos
    positivity

open scoped Classical in
/-- **A sparse colorful covering theorem for products of simplices** (Theorem 1.5 of
arXiv:2112.14421 for the polytope `Δ_J ^ R`, as used in Section 5 there). Let `n > |R| (|J| - 1)`
be the number of colors, and let the sets `A i S`, for the colors `i` and `S : R → Finset J`, be all
closed or all open. Suppose that for every set `I` of `n - |R| (|J| - 1)` colors every point `x` of
the product of simplices lies in a set `A i S` with `i ∈ I` such that `S t` is nonempty and
`0 < x t j` for `j ∈ S t`. Then there are `|R| (|J| - 1) + 1` distinct colors `π a`, families `S a`
of nonempty sets, a point `x` of the product in all sets `A (π a) (S a)`, and weights `μ a ≥ 0` such
that the sum of `μ a • b (S a)` is the center of the product, where `b (S a)` has the coordinates
`1 / |S a t|` for `j ∈ S a t` and `0` for `j ∉ S a t`. -/
theorem exists_injective_balanced {ι : Type*} [Fintype ι] [Nonempty J]
    (hn : Fintype.card R * (Fintype.card J - 1) < Fintype.card ι)
    {A : ι → (R → Finset J) → Set (R → J → ℝ)}
    (hA : (∀ i S, IsClosed (A i S)) ∨ ∀ i S, IsOpen (A i S))
    (hcov : ∀ I : Finset ι, I.card = Fintype.card ι - Fintype.card R * (Fintype.card J - 1) →
      ∀ x : R → J → ℝ, IsDivision x →
        ∃ i ∈ I, ∃ S, x ∈ A i S ∧ ∀ t, (S t).Nonempty ∧ ∀ j ∈ S t, 0 < x t j) :
    ∃ (π : Fin (Fintype.card R * (Fintype.card J - 1) + 1) → ι)
      (S : Fin (Fintype.card R * (Fintype.card J - 1) + 1) → R → Finset J)
      (x : R → J → ℝ) (μ : Fin (Fintype.card R * (Fintype.card J - 1) + 1) → ℝ),
      Function.Injective π ∧ (∀ a t, (S a t).Nonempty) ∧ IsDivision x ∧
        (∀ a, x ∈ A (π a) (S a)) ∧ (∀ a, 0 ≤ μ a) ∧
          ∀ t j, ∑ a with j ∈ S a t, μ a / (S a t).card = 1 / Fintype.card J := by
  have hmat : Continuous fun (X : EuclideanSpace ℝ (R × J)) t j => X (t, j) :=
    continuous_pi fun t => continuous_pi fun j =>
      (continuous_apply (t, j)).comp (PiLp.continuous_ofLp 2 _)
  -- the sets and the points, indexed by the faces
  let c : NonemptyFace (prodSimplex R J) → Prop := fun σ =>
    familyCenter (support σ.1) ∈ σ.1 ∧ ∀ t, (support σ.1 t).Nonempty
  let B : ι → NonemptyFace (prodSimplex R J) → Set (EuclideanSpace ℝ (R × J)) := fun i σ =>
    {X | (fun t j => X (t, j)) ∈ A i (support σ.1) ∧ c σ}
  let y : ι → NonemptyFace (prodSimplex R J) → EuclideanSpace ℝ (R × J) := fun _ σ =>
    if c σ then familyCenter (support σ.1) else σ.2.2.some
  have hy : ∀ i σ, y i σ ∈ σ.1 := fun i σ => by
    by_cases h : c σ
    · simpa only [y, h, ite_true] using h.1
    · simpa only [y, h, ite_false] using σ.2.2.some_mem
  have hB : IsWeaklyKomiyaCover (Fintype.card R * (Fintype.card J - 1) + 1) (prodSimplex R J) B :=
      fun I hI σ X hXσ => by
    obtain ⟨i, hi, S, hXS, hS⟩ := hcov I (by omega) _ (σ.subset hXσ)
    have hS' := fun t => (hS t).1
    refine mem_iUnion₂.2 ⟨⟨familyFace S, isFace_familyFace S, _, familyCenter_mem hS'⟩,
      familyFace_subset σ.2.1 hXσ fun t => (hS t).2, mem_iUnion₂.2 ⟨i, hi, ?_⟩⟩
    simp only [B, c, support_familyFace hS']
    exact ⟨hXS, familyCenter_mem hS', hS'⟩
  have hp := (familyCenter_mem (S := fun _ : R => (Finset.univ : Finset J))
    fun _ => Finset.univ_nonempty).1
  obtain ⟨π, τ, hπ, hconv, X, hX, hXB⟩ :
      ∃ (π : Fin (Fintype.card R * (Fintype.card J - 1) + 1) → ι)
        (τ : Fin (Fintype.card R * (Fintype.card J - 1) + 1) → NonemptyFace (prodSimplex R J)),
        Function.Injective π ∧ familyCenter (fun _ => Finset.univ) ∈
          convexHull ℝ (range fun a => y (π a) (τ a)) ∧
            ∃ X ∈ prodSimplex R J, ∀ a, X ∈ B (π a) (τ a) := by
    rcases hA with hA | hA
    · exact hB.exists_injective_mem_convexHull hn isPolytope_prodSimplex affineDim_prodSimplex_lt
        (fun i σ => ((hA i _).preimage hmat).inter isClosed_const) hy hp
    · exact hB.exists_injective_mem_convexHull_of_isOpen hn isPolytope_prodSimplex
        affineDim_prodSimplex_lt (fun i σ => (((hA i _).preimage hmat).inter
          isOpen_const).preimage continuous_subtype_val) hy hp
  obtain ⟨μ, hμ⟩ := mem_convexHull_range_iff.1 hconv
  refine ⟨π, fun a => support (τ a).1, fun t j => X (t, j), μ, hπ, fun a => (hXB a).2.2, hX,
    fun a => (hXB a).1, hμ.nonneg, fun t j => ?_⟩
  have h := congrArg (fun Z : EuclideanSpace ℝ (R × J) => Z (t, j)) hμ.sum_smul
  have hya : ∀ a, y (π a) (τ a) = familyCenter (support (τ a).1) := fun a => by
    simp only [y, (hXB a).2, ite_true]
  simp only [hya, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, familyCenter_apply,
    smul_eq_mul, Finset.mem_univ, ite_true, Finset.card_univ] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

end TopComb.SparseKomiya
