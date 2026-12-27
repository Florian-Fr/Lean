module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Sign
public import TopComb.Arrangement.FaceCounts.SimpleArrangements

/-!
# Perturbation of arrangements into simple ones

Let `f i` be finitely many affine forms on a vector space of dimension `d` over an ordered field. If
the forms `g i` are in general position and close to the forms `f i`, then the arrangement of the
`g i` has at least as many faces of each dimension as the arrangement of the `f i`. More precisely,
a face `F` with the set `Z` of hyperplanes that contain it is assigned a face `G` of the perturbed
arrangement as follows: the hyperplanes that contain `G` form a subset `B` of `Z` whose intersection
is that of `Z`, and `G` lies on the same sides as `F` of the hyperplanes that are not in `Z`. The
face `F` can be recovered from `G`.

The families in general position are dense: for a family `h` in general position, `f i + t • h i` is
in general position for all small `t ≠ 0`.

## Main definitions

* `AffineArrangement.IsFaceLift f σ τ`: the relation between the sign vectors `σ` of `F` and `τ` of
  `G`.

## Main results

* `AffineArrangement.eventually_exists_isFaceLift`: **every face has a lift of the same dimension**
  in all simple arrangements that are sufficiently close.
* `AffineArrangement.IsFaceLift.eq`: a face is determined by each of its lifts.
* `AffineArrangement.eventually_isGeneralPosition`: small multiples of a family in general position
  move every family into general position.
* `AffineArrangement.exists_simple_perturbation`: both statements for a pencil of families.
* `AffineArrangement.ncard_faces_dim_le`, `AffineArrangement.ncard_faces_le`: **simple arrangements
  have the largest number of faces of every dimension**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.1.
-/

@[expose] public section

open Module Filter Topology

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {f : ι → V →ᵃ[K] K} {E : AffineSubspace K V} {x : V}

/-- A point of an affine subspace `E` that is contained in none of the hyperplanes can be moved in
`E` to a point outside of all hyperplanes, such that the signs that are not zero do not change. -/
theorem exists_mem_forall_ne_zero [IsStrictOrderedRing K] (hx : x ∈ E) (s : Finset ι)
    (h : ∀ i ∈ s, ¬E ≤ hyperplane (f i)) :
    ∃ y ∈ E, ∀ i ∈ s, f i y ≠ 0 ∧ (f i x ≠ 0 → SignType.sign (f i y) = SignType.sign (f i x)) := by
  classical
  have key : ∀ s₁ : Finset ι, (∀ i ∈ s₁, ¬E ≤ hyperplane (f i)) →
      ∃ y ∈ E, (∀ i ∈ s.filter (fun i => f i x ≠ 0) ∪ s₁, f i y ≠ 0) ∧
        ∀ i ∈ s.filter (fun i => f i x ≠ 0), SignType.sign (f i y) = SignType.sign (f i x) := by
    intro s₁
    induction s₁ using Finset.induction_on with
    | empty => exact fun _ => ⟨x, hx, by simp, fun _ _ => rfl⟩
    | insert i s₁ hi ih =>
      intro h
      obtain ⟨y, hy, h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      have h3 : signsOn f (s.filter (fun i => f i x ≠ 0) ∪ s₁) y ∈
          regionsOn f E (s.filter (fun i => f i x ≠ 0) ∪ s₁) := ⟨y, hy, h1, rfl⟩
      rw [← union_sideRegions (h i (Finset.mem_insert_self i s₁))] at h3
      obtain ⟨z, hz, h4, h5, h6⟩ : ∃ z ∈ E, (∀ j ∈ s.filter (fun i => f i x ≠ 0) ∪ s₁, f j z ≠ 0) ∧
          signsOn f (s.filter (fun i => f i x ≠ 0) ∪ s₁) z =
            signsOn f (s.filter (fun i => f i x ≠ 0) ∪ s₁) y ∧ f i z ≠ 0 := by
        rcases h3 with ⟨z, hz, h4, h5, h6⟩ | ⟨z, hz, h4, h5, h6⟩ <;>
          refine ⟨z, hz, h4, h5, fun h0 => ?_⟩ <;> simp [h0] at h6
      refine ⟨z, hz, fun j hj => ?_, fun j hj => ?_⟩
      · rw [Finset.union_insert] at hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [h6, h4 j hj]
      · rw [← h2 j hj]
        exact signsOn_eq_iff.1 h5 j (Finset.mem_union_left _ hj)
  obtain ⟨y, hy, h1, h2⟩ := key s h
  exact ⟨y, hy, fun i hi => ⟨h1 i (Finset.mem_union_right _ hi), fun h0 =>
    h2 i (Finset.mem_filter.2 ⟨hi, h0⟩)⟩⟩

/-! ### Lifts of faces -/

/-- The sign vector `τ` belongs to a face that arises from the face `σ` of the arrangement `f` by a
perturbation: it has the same signs where `σ` is not zero, and the hyperplanes at which `τ` is zero
intersect in the affine span of `σ`. -/
structure IsFaceLift [Fintype ι] (f : ι → V →ᵃ[K] K) (σ τ : ι → SignType) : Prop where
  eq_of_ne_zero : ∀ i, σ i ≠ 0 → τ i = σ i
  faceSpan_eq : faceSpan f τ = faceSpan f σ

variable [Fintype ι] {σ σ' τ : ι → SignType}

/-- A sign of a face is zero if and only if the hyperplane contains the span of the face. -/
theorem faceSpan_le_hyperplane_iff (hσ : σ ∈ faces f) {i : ι} :
    faceSpan f σ ≤ hyperplane (f i) ↔ σ i = 0 := by
  obtain ⟨x, rfl⟩ := hσ
  refine ⟨fun h => signVector_eq_zero_iff.2 (mem_hyperplane.1 (h (faceSet_subset_faceSpan rfl))),
    fun h y hy => mem_hyperplane.2 (mem_faceSpan.1 hy i h)⟩

/-- **A face is determined by each of its lifts.** -/
theorem IsFaceLift.eq (h : IsFaceLift f σ τ) (h' : IsFaceLift f σ' τ) (hσ : σ ∈ faces f)
    (hσ' : σ' ∈ faces f) : σ = σ' := by
  funext i
  have h1 : σ i = 0 ↔ σ' i = 0 := by
    rw [← faceSpan_le_hyperplane_iff hσ, ← faceSpan_le_hyperplane_iff hσ', ← h.faceSpan_eq,
      h'.faceSpan_eq]
  by_cases h0 : σ i = 0
  · rw [h0, h1.1 h0]
  · rw [← h.eq_of_ne_zero i h0, h'.eq_of_ne_zero i fun h2 => h0 (h1.2 h2)]

/-- If every face of `f` has a lift among the faces of `g` with the same dimension, then `g` has at
least as many faces of each dimension as `f`. -/
theorem ncard_faces_dim_le_of_lifts {g : ι → V →ᵃ[K] K}
    (h : ∀ σ ∈ faces f, ∃ τ ∈ faces g, IsFaceLift f σ τ ∧ faceDim g τ = faceDim f σ) (k : ℕ) :
    {σ ∈ faces f | faceDim f σ = k}.ncard ≤ {τ ∈ faces g | faceDim g τ = k}.ncard := by
  choose! F hF h1 h2 using h
  refine Set.ncard_le_ncard_of_injOn F (fun σ hσ => ⟨hF σ hσ.1, (h2 σ hσ.1).trans hσ.2⟩) ?_
    (Set.toFinite _)
  intro σ hσ σ' hσ' he
  exact (h1 σ hσ.1).eq (he ▸ h1 σ' hσ'.1) hσ.1 hσ'.1

/-! ### Close arrangements -/

section Close

variable [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [FiniteDimensional K V]
  {T : Type*} {l : Filter T} {g : T → ι → V →ᵃ[K] K}

omit [Fintype ι] [IsStrictOrderedRing K] [FiniteDimensional K V] in
private theorem eventually_sign_eq {u : T → K} {a : K} (hu : Tendsto u l (𝓝 a)) (ha : a ≠ 0) :
    ∀ᶠ s in l, SignType.sign (u s) = SignType.sign a := by
  have h1 := (continuousAt_sign_of_ne_zero ha).tendsto.comp hu
  rw [nhds_discrete, tendsto_pure] at h1
  exact h1

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
/-- If the matrices `M s` tend to the unit matrix and the vectors `r s` tend to zero, then the
equations `M s * c = - r s` have solutions that tend to zero. -/
private theorem exists_solutions_tendsto_zero [IsTopologicalRing K] [ContinuousInv₀ K]
    [T1Space K] {B : Type*} [Fintype B] [DecidableEq B] {M : T → Matrix B B K} {r : T → B → K}
    (hM : Tendsto M l (𝓝 1)) (hr : Tendsto r l (𝓝 0)) :
    ∃ c : T → B → K, Tendsto c l (𝓝 0) ∧ ∀ᶠ s in l, (M s).mulVec (c s) = -r s := by
  have hdet : Tendsto (fun s => (M s).det) l (𝓝 1) := by
    have h1 : Continuous fun A : Matrix B B K => A.det := continuous_id.matrix_det
    have h2 := (h1.tendsto 1).comp hM
    rwa [Matrix.det_one] at h2
  refine ⟨fun s => -((M s).det)⁻¹ • ((M s).adjugate.mulVec (r s)), ?_, ?_⟩
  · have h1 : Continuous fun p : Matrix B B K × (B → K) => p.1.adjugate.mulVec p.2 :=
      continuous_fst.matrix_adjugate.matrix_mulVec continuous_snd
    have h2 := (h1.tendsto (1, 0)).comp (hM.prodMk_nhds hr)
    have h3 := (hdet.inv₀ one_ne_zero).neg.smul h2
    rw [Matrix.mulVec_zero, smul_zero] at h3
    exact h3
  · filter_upwards [hdet.eventually_ne one_ne_zero] with s h0
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, neg_mul, inv_mul_cancel₀ h0, neg_one_smul]

omit [Fintype ι] [FiniteDimensional K V] in
/-- If the linear parts of the forms `f i`, `i ∈ B`, are linearly independent and vanish at `x`,
then close forms have a common zero close to `x`. -/
private theorem eventually_exists_common_zero [Finite ι]
    (hg : ∀ i x, Tendsto (fun s => g s i x) l (𝓝 (f i x))) {B : Finset ι} [FiniteDimensional K V]
    (hB : LinearIndepOn K (fun i => (f i).linear) (B : Set ι)) (hx : ∀ i ∈ B, f i x = 0) :
    ∀ᶠ s in l, ∃ y, (∀ i ∈ B, g s i y = 0) ∧
      ∀ i, f i x ≠ 0 → SignType.sign (g s i y) = SignType.sign (f i x) := by
  classical
  have hlin : ∀ i v, Tendsto (fun s => (g s i).linear v) l (𝓝 ((f i).linear v)) := fun i v => by
    have h1 := (hg i v).sub (hg i 0)
    simp only [← linear_sub, sub_zero] at h1
    exact h1
  choose v hv using fun j => exists_forall_linear_eq hB (Pi.single j 1)
  let M : T → Matrix B B K := fun s => .of fun i j => (g s i).linear (v j)
  let r : T → B → K := fun s i => g s i x
  have hM : Tendsto M l (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h1 := hlin i (v j)
    rw [hv j i i.2] at h1
    rw [Pi.single_apply] at h1
    rw [Matrix.one_apply]
    simp only [Subtype.ext_iff]
    exact h1
  have hr : Tendsto r l (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h1 := hg i x
    rwa [hx i i.2] at h1
  obtain ⟨c, hc, h0⟩ := exists_solutions_tendsto_zero hM hr
  have hy : ∀ i, Tendsto (fun s => g s i (x + ∑ j, c s j • v j)) l (𝓝 (f i x)) := fun i => by
    have h1 : Tendsto (fun s => g s i x + ∑ j : B, c s j * (g s i).linear (v j)) l
        (𝓝 (f i x + ∑ j : B, 0 * (f i).linear (v j))) :=
      (hg i x).add (tendsto_finsetSum _ fun j _ =>
        ((tendsto_pi_nhds.1 hc) j).mul (hlin i (v j)))
    simp only [zero_mul, Finset.sum_const_zero, add_zero] at h1
    refine h1.congr fun s => ?_
    have h2 := linear_sub (g s i) (x + ∑ j, c s j • v j) x
    rw [add_sub_cancel_left, map_sum] at h2
    simp only [map_smul, smul_eq_mul] at h2
    linear_combination h2
  have h1 : ∀ᶠ s in l, ∀ i, f i x ≠ 0 →
      SignType.sign (g s i (x + ∑ j, c s j • v j)) = SignType.sign (f i x) :=
    eventually_all.2 fun i => by
      by_cases hi : f i x = 0
      · exact Eventually.of_forall fun s h => absurd hi h
      · exact (eventually_sign_eq (hy i) hi).mono fun s h _ => h
  filter_upwards [h0, h1] with s h0 h1
  refine ⟨_, fun i hi => ?_, h1⟩
  have h3 : ∑ j : B, (g s i).linear (v j) * c s j = -g s i x := congrFun h0 ⟨i, hi⟩
  have h4 := linear_sub (g s i) (x + ∑ j, c s j • v j) x
  rw [add_sub_cancel_left, map_sum] at h4
  simp only [map_smul, smul_eq_mul] at h4
  rw [Finset.sum_congr rfl fun j _ => mul_comm _ _, h4] at h3
  linear_combination h3

/-- **Lifting faces to close simple arrangements.** Let the forms `g s i` converge to `f i`, at each
point of the space. If `s` is sufficiently close to the limit and the forms `g s i` are in general
position, then every face of `f` has a lift among the faces of `g s`, and the lift has the same
dimension. -/
theorem eventually_exists_isFaceLift (hg : ∀ i x, Tendsto (fun s => g s i x) l (𝓝 (f i x))) :
    ∀ᶠ s in l, IsGeneralPosition (g s) → ∀ σ ∈ faces f,
      ∃ τ ∈ faces (g s), IsFaceLift f σ τ ∧ faceDim (g s) τ = faceDim f σ := by
  classical
  have key : ∀ σ ∈ faces f, ∀ᶠ s in l, IsGeneralPosition (g s) →
      ∃ τ ∈ faces (g s), IsFaceLift f σ τ ∧ faceDim (g s) τ = faceDim f σ := by
    rintro _ ⟨x, rfl⟩
    -- a basis `B` of the linear parts of the forms that vanish at `x`
    obtain ⟨B', hBZ', -, hspan', hB'⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty K fun i => (f i).linear) (Set.empty_subset {i | f i x = 0})
    obtain ⟨B, rfl⟩ : ∃ B : Finset ι, (B : Set ι) = B' := ⟨B'.toFinset, by simp⟩
    have hBx : ∀ i ∈ B, f i x = 0 := fun i hi => hBZ' hi
    have hxB : x ∈ flat f ⊤ B := mem_flat.2 ⟨AffineSubspace.mem_top K V x, hBx⟩
    have hspan : flat f ⊤ B = faceSpan f (signVector f x) := by
      refine le_antisymm (fun y hy => mem_faceSpan.2 fun i hi => ?_) (flat_anti fun i hi => by
        rw [Finset.mem_filter_univ]
        exact signVector_eq_zero_iff.2 (hBx i hi))
      have h1 : (f i).linear ∈ Submodule.span K ((fun i => (f i).linear) '' (B : Set ι)) :=
        hspan' ⟨i, signVector_eq_zero_iff.1 hi, rfl⟩
      have h2 : Submodule.span K ((fun i => (f i).linear) '' (B : Set ι)) ≤
          LinearMap.ker (Module.Dual.eval K V (y - x)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, linear_sub,
          (mem_flat.1 hy).2 j hj, hBx j hj, sub_zero]
      have h3 := h2 h1
      rw [LinearMap.mem_ker, Module.Dual.eval_apply, linear_sub, signVector_eq_zero_iff.1 hi,
        sub_zero] at h3
      exact h3
    have hdim : faceDim f (signVector f x) + B.card = finrank K V := by
      rw [faceDim, ← hspan]
      exact (linearIndepOn_iff_finrank_direction hxB).1 hB'
    filter_upwards [eventually_exists_common_zero hg hB' hBx] with s hs hgs
    obtain ⟨y, hyB, hy⟩ := hs
    have hyE : y ∈ flat (g s) ⊤ B := mem_flat.2 ⟨AffineSubspace.mem_top K V y, hyB⟩
    obtain ⟨z, hz, hz'⟩ := exists_mem_forall_ne_zero (f := g s) hyE Bᶜ fun i hi =>
      hgs.not_flat_le hyE (Finset.mem_compl.1 hi)
    have h0 : ∀ i, signVector (g s) z i = 0 ↔ i ∈ B := fun i => by
      rw [signVector_eq_zero_iff]
      refine ⟨fun h => ?_, fun h => (mem_flat.1 hz).2 i h⟩
      by_contra hi
      exact (hz' i (Finset.mem_compl.2 hi)).1 h
    have h0' : (Finset.univ.filter fun i => signVector (g s) z i = 0) = B := by
      ext i
      rw [Finset.mem_filter_univ, h0]
    refine ⟨signVector (g s) z, ⟨z, rfl⟩, ⟨fun i hi => ?_, ?_⟩, ?_⟩
    · have hi' : f i x ≠ 0 := fun h => hi (signVector_eq_zero_iff.2 h)
      have hiB : i ∈ Bᶜ := Finset.mem_compl.2 fun h => hi' (hBx i h)
      have h1 := hy i hi'
      have h2 : g s i y ≠ 0 := fun h => by
        rw [h, sign_zero, eq_comm, sign_eq_zero_iff] at h1
        exact hi' h1
      exact ((hz' i hiB).2 h2).trans h1
    · rw [← hspan, faceSpan, h0']
    · have h1 := hgs.faceDim_add_card (σ := signVector (g s) z) ⟨z, rfl⟩
      rw [h0'] at h1
      omega
  have h1 := (finite_faces (f := f)).eventually_all.2 key
  filter_upwards [h1] with s hs hgs σ hσ using hs σ hσ hgs

/-- A simple arrangement that is sufficiently close to the arrangement `f` has at least as many
faces of each dimension as `f`. -/
theorem eventually_ncard_faces_dim_le (hg : ∀ i x, Tendsto (fun s => g s i x) l (𝓝 (f i x))) :
    ∀ᶠ s in l, IsGeneralPosition (g s) → ∀ k,
      {σ ∈ faces f | faceDim f σ = k}.ncard ≤
        {τ ∈ faces (g s) | faceDim (g s) τ = k}.ncard := by
  filter_upwards [eventually_exists_isFaceLift hg] with s hs hgs k
  exact ncard_faces_dim_le_of_lifts (hs hgs) k

omit [Fintype ι] [IsStrictOrderedRing K] in
/-- **Families in general position are dense**: if the forms `h i` are in general position, then the
forms `f i + t • h i` are in general position for all small `t ≠ 0`. -/
theorem eventually_isGeneralPosition [Finite ι] {h : ι → V →ᵃ[K] K} (hh : IsGeneralPosition h)
    (f : ι → V →ᵃ[K] K) : ∀ᶠ t in 𝓝[≠] (0 : K), IsGeneralPosition fun i => f i + t • h i := by
  have h1 := ((finite_setOf_not_isGeneralPosition hh f).image fun s => s⁻¹).sdiff (t := {0})
  have h2 : ((fun s => s⁻¹) '' {s : K | ¬IsGeneralPosition fun i => s • f i + h i} \ {0})ᶜ ∈
      𝓝 (0 : K) := h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with t ht ht0
  have ht0 : t ≠ 0 := ht0
  by_contra hc
  refine ht ⟨⟨t⁻¹, fun h3 => hc ?_, inv_inv t⟩, ht0⟩
  have h4 := (isGeneralPosition_smul_iff (c := fun _ => t) fun _ => ht0).2 h3
  convert h4 using 2 with i
  rw [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]

omit [Fintype ι] [FiniteDimensional K V] in
theorem tendsto_add_smul (f h : ι → V →ᵃ[K] K) (i : ι) (x : V) :
    Tendsto (fun t : K => (f i + t • h i) x) (𝓝 0) (𝓝 (f i x)) := by
  have h1 : Continuous fun t : K => f i x + t * h i x := by fun_prop
  have h2 := h1.tendsto 0
  rw [zero_mul, add_zero] at h2
  exact h2

end Close

variable [IsStrictOrderedRing K] [FiniteDimensional K V]

/-- **Perturbation into a simple arrangement**: for all sufficiently small `t > 0` the forms
`f i + t • h i` are in general position, and every face of `f` has a lift of the same dimension
among their faces. Here `h` is any family in general position. -/
theorem exists_simple_perturbation {h : ι → V →ᵃ[K] K} (hh : IsGeneralPosition h)
    (f : ι → V →ᵃ[K] K) : ∃ δ > (0 : K), ∀ t : K, 0 < t → t < δ →
      IsGeneralPosition (fun i => f i + t • h i) ∧ ∀ σ ∈ faces f,
        ∃ τ ∈ faces (fun i => f i + t • h i), IsFaceLift f σ τ ∧
          faceDim (fun i => f i + t • h i) τ = faceDim f σ := by
  let _ : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  have h1 := eventually_exists_isFaceLift (l := 𝓝[>] (0 : K)) (g := fun t i => f i + t • h i)
    fun i x => (tendsto_add_smul f h i x).mono_left nhdsWithin_le_nhds
  have h2 := (eventually_isGeneralPosition hh f).filter_mono
    (nhdsWithin_mono (0 : K) (s := Set.Ioi 0) (t := {0}ᶜ) fun t (ht : 0 < t) => ht.ne')
  obtain ⟨δ, hδ, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h2)
  exact ⟨δ, hδ, fun t ht ht' => ⟨(h3 ⟨ht, ht'⟩).2, (h3 ⟨ht, ht'⟩).1 (h3 ⟨ht, ht'⟩).2⟩⟩

variable (f) in
/-- For every arrangement there is a simple arrangement with the same number of hyperplanes and at
least as many faces of each dimension. -/
theorem exists_isGeneralPosition_forall_ncard_le : ∃ g : ι → V →ᵃ[K] K, IsGeneralPosition g ∧
    ∀ k, {σ ∈ faces f | faceDim f σ = k}.ncard ≤ {τ ∈ faces g | faceDim g τ = k}.ncard := by
  obtain ⟨h, hh⟩ := exists_isGeneralPosition ι K V
  obtain ⟨δ, hδ, h1⟩ := exists_simple_perturbation hh f
  obtain ⟨h2, h3⟩ := h1 (δ / 2) (half_pos hδ) (half_lt_self hδ)
  exact ⟨_, h2, ncard_faces_dim_le_of_lifts h3⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem faceDim_le (σ : ι → SignType) : faceDim f σ ≤ finrank K V := Submodule.finrank_le _

/-- **Simple arrangements have the largest number of `k`-faces**
(J. Matoušek, *Lectures on Discrete Geometry*, Section 6.1): an arrangement of `n` hyperplanes in
dimension `d` has at most `C(n, d - k) * ∑_{j ≤ k} C(n - (d - k), j)` faces of dimension `k`. -/
theorem ncard_faces_dim_le (f : ι → V →ᵃ[K] K) {k : ℕ} (hk : k ≤ finrank K V) :
    {σ ∈ faces f | faceDim f σ = k}.ncard ≤ (Fintype.card ι).choose (finrank K V - k) *
      ∑ j ∈ Finset.range (k + 1), (Fintype.card ι - (finrank K V - k)).choose j := by
  obtain ⟨g, hg, h⟩ := exists_isGeneralPosition_forall_ncard_le f
  rw [← hg.ncard_faces_dim hk]
  exact h k

/-- **The number of all faces** of an arrangement of `n` hyperplanes in dimension `d` is at most
`∑_{i ≤ d} 2 ^ i C(n, i)`, with equality for simple arrangements. -/
theorem ncard_faces_le (f : ι → V →ᵃ[K] K) : (faces f).ncard ≤
    ∑ i ∈ Finset.range (finrank K V + 1), 2 ^ i * (Fintype.card ι).choose i := by
  classical
  obtain ⟨g, hg, h⟩ := exists_isGeneralPosition_forall_ncard_le f
  rw [← hg.ncard_faces]
  have key : ∀ g : ι → V →ᵃ[K] K, (faces g).ncard =
      ∑ k ∈ Finset.range (finrank K V + 1), {σ ∈ faces g | faceDim g σ = k}.ncard := fun g => by
    rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := faceDim g)
      (t := Finset.range (finrank K V + 1)) fun σ _ =>
        Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (faceDim_le σ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp
  rw [key f, key g]
  exact Finset.sum_le_sum fun k _ => h k

/-- An arrangement of `n` hyperplanes in dimension `d` has at most `(2 n + 1) ^ d` faces. -/
theorem ncard_faces_le_pow (f : ι → V →ᵃ[K] K) :
    (faces f).ncard ≤ (2 * Fintype.card ι + 1) ^ finrank K V :=
  (ncard_faces_le f).trans (sum_two_pow_mul_choose_le _ _)

end TopComb.AffineArrangement
