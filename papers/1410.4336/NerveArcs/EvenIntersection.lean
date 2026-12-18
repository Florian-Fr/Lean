module

public import NerveArcs.EvenBoundary
public import NerveArcs.OddDual
public import TopComb.Simplicial.SubcomplexHomology
public import TopComb.Connectivity.Skeleton
public import TopComb.Connectivity.Glue
public import PaperLib.AlgebraicTopology.Homotopy.HomologyWhitehead
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet

/-!
# The intersection of the circular nerve with the cyclic polytope in the even regime

Remark 6.2 of arXiv:1410.4336 beyond its first claim (`remark_6_2`). Suppose `k/n = l/(l+1)` and
`k ≤ n - 2`. The complex `N(n,k) ∩ ∂C_{2l+2}(n)` is `∂C_{2l+2}(n) ≅ S^{2l+1}` with the facets
`gⁱΔ` removed. The cycles `gⁱ ∂Δ` are boundaries in `∂C_{2l+2}(n)`, so the inclusion
`N(n,k) → N(n,k) ∪ ∂C_{2l+2}(n)` is zero on `H̃_{2l}` (`remark_6_2_mayerVietoris`), the
inclusion `N(n,k) ∩ ∂C_{2l+2}(n) ↪ N(n,k)` induces a surjection on `H̃_{2l}`, and it is a homotopy
equivalence, so `N(n,k) ∩ ∂C_{2l+2}(n) ≃ ⋁^{n-k-1} S^{2l}` (`remark_6_2_homotopy`).

The proof computes the simplicial homology of the intersection `A`: it agrees with `∂C_{2l+2}(n)`
below degree `2l` (the complexes share their `2l`-skeleton), `H̃_{2l}(A)` is spanned by the
classes of the cycles `gⁱ ∂Δ`, subject to one relation with unit coefficients from the
fundamental cycle (`fundCycle`), and `H̃_{2l+1}(A) = 0` because a top-dimensional cycle of
`∂C_{2l+2}(n)` is a multiple of the fundamental cycle, which does not vanish on `Δ`. Hence the
inclusion induces isomorphisms on all homology groups (by Proposition 6.1 and Theorem 3.6), and it
is a homotopy equivalence by the homological Whitehead theorem; both complexes are simply
connected for `l ≥ 1` (the intersection has the `2`-skeleton of the sphere `∂C_{2l+2}(n)`). For
`l = 0` or `n - k = 2` every face of `N(n,k)` lies in `∂C_{2l+2}(n)`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain TopComb.Polytope TopComb.Nerve TopComb.Nerve.Circular
open CategoryTheory Fin.NatCast Fin.CommRing AbstractSimplicialComplex ContinuousMap

namespace NerveArcs

variable {n k l : ℕ} [NeZero n]

/-! ### The complexes -/

/-- For `1 ≤ d` and `2d ≤ n`, every vertex lies in a facet of `∂C_{2d}(n)`. -/
theorem singleton_mem_cyclicBoundary {d : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n) (v : Fin n) :
    {v} ∈ cyclicBoundary n d := by
  let s : Finset (Fin n) := (range d).image fun i => v + ((2 * i : ℕ) : Fin n)
  have hval : ∀ i < d, (((2 * i : ℕ) : Fin n) : ℕ) = 2 * i := fun i hi => by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hinj : Set.InjOn (fun i => v + ((2 * i : ℕ) : Fin n)) (range d : Set ℕ) := by
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    have := congrArg Fin.val (add_left_cancel h)
    rw [hval i hi, hval j hj] at this
    omega
  have hst : IsStartSet s := by
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, h⟩ := mem_image.1 hx'
    rw [mem_range] at hi hj
    have h' : ((2 * j : ℕ) : Fin n) = ((2 * i + 1 : ℕ) : Fin n) := by
      have := add_left_cancel (h.trans (add_assoc v _ 1))
      rw [this]; push_cast; ring
    have := congrArg Fin.val h'
    rw [hval j hj, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [mem_cyclicBoundary]
  refine ⟨singleton_nonempty v, blockSet s, ⟨s, ?_, hst, rfl⟩, ?_⟩
  · rw [card_image_of_injOn hinj, card_range]
  · rw [singleton_subset_iff]
    refine mem_union_left _ (mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩)

/-- `∂C_{2l+2}(n)` as an abstract simplicial complex, for `2l + 2 ≤ n`. -/
def boundaryComplex (n l : ℕ) [NeZero n] (hn : 2 * (l + 1) ≤ n) :
    AbstractSimplicialComplex (Fin n) :=
  (cyclicBoundary n (l + 1)).toAbstractSimplicialComplex _
    (singleton_mem_cyclicBoundary (by omega) hn)

theorem mem_boundaryComplex {hn : 2 * (l + 1) ≤ n} {σ : Finset (Fin n)} :
    σ ∈ boundaryComplex n l hn ↔ σ ∈ cyclicBoundary n (l + 1) := Iff.rfl

/-- The rotation `gⁱΔ` of the simplex `Δ` of Section 6, as a vertex set. -/
abbrev rotDelta (n k l : ℕ) [NeZero n] (i : ℤ) : Finset (Fin n) :=
  (deltaList n k l).toFinset.image (rot n i)

section Regime

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 2 ≤ q)
include hn hk hq

omit hq in
theorem blockStarts_add (c : Fin n) :
    blockStarts n q l (c + (q : Fin n)) = blockStarts n q l c := by
  have hnq : n = (l + 1) * q := by rw [hn, hk]; ring
  ext x
  simp only [blockStarts, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j l with h | h
    · exact ⟨j + 1, by omega, by push_cast; ring⟩
    · refine ⟨0, by omega, ?_⟩
      have : j = l := by omega
      subst this
      have h0 : ((j * q + q : ℕ) : Fin n) = 0 := by
        rw [show j * q + q = n by rw [hnq]; ring, Fin.natCast_self]
      push_cast at h0 ⊢
      linear_combination -h0
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨l, by omega, ?_⟩
      have h0 : ((l * q + q : ℕ) : Fin n) = 0 := by
        rw [show l * q + q = n by rw [hnq]; ring, Fin.natCast_self]
      push_cast at h0 ⊢
      linear_combination h0
    · refine ⟨j - 1, by omega, ?_⟩
      rw [show ((j * q : ℕ) : Fin n) = (((j - 1) * q : ℕ) : Fin n) + (q : Fin n) by
        rw [← Nat.cast_add]; congr 1
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left q hj0)]]
      ring

theorem rotDelta_add (i : ℤ) : rotDelta n k l (i + q) = rotDelta n k l i := by
  rw [rotDelta, rotDelta, image_rot_deltaSet hn hk hq, image_rot_deltaSet hn hk hq]
  push_cast
  rw [blockStarts_add hn hk]

theorem rotDelta_emod (i : ℤ) : rotDelta n k l i = rotDelta n k l (i % q) := by
  have key : ∀ (r : ℤ) (m : ℤ), rotDelta n k l (r + q * m) = rotDelta n k l r := by
    intro r m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, ← add_assoc, rotDelta_add hn hk hq, ih]
    | pred m ih =>
      rw [← ih, show r + (q : ℤ) * -(m : ℤ) = r + q * (-(m : ℤ) - 1) + q by ring,
        rotDelta_add hn hk hq]
  conv_lhs => rw [← Int.emod_add_mul_ediv i q]
  exact key _ _

theorem rotDelta_injective (hq3 : 3 ≤ q) {i j : ℕ} (hi : i < q) (hj : j < q)
    (h : rotDelta n k l i = rotDelta n k l j) : i = j := by
  have hnq : n = (l + 1) * q := by rw [hn, hk]; ring
  have hst : ∀ c : Fin n, IsStartSet (blockStarts n q l c) :=
    fun c _ hx => mem_blockStarts_add_one hn hk hq hx
  rw [rotDelta, rotDelta, image_rot_deltaSet hn hk hq, image_rot_deltaSet hn hk hq] at h
  have hne : blockSet (blockStarts n q l ((i : ℤ) : Fin n)) ≠ univ := by
    intro hu
    have := card_blockSet (hst ((i : ℤ) : Fin n))
    rw [hu, card_univ, Fintype.card_fin, card_blockStarts hn hk hq] at this
    nlinarith
  have heq := blockSet_injective (hst _) (hst _) h hne
  have hmem : ((i : ℤ) : Fin n) ∈ blockStarts n q l ((j : ℤ) : Fin n) := by
    rw [← heq]
    exact mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩
  obtain ⟨t, ht, hteq⟩ := mem_image.1 hmem
  rw [mem_range] at ht
  have hti : t * q + j < n := by
    have : t * q ≤ l * q := Nat.mul_le_mul_right q (by omega)
    rw [hnq]; nlinarith
  have := congrArg Fin.val hteq
  simp only [Int.cast_natCast] at this
  rw [← Nat.cast_add, Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hti,
    Nat.mod_eq_of_lt (by omega)] at this
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · omega
  · have : q ≤ t * q := Nat.le_mul_of_pos_left q htp
    omega

/-- A facet of `∂C_{2l+2}(n)` is a face of `N(n, k)` or one of the rotations `gⁱΔ`,
`0 ≤ i < n - k`. -/
theorem facet_cases {σ : Finset (Fin n)} (hσ : IsEvenBlockSet (l + 1) σ) :
    σ ∈ nerveComplex n k ∨ ∃ i < q, σ = rotDelta n k l i := by
  by_cases h : σ ∈ nerveComplex n k
  · exact Or.inl h
  · right
    have := mt (remark_6_2_aux hn hk hq hσ).2 h
    push Not at this
    obtain ⟨i, rfl⟩ := this
    have h1 := Int.emod_lt_of_pos i (show (0 : ℤ) < q by omega)
    have h2 := Int.emod_nonneg i (show (q : ℤ) ≠ 0 by omega)
    refine ⟨(i % q).toNat, by omega, ?_⟩
    change rotDelta n k l i = _
    rw [rotDelta_emod hn hk hq i, Int.toNat_of_nonneg h2]

/-- A face of `∂C_{2l+2}(n)` with at most `2l + 1` vertices is a face of `N(n, k)`: the rotations
`gⁱΔ` are minimal non-faces. -/
theorem mem_nerveComplex_of_card_le {σ : Finset (Fin n)} (hσ : σ ∈ cyclicBoundary n (l + 1))
    (hcard : σ.card ≤ 2 * l + 1) : σ ∈ nerveComplex n k := by
  obtain ⟨hne, τ, hτ, hστ⟩ := mem_cyclicBoundary.1 hσ
  rcases facet_cases hn hk hq hτ with h | ⟨i, -, rfl⟩
  · exact (nerveComplex n k).isRelLowerSet_faces.mem_of_le h hστ hne
  · have hcardτ := hτ.card
    obtain ⟨v, hvτ, hvσ⟩ : ∃ v ∈ rotDelta n k l i, v ∉ σ := by
      by_contra hc
      push Not at hc
      have := card_le_card hc
      omega
    have hsub : σ ⊆ (rotDelta n k l i).erase v := fun x hx =>
      mem_erase.2 ⟨fun h => hvσ (h ▸ hx), hστ hx⟩
    refine (nerveComplex n k).isRelLowerSet_faces.mem_of_le ?_ hsub hne
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hvτ
    have : (rotDelta n k l i).erase (rot n i w) =
        ((deltaList n k l).toFinset.erase w).image (rot n i) := by
      rw [rotDelta, image_erase (rot_injective i) ]
    show _ ∈ nerveComplex n k
    rw [this, image_rot_mem_nerveComplex_iff]
    exact erase_deltaSet_mem hn hk hq (List.mem_toFinset.1 hw)

end Regime

/-! ### Homology of the sphere `∂C_{2l+2}(n)` and of `N(n, k)` -/

/-- `|∂C_{2l+2}(n)|` is homeomorphic to `S^{2l+1}` for `n ≥ 2l + 3`. -/
theorem nonempty_homeomorph_boundaryComplex (hn : 2 * (l + 1) + 1 ≤ n) :
    Nonempty (Realization (boundaryComplex n l (by omega)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (l + 1)))) 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have hsimp := isSimplicialConfig_trigCyclicPts hn
  have h0 := zero_mem_interior_hull_trigCyclicPts hn
  obtain ⟨eS⟩ := nonempty_homeomorph_sphere hsimp ⟨0, h0⟩
  let hP := polyHomeomorphSpace (cyclicBoundary (N + 1) (l + 1))
    (boundaryCx (trigCyclicPts N (l + 1))) (mem_cyclicBoundary_iff_mem_boundaryCx (by omega) hn)
  exact ⟨(realizationHomeomorph _).trans (hP.trans eS)⟩

omit [NeZero n] in
/-- A homotopy equivalence of a realization with a space whose singular homology vanishes in
degree `m + 1` makes `H̃_{m+1}` of set-indexed chains trivial. -/
theorem subsingleton_redHom_of_isZero {M : AbstractSimplicialComplex (Fin n)} {X : Type}
    [TopologicalSpace X] (e : Realization M ≃ₕ X) (m : ℕ)
    (hX : Limits.IsZero ((singularH (m + 1)).obj (TopCat.of X))) :
    Subsingleton (RedHom ℤ (cxFaces M) (m + 1)) := by
  have e₁ := redHomSingularLinearEquiv M ℤ m
  have e₂ := (e.singularHomologyIso (ModuleCat.of ℤ ℤ) (m + 1)).toLinearEquiv
  exact (e₁.trans e₂).toEquiv.subsingleton_congr.2 (ModuleCat.subsingleton_of_isZero hX)

/-- `H̃_d(∂C_{2l+2}(n)) = 0` for `1 ≤ d ≤ 2l`. -/
theorem subsingleton_redHom_boundaryComplex (hn : 2 * (l + 1) + 1 ≤ n) {d : ℕ} (hd₁ : 1 ≤ d)
    (hd₂ : d ≤ 2 * l) : Subsingleton (RedHom ℤ (cxFaces (boundaryComplex n l (by omega))) d) := by
  obtain ⟨e⟩ := nonempty_homeomorph_boundaryComplex hn
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine subsingleton_redHom_of_isZero e.toHomotopyEquiv m ?_
  exact (TopologicalSpace.isNConnected_sphere (2 * l)).isZero_singularHomology ℤ (by omega) hd₂

/-- `H̃_{2l+1}(∂C_{2l+2}(n)) ≅ ℤ`. -/
theorem nonempty_redHom_boundaryComplex_linearEquiv (hn : 2 * (l + 1) + 1 ≤ n) :
    Nonempty (RedHom ℤ (cxFaces (boundaryComplex n l (by omega))) (2 * l + 1) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_boundaryComplex hn
  let b : OrthonormalBasis (Fin (2 * l + 1 + 1)) ℝ (EuclideanSpace ℝ (Fin (2 * (l + 1)))) :=
    (EuclideanSpace.basisFun (Fin (2 * (l + 1))) ℝ).reindex (finCongr (by ring))
  let e₃ := (TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (2 * l)).app
    (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (l + 1)))) 1))
  exact ⟨(redHomSingularLinearEquiv _ ℤ (2 * l)).trans
    ((e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) (2 * l + 1)) ≪≫ e₃.symm ≪≫
      TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).toLinearEquiv⟩

/-- `H̃_d(N(n, k)) = 0` for `d ≥ 1`, `d ≠ 2l`, when `k/n = l/(l+1)`. -/
theorem subsingleton_redHom_nerve (h : k * (l + 1) = l * n) {d : ℕ} (hd₁ : 1 ≤ d)
    (hd₂ : d ≠ 2 * l) : Subsingleton (RedHom ℤ (nerveFaces n k) d) := by
  obtain ⟨e⟩ := theorem_3_6_even (n := n) (k := k) l h
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have e₄ : ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (m + 1)).obj
      (TopCat.sphereBouquet (n - k - 1) (2 * l)) : Type) ≃ₗ[ℤ]
        ({i : Fin (n - k - 1) // 2 * l = m + 1} →₀ ℤ) := by
    rw [TopCat.sphereBouquet_def]
    exact TopCat.reducedSingularHomologySphereWedgeLinearEquiv (K := ℤ)
      (fun _ : Fin (n - k - 1) => 2 * l) (m + 1)
  have : IsEmpty {i : Fin (n - k - 1) // 2 * l = m + 1} := ⟨fun i => hd₂ i.2.symm⟩
  have e₅ := (redHomSingularLinearEquiv (nerveComplex n k) ℤ m).trans
    ((e.singularHomologyIso (ModuleCat.of ℤ ℤ) (m + 1)).toLinearEquiv.trans
    ((((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app
      (TopCat.sphereBouquet (n - k - 1) (2 * l))).symm.toLinearEquiv).trans e₄))
  exact e₅.toEquiv.subsingleton_congr.2 inferInstance

/-! ### The homology of `N(n, k) ∩ ∂C_{2l+2}(n)` -/

/-- The intersection `N(n, k) ∩ ∂C_{2l+2}(n)`, for `2l + 2 ≤ n`. -/
def interComplex (n k l : ℕ) [NeZero n] (hn2 : 2 * (l + 1) ≤ n) :
    AbstractSimplicialComplex (Fin n) :=
  nerveComplex n k ⊓ boundaryComplex n l hn2

theorem mem_interComplex {hn2 : 2 * (l + 1) ≤ n} {σ : Finset (Fin n)} :
    σ ∈ interComplex n k l hn2 ↔ σ ∈ nerveComplex n k ∧ σ ∈ cyclicBoundary n (l + 1) := Iff.rfl

theorem card_le_of_mem_cyclicBoundary {d : ℕ} {σ : Finset (Fin n)} (hσ : σ ∈ cyclicBoundary n d) :
    σ.card ≤ 2 * d := by
  obtain ⟨-, τ, hτ, hστ⟩ := mem_cyclicBoundary.1 hσ
  exact (card_le_card hστ).trans hτ.card.le

theorem isEvenBlockSet_of_mem_cyclicBoundary {d : ℕ} {σ : Finset (Fin n)}
    (hσ : σ ∈ cyclicBoundary n d) (hcard : σ.card = 2 * d) : IsEvenBlockSet d σ := by
  obtain ⟨-, τ, hτ, hστ⟩ := mem_cyclicBoundary.1 hσ
  rwa [eq_of_subset_of_card_le hστ (by rw [hτ.card, hcard])]

/-- The sign of `gⁱ ∂Δ` against the boundary of the face `gⁱΔ`. -/
def alphaSign (n k l : ℕ) [NeZero n] (i : ℤ) : ℤ :=
  oriented ℤ ((deltaList n k l).map (rot n i)) (rotDelta n k l i)

theorem toFinset_map_rot (i : ℤ) :
    ((deltaList n k l).map (rot n i)).toFinset = rotDelta n k l i := by
  ext x; simp [rotDelta]

omit [NeZero n] in
theorem bd_single_subset {τ σ : Finset (Fin n)} (h : bd ℤ (single τ 1) σ ≠ 0) : σ ⊆ τ := by
  rw [bd_single_one, bdFace_apply] at h
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hτv : τ.erase v = σ
  · rw [← hτv]; exact erase_subset _ _
  · simp [hτv] at hv

section Main

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 3 ≤ q)
include hn hk hq

omit hq in
theorem regime_of (hq2 : 2 ≤ q) : k * (l + 1) = l * n ∧ k + 2 ≤ n ∧ n - k = q := by
  subst hn hk
  refine ⟨by ring, by omega, by omega⟩

omit [NeZero n] in
theorem two_mul_succ_add_one_le : 2 * (l + 1) + 1 ≤ n := by
  rw [hn, hk]; nlinarith

theorem alphaSign_eq_or (i : ℤ) : alphaSign n k l i = 1 ∨ alphaSign n k l i = -1 := by
  rw [alphaSign, ← toFinset_map_rot]
  exact oriented_apply_toFinset_eq_or ℤ ((deltaList_nodup hn hk (by omega)).map (rot_injective i))

omit hn hk hq in
theorem alphaCycle_eq_smul (i : ℤ) :
    alphaCycle n k l i = alphaSign n k l i • bd ℤ (single (rotDelta n k l i) 1) := by
  rw [alphaCycle_eq, oriented_eq_smul ℤ, map_smul, toFinset_map_rot]
  rfl

theorem bd_single_rotDelta (i : ℤ) :
    bd ℤ (single (rotDelta n k l i) 1) = alphaSign n k l i • alphaCycle n k l i := by
  rw [alphaCycle_eq_smul, smul_smul]
  rcases alphaSign_eq_or hn hk hq i with h | h <;> rw [h] <;> simp

theorem rotDelta_notMem (i : ℤ) : rotDelta n k l i ∉ nerveComplex n k := by
  rw [rotDelta, image_rot_mem_nerveComplex_iff]
  exact deltaSet_notMem hn hk (by omega)

variable (hn2 : 2 * (l + 1) ≤ n)

omit hn hk hq in
theorem interComplex_le_nerve :
    (interComplex n k l hn2).toPreAbstractSimplicialComplex ≤ nervePre n k := fun _ h => h.1

omit hn hk hq in
theorem interComplex_le_boundary :
    (interComplex n k l hn2).toPreAbstractSimplicialComplex ≤
      (boundaryComplex n l hn2).toPreAbstractSimplicialComplex := fun _ h => h.2

omit hq in
/-- The cycles `gⁱ ∂Δ` lie in `N(n, k) ∩ ∂C_{2l+2}(n)`. -/
theorem alphaCycle_mem_inter (hq2 : 2 ≤ q) (i : ℤ) :
    alphaCycle n k l i ∈ cycles ℤ (cxFaces (interComplex n k l hn2)) (2 * l) := by
  obtain ⟨h, -, -⟩ := regime_of hn hk (by omega)
  refine ⟨fun σ hσ => ?_, (alphaCycle_mem_of_regime h i).2⟩
  have hσ' := (alphaCycle_mem_of_regime h i).1 hσ
  obtain ⟨hσN, hcard⟩ := hσ'
  have hne : σ.Nonempty := by rw [← card_pos, hcard]; omega
  rcases hσN with rfl | hσN
  · simp at hne
  refine ⟨Or.inr ⟨hσN, ?_⟩, hcard⟩
  have hsub : σ ⊆ rotDelta n k l i := by
    refine bd_single_subset fun h0 => Finsupp.mem_support_iff.1 hσ ?_
    rw [alphaCycle_eq_smul, Finsupp.smul_apply, h0, smul_zero]
  exact mem_cyclicBoundary.2 ⟨hne, _, isEvenBlockSet_rot_delta hn hk (by omega) i, hsub⟩

/-- The decomposition of a top chain of `∂C_{2l+2}(n)` into its part on `N(n, k)` and its
coefficients on the facets `gⁱΔ`: `∂c = ∂c_A + ∑ᵢ (c(gⁱΔ) εᵢ) gⁱ ∂Δ`. -/
theorem exists_bd_decomp {c : Finset (Fin n) →₀ ℤ}
    (hc : c ∈ Finsupp.supported ℤ ℤ (faces (cxFaces (boundaryComplex n l hn2)) (2 * l + 2))) :
    ∃ cA ∈ Finsupp.supported ℤ ℤ (faces (cxFaces (interComplex n k l hn2)) (2 * l + 2)),
      bd ℤ c = bd ℤ cA + ∑ i ∈ range q,
        (c (rotDelta n k l i) * alphaSign n k l i) • alphaCycle n k l i := by
  classical
  refine ⟨c.filter (· ∈ nerveComplex n k), fun σ hσ => ?_, ?_⟩
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.filter_apply] at hσ
    split_ifs at hσ with hN
    · obtain ⟨hB, hcard⟩ := hc (Finsupp.mem_support_iff.2 hσ)
      rcases hB with rfl | hB
      · simp at hcard
      · exact ⟨Or.inr ⟨hN, hB⟩, hcard⟩
    · exact absurd rfl hσ
  · have hG : c.filter (· ∉ nerveComplex n k) =
        ∑ i ∈ range q, c (rotDelta n k l i) • single (rotDelta n k l i) 1 := by
      ext σ
      rw [Finsupp.filter_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hN
      · -- `σ ∈ N(n, k)` is none of the `gⁱΔ`
        refine (sum_eq_zero fun i _ => ?_).symm
        have : rotDelta n k l i ≠ σ := fun h => rotDelta_notMem hn hk hq i (h ▸ hN)
        simp [this]
      · -- `σ ∉ N(n, k)`
        by_cases hcσ : c σ = 0
        · rw [hcσ]
          refine (sum_eq_zero fun i _ => ?_).symm
          split_ifs with he
          · rw [he, hcσ]
          · rfl
        · obtain ⟨hB, hcard⟩ := hc (Finsupp.mem_support_iff.2 hcσ)
          rcases hB with rfl | hB
          · simp at hcard
          have hev := isEvenBlockSet_of_mem_cyclicBoundary hB (by rw [hcard]; ring)
          rcases facet_cases hn hk (by omega) hev with h | ⟨i, hi, rfl⟩
          · exact absurd h hN
          rw [Finset.sum_eq_single i]
          · simp
          · intro j hj hji
            have : rotDelta n k l j ≠ rotDelta n k l i := fun h =>
              hji (rotDelta_injective hn hk (by omega) hq (mem_range.1 hj) hi h)
            simp [this]
          · intro h; exact absurd (mem_range.2 hi) h
    conv_lhs => rw [← Finsupp.filter_add_filter_not c (· ∈ nerveComplex n k), map_add, hG]
    congr 1
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, bd_single_rotDelta hn hk hq, smul_smul]

end Main

section Homology

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 3 ≤ q) (hn2 : 2 * (l + 1) ≤ n)
include hn hk hq

omit [NeZero n] hn hk hq in
/-- Every reduced class of a family of faces is zero once every cycle is. -/
theorem subsingleton_redHom_of_forall {S : Set (Finset (Fin n))} {d : ℕ}
    (h : ∀ z : cycles ℤ S d, homClass ℤ S d z = 0) : Subsingleton (RedHom ℤ S d) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := homClass_surjective _ x
  obtain ⟨w, rfl⟩ := homClass_surjective _ y
  rw [h z, h w]

/-- `H̃_d(N(n, k) ∩ ∂C_{2l+2}(n)) = 0` for `1 ≤ d < 2l`: the intersection contains the faces of
`∂C_{2l+2}(n)` with at most `2l + 1` vertices. -/
theorem subsingleton_redHom_inter_lt {d : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d < 2 * l) :
    Subsingleton (RedHom ℤ (cxFaces (interComplex n k l hn2)) d) := by
  have hB := subsingleton_redHom_boundaryComplex (n := n) (l := l)
    (two_mul_succ_add_one_le hn hk hq) hd₁ hd₂.le
  refine subsingleton_redHom_of_forall fun z => ?_
  have hz := cycles_le ℤ (interComplex_le_boundary hn2) d z.2
  have h1 : homClass ℤ (cxFaces (boundaryComplex n l hn2)) d ⟨z, hz⟩ = 0 := Subsingleton.elim _ _
  rw [homClass_eq_zero_iff] at h1 ⊢
  obtain ⟨c, hc, hcz⟩ := h1
  refine ⟨c, fun σ hσ => ?_, hcz⟩
  obtain ⟨hσB, hcard⟩ := hc hσ
  rcases hσB with rfl | hσB
  · simp at hcard
  · exact ⟨Or.inr ⟨mem_nerveComplex_of_card_le hn hk (by omega) hσB (by omega), hσB⟩, hcard⟩

omit hn hk hq in
/-- `H̃_d(N(n, k) ∩ ∂C_{2l+2}(n)) = 0` for `d ≥ 2l + 2`: there are no faces with `d + 1`
vertices. -/
theorem subsingleton_redHom_inter_ge {d : ℕ} (hd : 2 * l + 2 ≤ d) :
    Subsingleton (RedHom ℤ (cxFaces (interComplex n k l hn2)) d) := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ z : cycles ℤ (cxFaces (interComplex n k l hn2)) d, (z : Finset (Fin n) →₀ ℤ) = 0 := by
    intro z
    ext σ
    by_contra hσ
    obtain ⟨hσA, hcard⟩ := z.2.1 (Finsupp.mem_support_iff.2 hσ)
    rcases hσA with rfl | hσA
    · simp at hcard
    · have := card_le_of_mem_cyclicBoundary hσA.2
      omega
  obtain ⟨z, rfl⟩ := homClass_surjective _ x
  obtain ⟨w, rfl⟩ := homClass_surjective _ y
  rw [show z = 0 from Subtype.ext (h0 z), show w = 0 from Subtype.ext (h0 w)]

/-- `H̃_{2l+1}(N(n, k) ∩ ∂C_{2l+2}(n)) = 0`: a `(2l+1)`-cycle of `∂C_{2l+2}(n)` is a multiple of
the fundamental cycle, which does not vanish on `Δ ∉ N(n, k)`. -/
theorem subsingleton_redHom_inter_top :
    Subsingleton (RedHom ℤ (cxFaces (interComplex n k l hn2)) (2 * l + 1)) := by
  have hn3 := two_mul_succ_add_one_le hn hk hq
  obtain ⟨e⟩ := nonempty_redHom_boundaryComplex_linearEquiv (n := n) (l := l) hn3
  set SB := cxFaces (boundaryComplex n l hn2)
  have hbd0 : boundaries ℤ SB (2 * l + 1) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨c, hc, rfl⟩
    have : c = 0 := by
      ext σ
      by_contra hσ
      obtain ⟨hσB, hcard⟩ := hc (Finsupp.mem_support_iff.2 hσ)
      rcases hσB with rfl | hσB
      · simp at hcard
      · have := card_le_of_mem_cyclicBoundary hσB
        omega
    rw [this, map_zero]
    exact Submodule.zero_mem _
  have hinj : ∀ z : cycles ℤ SB (2 * l + 1), homClass ℤ SB (2 * l + 1) z = 0 → z = 0 := by
    intro z hz
    rw [homClass_eq_zero_iff, hbd0, Submodule.mem_bot] at hz
    exact Subtype.ext hz
  have hF : fundCycle n (l + 1) ∈ cycles ℤ SB (2 * l + 1) :=
    fundCycle_mem_cycles fun σ hσ =>
      Or.inr (mem_cyclicBoundary.2 ⟨by rw [← card_pos, hσ.card]; omega, σ, hσ, subset_rfl⟩)
  have hΔ := isEvenBlockSet_rot_delta hn hk (by omega) (n := n) (l := l) 0
  have hFΔ := fundCycle_apply_of_isEvenBlockSet (show 2 * (l + 1) < n by omega) hΔ
  refine subsingleton_redHom_of_forall fun z => ?_
  have hz := cycles_le ℤ (interComplex_le_boundary hn2) (2 * l + 1) z.2
  set zB : cycles ℤ SB (2 * l + 1) := ⟨z, hz⟩
  set F : cycles ℤ SB (2 * l + 1) := ⟨_, hF⟩
  set s := e (homClass ℤ SB _ zB)
  set m := e (homClass ℤ SB _ F)
  have hmul : m • zB = s • F := by
    rw [← sub_eq_zero]
    apply hinj
    apply e.injective
    simp only [map_sub, map_smul, smul_eq_mul, m, s, map_zero]
    ring
  have hzΔ : (z : Finset (Fin n) →₀ ℤ) (rotDelta n k l 0) = 0 := by
    by_contra h
    obtain ⟨hA, -⟩ := z.2.1 (Finsupp.mem_support_iff.2 h)
    rcases hA with h0 | hA
    · have hc := hΔ.card
      change (rotDelta n k l 0).card = _ at hc
      rw [h0, card_empty] at hc
      omega
    · exact rotDelta_notMem hn hk hq 0 hA.1
  have hs : s = 0 := by
    have := congrArg (fun c : cycles ℤ SB (2 * l + 1) => (c : Finset (Fin n) →₀ ℤ)
      (rotDelta n k l 0)) hmul
    simp only [SetLike.val_smul, Finsupp.smul_apply, smul_eq_mul, zB, F, hzΔ, mul_zero] at this
    rcases hFΔ with h | h <;> rw [h] at this <;> linarith
  have h1 : homClass ℤ SB _ zB = 0 := e.injective (by rw [map_zero]; exact hs)
  have h2 : (z : Finset (Fin n) →₀ ℤ) = 0 := congrArg Subtype.val (hinj zB h1)
  rw [show z = 0 from Subtype.ext h2, map_zero]

/-- The class `[gⁱ ∂Δ]` in `H̃_{2l}(N(n, k) ∩ ∂C_{2l+2}(n))`. -/
def interAlphaClass (i : ℤ) : RedHom ℤ (cxFaces (interComplex n k l hn2)) (2 * l) :=
  homClass ℤ _ _ ⟨alphaCycle n k l i, alphaCycle_mem_inter hn hk hn2 (by omega) i⟩

theorem redHomInclusion_interAlphaClass (h : k * (l + 1) = l * n) (i : ℤ) :
    redHomInclusion ℤ (interComplex_le_nerve hn2) (2 * l) (interAlphaClass hn hk hq hn2 i) =
      alphaClass h i := by
  rw [interAlphaClass, redHomInclusion_homClass]
  rfl

/-- `H̃_{2l}(N(n, k) ∩ ∂C_{2l+2}(n))` is spanned by the classes `[gⁱ ∂Δ]`, `0 ≤ i < n - k`: a
`2l`-cycle bounds in the sphere `∂C_{2l+2}(n)`, and the facets outside `N(n, k)` are the `gⁱΔ`. -/
theorem mem_span_interAlphaClass (hl : 1 ≤ l)
    (x : RedHom ℤ (cxFaces (interComplex n k l hn2)) (2 * l)) :
    x ∈ Submodule.span ℤ (Set.range fun i : Fin q => interAlphaClass hn hk hq hn2 (i : ℕ)) := by
  obtain ⟨z, rfl⟩ := homClass_surjective _ x
  have hz := cycles_le ℤ (interComplex_le_boundary hn2) (2 * l) z.2
  have hB := subsingleton_redHom_boundaryComplex (n := n) (l := l)
    (two_mul_succ_add_one_le hn hk hq) (d := 2 * l) (by omega) le_rfl
  have h1 : homClass ℤ (cxFaces (boundaryComplex n l hn2)) (2 * l) ⟨z, hz⟩ = 0 :=
    Subsingleton.elim _ _
  rw [homClass_eq_zero_iff] at h1
  obtain ⟨c, hc, hcz⟩ := h1
  obtain ⟨cA, hcA, hdec⟩ := exists_bd_decomp hn hk hq hn2 hc
  set a : ℕ → ℤ := fun i => c (rotDelta n k l i) * alphaSign n k l i
  let w : cycles ℤ (cxFaces (interComplex n k l hn2)) (2 * l) :=
    ∑ i ∈ range q, a i • ⟨alphaCycle n k l i, alphaCycle_mem_inter hn hk hn2 (by omega) i⟩
  have hw : homClass ℤ _ (2 * l) z = homClass ℤ _ (2 * l) w := by
    rw [homClass_eq_iff]
    refine ⟨cA, hcA, ?_⟩
    simp only [w, Submodule.coe_sum, Submodule.coe_smul]
    change bd ℤ cA = (z : Finset (Fin n) →₀ ℤ) - _
    rw [← hcz, hdec]
    abel
  rw [hw]
  simp only [w, map_sum, map_smul]
  rw [← Fin.sum_univ_eq_sum_range (fun i => a i • homClass ℤ _ (2 * l)
    ⟨alphaCycle n k l i, alphaCycle_mem_inter hn hk hn2 (by omega) i⟩) q]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The relation `∑ᵢ uᵢ [gⁱ ∂Δ] = 0` with units `uᵢ`, from the fundamental cycle. -/
theorem sum_interAlphaClass_eq_zero :
    ∑ i ∈ range q, (fundCycle n (l + 1) (rotDelta n k l i) * alphaSign n k l i) •
      interAlphaClass hn hk hq hn2 i = 0 := by
  set F := fundCycle n (l + 1)
  have hF : F ∈ Finsupp.supported ℤ ℤ (faces (cxFaces (boundaryComplex n l hn2)) (2 * l + 2)) := by
    intro σ hσ
    by_contra hc
    have hev : IsEvenBlockSet (l + 1) σ := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hσ (fundCycle_apply_of_not hne)
    exact hc ⟨Or.inr (mem_cyclicBoundary.2 ⟨by rw [← card_pos, hev.card]; omega, σ, hev,
      subset_rfl⟩), by rw [hev.card]; ring⟩
  obtain ⟨cA, hcA, hdec⟩ := exists_bd_decomp hn hk hq hn2 hF
  rw [bd_fundCycle] at hdec
  simp only [interAlphaClass, ← map_smul, ← map_sum]
  rw [homClass_eq_zero_iff]
  refine ⟨-cA, Submodule.neg_mem _ hcA, ?_⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_neg]
  rw [eq_comm, add_comm, add_eq_zero_iff_eq_neg] at hdec
  exact hdec.symm

/-- **The inclusion `N(n, k) ∩ ∂C_{2l+2}(n) ↪ N(n, k)` on `H̃_{2l}`** is bijective, for `l ≥ 1`. -/
theorem bijective_redHomInclusion_two_mul (hl : 1 ≤ l) :
    Function.Bijective (redHomInclusion ℤ (interComplex_le_nerve (k := k) hn2) (2 * l)) := by
  obtain ⟨h, hk2, hq'⟩ := regime_of hn hk (by omega)
  obtain ⟨hli, hspan, -, -⟩ := proposition_6_1 h hk2
  set ι := redHomInclusion ℤ (interComplex_le_nerve (k := k) hn2) (2 * l)
  set β := interAlphaClass hn hk hq hn2
  have hβ : ∀ i, ι (β i) = alphaClass h i := redHomInclusion_interAlphaClass hn hk hq hn2 h
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    set W := Submodule.span ℤ (Set.range fun i : Fin (n - k - 1) => β (i : ℕ))
    have hu : ∀ i : ℕ, (fundCycle n (l + 1) (rotDelta n k l i) * alphaSign n k l i = 1 ∨
        fundCycle n (l + 1) (rotDelta n k l i) * alphaSign n k l i = -1) := by
      intro i
      rcases fundCycle_apply_of_isEvenBlockSet (show 2 * (l + 1) < n by
        have := two_mul_succ_add_one_le hn hk hq; omega)
          (isEvenBlockSet_rot_delta hn hk (by omega) (n := n) (l := l) i) with h1 | h1 <;>
      rcases alphaSign_eq_or hn hk hq i with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hβW : ∀ i < q, β i ∈ W := by
      intro i hi
      rcases Nat.lt_or_ge i (q - 1) with h' | h'
      · exact Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
      · have hi' : i = q - 1 := by omega
        subst hi'
        have hrel := sum_interAlphaClass_eq_zero hn hk hq hn2
        have hsplit : ∀ f : ℕ → RedHom ℤ (cxFaces (interComplex n k l hn2)) (2 * l),
            ∑ i ∈ range q, f i = ∑ i ∈ range (q - 1), f i + f (q - 1) := by
          intro f
          rw [← sum_range_succ, Nat.sub_add_cancel (by omega)]
        rw [hsplit] at hrel
        set u := fundCycle n (l + 1) (rotDelta n k l ↑(q - 1)) * alphaSign n k l ↑(q - 1)
        have hmem : u • β (q - 1 : ℕ) ∈ W := by
          rw [eq_neg_of_add_eq_zero_right hrel]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
          exact Submodule.subset_span ⟨⟨j, by rw [mem_range] at hj; omega⟩, rfl⟩
        have := Submodule.smul_mem W u hmem
        have huu : u * u = 1 := by
          rcases hu (q - 1) with h1 | h1 <;> simp only [u, h1] <;> norm_num
        rwa [smul_smul, huu, one_smul] at this
    have hxW : x ∈ W := by
      have := mem_span_interAlphaClass hn hk hq hn2 hl x
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨i, rfl⟩
      exact hβW i i.isLt
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxW
    have hb : ∑ i, b i • alphaClass h ((i : Fin (n - k - 1)) : ℕ) = 0 := by
      rw [← hx, map_sum]
      simp only [map_smul, hβ]
    have := Fintype.linearIndependent_iff.1 hli b hb
    simp [this]
  · intro y
    have : y ∈ Submodule.span ℤ (Set.range fun i : Fin (n - k - 1) => alphaClass h (i : ℕ)) := by
      rw [hspan]; exact Submodule.mem_top
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
    exact ⟨∑ i, b i • β (i : ℕ), by simp only [map_sum, map_smul, hβ]⟩

end Homology

/-! ### The homotopy equivalence -/

section Whitehead

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 3 ≤ q) (hn2 : 2 * (l + 1) ≤ n)
include hn hk hq

/-- The inclusion `N(n, k) ∩ ∂C_{2l+2}(n) ↪ N(n, k)` induces isomorphisms on `H̃_d`, `d ≥ 1`. -/
theorem bijective_redHomInclusion (hl : 1 ≤ l) {d : ℕ} (hd : 1 ≤ d) :
    Function.Bijective (redHomInclusion ℤ (interComplex_le_nerve (k := k) hn2) d) := by
  obtain ⟨h, -, -⟩ := regime_of hn hk (by omega)
  have hsub : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Subsingleton X] [Subsingleton Y]
      (f : X →+ Y), Function.Bijective f := fun f =>
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  rcases lt_trichotomy d (2 * l) with hlt | rfl | hgt
  · have := subsingleton_redHom_inter_lt hn hk hq hn2 hd hlt
    have := subsingleton_redHom_nerve h hd (by omega)
    exact hsub (redHomInclusion ℤ (interComplex_le_nerve (k := k) hn2) d).toAddMonoidHom
  · exact bijective_redHomInclusion_two_mul hn hk hq hn2 hl
  · have : Subsingleton (RedHom ℤ (cxFaces (interComplex n k l hn2)) d) := by
      rcases Nat.eq_or_lt_of_le (show 2 * l + 1 ≤ d by omega) with rfl | h'
      · exact subsingleton_redHom_inter_top hn hk hq hn2
      · exact subsingleton_redHom_inter_ge hn2 (by omega)
    have := subsingleton_redHom_nerve h hd (by omega)
    exact hsub (redHomInclusion ℤ (interComplex_le_nerve (k := k) hn2) d).toAddMonoidHom

omit hq in
theorem simplyConnectedSpace_nerve (hl : 1 ≤ l) (hq2 : 2 ≤ q) :
    SimplyConnectedSpace (Realization (nerveComplex n k)) := by
  obtain ⟨h, -, -⟩ := regime_of hn hk hq2
  obtain ⟨e⟩ := theorem_3_6_even (n := n) (k := k) l h
  have := TopCat.simplyConnectedSpace_sphereBouquet (n - k - 1) (show 2 ≤ 2 * l by omega)
  rw [← TopComb.isConnBelow_two_iff_simplyConnectedSpace,
    TopologicalSpace.IsConnBelow.homotopyEquiv_iff e]
  exact TopComb.isConnBelow_two_of_simplyConnectedSpace

theorem simplyConnectedSpace_inter (hl : 1 ≤ l) :
    SimplyConnectedSpace (Realization (interComplex n k l hn2)) := by
  obtain ⟨eB⟩ := nonempty_homeomorph_boundaryComplex (n := n) (l := l)
    (two_mul_succ_add_one_le hn hk hq)
  have hS : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (l + 1)))) 1) :=
    (TopologicalSpace.isNConnected_sphere (2 * l)).simplyConnectedSpace (by omega)
  have hsk : (interComplex n k l hn2).skeleton 2 = (boundaryComplex n l hn2).skeleton 2 := by
    apply SetLike.ext
    intro σ
    simp only [AbstractSimplicialComplex.mem_skeleton]
    constructor
    · rintro ⟨hσ, hc⟩; exact ⟨hσ.2, hc⟩
    · rintro ⟨hσ, hc⟩
      exact ⟨⟨mem_nerveComplex_of_card_le hn hk (by omega) hσ (by omega), hσ⟩, hc⟩
  rw [← TopComb.isConnBelow_two_iff_simplyConnectedSpace,
    TopComb.isConnBelow_realization_iff_skeleton, hsk,
    ← TopComb.isConnBelow_realization_iff_skeleton,
    TopologicalSpace.IsConnBelow.homotopyEquiv_iff eB.toHomotopyEquiv]
  exact TopComb.isConnBelow_two_of_simplyConnectedSpace

/-- **The inclusion `N(n, k) ∩ ∂C_{2l+2}(n) ↪ N(n, k)` is a homotopy equivalence** for `l ≥ 1` and
`n - k ≥ 3`, by the homological Whitehead theorem. -/
theorem inclusionHomotopyEquiv_inter (hl : 1 ≤ l) :
    InclusionHomotopyEquiv (interComplex n k l hn2).toPreAbstractSimplicialComplex
      (nervePre n k) := by
  set A := interComplex n k l hn2
  have hAN := interComplex_le_nerve (k := k) hn2
  set f := (inclusionMap hAN).realizationMap
  have := simplyConnectedSpace_inter hn hk hq hn2 hl
  have := simplyConnectedSpace_nerve hn hk hl (by omega)
  have : TauCeti.CWType (Realization A) := by
    let _ := A.realizationCWComplex
    infer_instance
  have : TauCeti.CWType (Realization (nerveComplex n k)) := by
    let _ := (nerveComplex n k).realizationCWComplex
    infer_instance
  obtain ⟨e, he⟩ := (ContinuousMap.exists_homotopyEquiv_iff_singularHomologyMap_int f).2
    fun d hd => by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      exact bijective_singularHomologyMap_inclusion ℤ hAN m
        (bijective_redHomInclusion hn hk hq hn2 hl (by omega))
  set ρA := realizationHomeomorph A
  set ρN := realizationHomeomorph (nerveComplex n k)
  refine ⟨ρA.symm.toHomotopyEquiv.trans (e.trans ρN.toHomotopyEquiv), fun x => ?_⟩
  apply Subtype.ext
  change ((ρN (e (ρA.symm x)) : Poly _) : Realization (⊤ : AbstractSimplicialComplex (Fin n))).1 =
    (x : Realization (⊤ : AbstractSimplicialComplex (Fin n))).1
  rw [realizationHomeomorph_val, show e (ρA.symm x) = f (ρA.symm x) from congrFun
    (congrArg DFunLike.coe he) _]
  have h1 := realizationHomeomorph_val A (ρA.symm x)
  rw [Homeomorph.apply_symm_apply] at h1
  rw [h1]
  simp [f]

end Whitehead

/-! ### Remark 6.2 -/

/-- In the regime `k/n = l/(l+1)`, `k ≤ n - 2`: `2l + 2 ≤ n`. -/
theorem two_mul_succ_le_of_regime (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) : 2 * (l + 1) ≤ n := by
  obtain ⟨hn, -, hq⟩ := regime_eq h hk
  rw [hn]
  nlinarith

/-- `N(n, k) ∪ ∂C_{2l+2}(n)`. -/
def unionComplex (n k l : ℕ) [NeZero n] (hn2 : 2 * (l + 1) ≤ n) :
    AbstractSimplicialComplex (Fin n) :=
  nerveComplex n k ⊔ boundaryComplex n l hn2

/-- For `l = 0` or `n - k = 2`, every face of `N(n, k)` is a face of `∂C_{2l+2}(n)`. -/
theorem nervePre_le_cyclicBoundary (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n)
    (hcase : l = 0 ∨ n - k = 2) : nervePre n k ≤ cyclicBoundary n (l + 1) := by
  obtain ⟨hn, hk', hq⟩ := regime_eq h hk
  intro σ hσ
  obtain ⟨hne, a, hsub⟩ := mem_nerveComplex_iff.1 hσ
  rcases hcase with rfl | hq2
  · have hk0 : k = 0 := by simpa using hk'
    subst hk0
    have : σ = {a} := by
      refine eq_singleton_iff_unique_mem.2 ⟨?_, fun x hx => ?_⟩
      · obtain ⟨x, hx⟩ := hne
        have := hsub hx
        simp [cyclicInterval] at this
        rwa [← this]
      · have := hsub hx
        simpa [cyclicInterval] using this
    rw [this]
    exact singleton_mem_cyclicBoundary le_rfl (by omega) a
  · obtain ⟨-, τ, hτ, -⟩ := mem_cyclicBoundary.1
      (singleton_mem_cyclicBoundary (n := n) (d := l + 1) (by omega)
        (le_of_eq (by rw [hn, hq2]; ring)) a)
    have hτu : τ = univ := eq_univ_of_card τ (by rw [hτ.card, Fintype.card_fin, hn, hq2]; ring)
    exact mem_cyclicBoundary.2 ⟨hne, τ, hτ, hτu ▸ subset_univ σ⟩

/-- **Remark 6.2 of arXiv:1410.4336, the Mayer–Vietoris step.** Suppose `k/n = l/(l+1)` for some
`l ≥ 0`, and `k ≤ n - 2`. The cycles `gⁱ ∂Δ` are boundaries in `∂C_{2l+2}(n)`; hence the inclusion
`N(n, k) → N(n, k) ∪ ∂C_{2l+2}(n)` induces zero on `H̃_{2l}`, and the inclusion
`N(n, k) ∩ ∂C_{2l+2}(n) ↪ N(n, k)` induces a surjection on `H̃_{2l}`. -/
theorem remark_6_2_mayerVietoris (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) :
    (∀ i : ℤ, alphaCycle n k l i ∈
      boundaries ℤ (cxFaces (boundaryComplex n l (two_mul_succ_le_of_regime h hk))) (2 * l)) ∧
    redHomInclusion ℤ (show nervePre n k ≤
        (unionComplex n k l (two_mul_succ_le_of_regime h hk)).toPreAbstractSimplicialComplex from
        fun _ hσ => Or.inl hσ) (2 * l) = 0 ∧
    Function.Surjective (redHomInclusion ℤ
      (interComplex_le_nerve (k := k) (two_mul_succ_le_of_regime h hk)) (2 * l)) := by
  set hn2 := two_mul_succ_le_of_regime h hk
  obtain ⟨hn, hk', hq⟩ := regime_eq h hk
  obtain ⟨-, hspan, -, -⟩ := proposition_6_1 h hk
  have hbd : ∀ i : ℤ, alphaCycle n k l i ∈
      boundaries ℤ (cxFaces (boundaryComplex n l hn2)) (2 * l) := by
    intro i
    refine ⟨alphaSign n k l i • single (rotDelta n k l i) 1, fun σ hσ => ?_, ?_⟩
    · have hσ' : σ = rotDelta n k l i := by
        by_contra hne
        apply Finsupp.mem_support_iff.1 hσ
        rw [Finsupp.smul_apply, single_eq_of_ne' (Ne.symm hne), smul_zero]
      subst hσ'
      have hev := isEvenBlockSet_rot_delta (q := n - k) (by omega) hk' hq (n := n) (l := l) i
      exact ⟨Or.inr (mem_cyclicBoundary.2
        ⟨by rw [← card_pos, hev.card]; omega, _, hev, subset_rfl⟩),
        by rw [hev.card]; ring⟩
    · rw [map_smul, alphaCycle_eq_smul]
  refine ⟨hbd, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have hx : x ∈ Submodule.span ℤ (Set.range fun i : Fin (n - k - 1) => alphaClass h (i : ℕ)) := by
      rw [hspan]; exact Submodule.mem_top
    rw [LinearMap.zero_apply]
    refine Submodule.span_induction (fun y ⟨i, hi⟩ => ?_) (map_zero _) (fun _ _ _ _ h1 h2 => by
      rw [map_add, h1, h2, add_zero]) (fun c y _ hy => by rw [map_smul, hy, smul_zero]) hx
    rw [← hi]
    change redHomInclusion ℤ _ (2 * l) (homClass ℤ _ _ ⟨alphaCycle n k l ((i : ℕ) : ℤ),
      alphaCycle_mem_of_regime h _⟩) = 0
    rw [redHomInclusion_homClass, homClass_eq_zero_iff]
    obtain ⟨c, hc, hcz⟩ := hbd i
    exact ⟨c, fun σ hσ => by
      obtain ⟨hσB, hcard⟩ := hc hσ
      rcases hσB with rfl | hσB
      · exact ⟨Or.inl rfl, hcard⟩
      · exact ⟨Or.inr (Or.inr hσB), hcard⟩, hcz⟩
  · intro y
    have hy : y ∈ Submodule.span ℤ (Set.range fun i : Fin (n - k - 1) => alphaClass h (i : ℕ)) := by
      rw [hspan]; exact Submodule.mem_top
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    refine ⟨∑ i, b i • homClass ℤ _ _ ⟨alphaCycle n k l ((i : Fin (n - k - 1)) : ℕ),
      alphaCycle_mem_inter (q := n - k) (by omega) hk' hn2 hq _⟩, ?_⟩
    simp only [map_sum, map_smul, redHomInclusion_homClass]
    rfl

/-- **Remark 6.2 of arXiv:1410.4336.** Suppose `k/n = l/(l+1)` for some `l ≥ 0`, and `k ≤ n - 2`.
The inclusion `N(n, k) ∩ ∂C_{2l+2}(n) ↪ N(n, k)` is a homotopy equivalence, and
`N(n, k) ∩ ∂C_{2l+2}(n) ≃ ⋁^{n-k-1} S^{2l}`. -/
theorem remark_6_2_homotopy (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) :
    InclusionHomotopyEquiv (nervePre n k ⊓ cyclicBoundary n (l + 1)) (nervePre n k) ∧
      Nonempty (Poly (nervePre n k ⊓ cyclicBoundary n (l + 1)) ≃ₕ
        TopCat.sphereBouquet (n - k - 1) (2 * l)) := by
  obtain ⟨hn, hk', hq⟩ := regime_eq h hk
  have hinc : InclusionHomotopyEquiv (nervePre n k ⊓ cyclicBoundary n (l + 1)) (nervePre n k) := by
    by_cases hcase : l = 0 ∨ n - k = 2
    · exact InclusionHomotopyEquiv.of_eq (inf_eq_left.2 (nervePre_le_cyclicBoundary h hk hcase))
    · push Not at hcase
      exact inclusionHomotopyEquiv_inter (q := n - k) (by omega) hk' (by omega)
        (two_mul_succ_le_of_regime h hk) (by omega)
  refine ⟨hinc, ?_⟩
  obtain ⟨e, -⟩ := hinc
  obtain ⟨e₂⟩ := theorem_3_6_even (n := n) (k := k) l h
  exact ⟨e.trans ((realizationHomeomorph (nerveComplex n k)).symm.toHomotopyEquiv.trans e₂)⟩

end NerveArcs
