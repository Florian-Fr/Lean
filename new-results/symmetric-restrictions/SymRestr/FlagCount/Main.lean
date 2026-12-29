module

public import SymRestr.FlagCount.Extension
public import SymRestr.Lib.SignedCount.Main

/-!
# The integration formula on the manifold of flags of oriented planes, as a signed count

The torus `Tˢ = (S¹)ˢ` acts on the Stiefel manifold `V_{2s}(ℝⁿ)`, here the set
`SymRestr.stiefelFrames s n` of tuples of unit vectors of `ℂⁿ`, with quotient `Fl_{n,s}`, a manifold
of dimension `2 s (n - s - 1)`. An equivariant map `F` from `V_{2s}(ℝⁿ)` to a sum of `s (n - s - 1)`
characters of weights `w_l` is a section of the corresponding sum of complex line bundles over
`Fl_{n,s}`. Its Euler class is `∏_l ⟨w_l, x⟩`, and if all zeros of the section are nondegenerate,
the integral of the Euler class over `Fl_{n,s}` is the signed number of zeros.

* `SymRestr.IsStiefelNondegenerateZero F z`: nondegenerate zeros;
* `SymRestr.stiefelSign F z`: the local sign of a zero, for a fixed orientation of `Fl_{n,s}`; see
  `SymRestr.stiefelSign_eq_orientSign_mul`;
* `SymRestr.IsStiefelTransversal F R`: the finite set `R` contains one point of every zero orbit;
* `SymRestr.lemma_2_2_ii`: Lemma 2.2(ii) for these integrals;
* `SymRestr.formula_2_3`: formula (2.2), the case of two planes.
-/

@[expose] public section

noncomputable section

open Module MvPolynomial
open scoped InnerProductSpace

namespace SymRestr

variable {s n : ℕ} {ι : Type*}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-- The index set of the equations of the Stiefel manifold. -/
abbrev RelationIndex (s : ℕ) : Type := Fin s ⊕ IncreasingPairs s ⊕ IncreasingPairs s

/-! ### Nondegenerate zeros and their signs -/

/-- A zero `z` of `F` in the Stiefel manifold is **nondegenerate** if the derivative of `F` at `z`
is bijective on the space of the tangent vectors of the Stiefel manifold which are orthogonal to the
torus orbit of `z`. This space is the tangent space of `Fl_{n,s}` at the class of `z`, and the
condition depends only on the restriction of `F` to the Stiefel manifold. -/
def IsStiefelNondegenerateZero (F : (Fin s → EuclideanSpace ℂ (Fin n)) → ι → ℂ)
    (z : Fin s → EuclideanSpace ℂ (Fin n)) : Prop :=
  F z = 0 ∧ Function.Bijective ((fderiv ℝ F z).toLinearMap.domRestrict (stiefelHorizontal z))

/-- The real linear map `N_z : (ℂⁿ)ˢ → ℂ^{s²} × ℂˢ` whose components are the derivatives at `z` of
the equations of the Stiefel manifold, and the products `⟨z_j, v_j⟩`. Its kernel is the horizontal
space `SymRestr.stiefelHorizontal z`. -/
def normalMap (z : Fin s → EuclideanSpace ℂ (Fin n)) :
    (Fin s → EuclideanSpace ℂ (Fin n)) →ₗ[ℝ] (RelationIndex s → ℂ) × (Fin s → ℂ) :=
  (fderiv ℝ stiefelRelation z).toLinearMap.prod ((radialMap z).restrictScalars ℝ)

/-- The **sign of a zero** `z` of `F` in the Stiefel manifold: the sign of the determinant of the
real linear map `v ↦ (DF(z) v, N_z v)` from `(ℂⁿ)ˢ` to `ℂ^ι × (ℂ^{s²} × ℂˢ)`, for the complex
orientations, where `N_z` is the map `SymRestr.normalMap z`.

This is the local sign of the section of `Fl_{n,s}` given by `F`. The kernel of `N_z` is the
horizontal space `H_z`, which is the tangent space of `Fl_{n,s}` at the class of `z`. If the zero is
nondegenerate, the map is bijective, so `N_z` is onto. The complex orientations of `(ℂⁿ)ˢ` and of
`ℂ^{s²} × ℂˢ` then define an orientation of `H_z`, and the sign is `1` if `DF(z) : H_z → ℂ^ι`
preserves the orientations and `-1` if not. This orientation of `H_z` is defined by `z` alone. It
depends continuously on `z`, and it is preserved by the torus, because its action on `(ℂⁿ)ˢ` and on
`ℂ^{s²} × ℂˢ` is complex linear and commutes with the maps `N_z`; compare
`SymRestr.stiefelSign_smul`. So it is an orientation of `Fl_{n,s}` which does not depend on `F`.
That the comparison of two maps `F` and `G` at a common zero involves only the derivatives on `H_z`
is `SymRestr.stiefelSign_eq_orientSign_mul`. -/
def stiefelSign (F : (Fin s → EuclideanSpace ℂ (Fin n)) → ι → ℂ)
    (z : Fin s → EuclideanSpace ℂ (Fin n)) : ℤ :=
  orientSign ((fderiv ℝ F z).toLinearMap.prod (normalMap z))

/-- The finite set `R` contains exactly one point of every torus orbit of zeros of `F` in the
Stiefel manifold. -/
structure IsStiefelTransversal (F : (Fin s → EuclideanSpace ℂ (Fin n)) → ι → ℂ)
    (R : Finset (Fin s → EuclideanSpace ℂ (Fin n))) : Prop where
  mem_stiefelFrames : ∀ z ∈ R, z ∈ stiefelFrames s n
  apply_eq_zero : ∀ z ∈ R, F z = 0
  exists_smul_mem : ∀ z ∈ stiefelFrames s n, F z = 0 → ∃ t : Fin s → Circle, t • z ∈ R
  smul_eq_self : ∀ z ∈ R, ∀ t : Fin s → Circle, t • z ∈ R → t • z = z

/-- The kernel of `N_z` is the horizontal space. -/
theorem ker_normalMap (z : Fin s → 𝔼 n) : LinearMap.ker (normalMap z) = stiefelHorizontal z := by
  ext v
  obtain ⟨A, hA, hAv⟩ := hasFDerivAt_stiefelRelation z
  rw [LinearMap.mem_ker, normalMap, Prod.ext_iff]
  change fderiv ℝ stiefelRelation z v = 0 ∧ radialMap z v = 0 ↔ _
  rw [hA.fderiv, hAv, mem_stiefelHorizontal, funext_iff, funext_iff]
  change _ ∧ (∀ j, ⟪z j, v j⟫_ℂ = 0) ↔ _
  refine and_congr_left fun h0 ↦ ⟨fun h ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun h q ↦ ?_⟩
  · rcases lt_trichotomy i j with h' | rfl | h'
    · exact h (.inr (.inl ⟨i, j, Finset.mem_Ioi.2 h'⟩))
    · exact h (.inl i)
    · refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
        (h (.inr (.inl ⟨j, i, Finset.mem_Ioi.2 h'⟩)))
      ring
  · have key (i j : Fin s) (h' : i < j) : ⟪z i, v j⟫_ℂ + ⟪v i, z j⟫_ℂ = 0 :=
      h (.inr (.inr ⟨i, j, Finset.mem_Ioi.2 h'⟩))
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact key i j h'
    · rw [h0 i, inner_eq_zero_symm.1 (h0 i), add_zero]
    · rw [← inner_conj_symm, ← inner_conj_symm (v i), add_comm, ← map_add, key j i h', map_zero]
  · rcases q with i | p | p
    exacts [h.1 i i, h.1 _ _, h.2 _ _]

theorem IsStiefelNondegenerateZero.eq_zero {F : (Fin s → 𝔼 n) → ι → ℂ} {z : Fin s → 𝔼 n}
    (h : IsStiefelNondegenerateZero F z) {v : Fin s → 𝔼 n} (hv : v ∈ stiefelHorizontal z)
    (h0 : fderiv ℝ F z v = 0) : v = 0 :=
  congrArg Subtype.val ((injective_iff_map_eq_zero _).1 h.2.1 ⟨v, hv⟩ h0)

/-- If two maps to `W₁` agree on the kernel of `N`, their products with `N` have the same sign. -/
theorem orientSign_prod_eq_of_ker {V W₁ W₂ : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [AddCommGroup W₁] [Module ℂ W₁] [Module ℝ W₁] [IsScalarTower ℝ ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [Module ℝ W₂] [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂] {A B : V →ₗ[ℝ] W₁} (N : V →ₗ[ℝ] W₂)
    (h : ∀ v ∈ LinearMap.ker N, A v = B v) : orientSign (A.prod N) = orientSign (B.prod N) := by
  have hle : LinearMap.ker N ≤ LinearMap.ker (A - B) := fun v hv ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, h v hv, sub_self]
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective ((LinearMap.ker N).liftQ N le_rfl)
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let M : W₂ →ₗ[ℝ] W₁ := (LinearMap.ker N).liftQ (A - B) hle ∘ₗ r
  have hM : A = B + M ∘ₗ N := by
    ext v
    have h1 : r (N v) = (LinearMap.ker N).mkQ v := LinearMap.congr_fun hr ((LinearMap.ker N).mkQ v)
    simp [M, h1]
  rw [hM, orientSign_add_comp_prod]

variable [Fintype ι]

/-- **Comparison of the signs of two maps at a common zero.** If `G` and `F` are two maps and `L` is
a real linear map of `ℂ^ι` with `DG(z) v = L (DF(z) v)` for all horizontal vectors `v`, that is, for
all tangent vectors of `Fl_{n,s}`, then the sign of `G` at `z` is the sign of the determinant of `L`
times the sign of `F` at `z`. So the signs are the local signs of sections for an orientation of
`Fl_{n,s}` which does not depend on the section. -/
theorem stiefelSign_eq_orientSign_mul {F G : (Fin s → 𝔼 n) → ι → ℂ} {z : Fin s → 𝔼 n}
    (hdim : finrank ℂ (Fin s → 𝔼 n) = finrank ℂ ((ι → ℂ) × (RelationIndex s → ℂ) × (Fin s → ℂ)))
    (L : (ι → ℂ) →ₗ[ℝ] (ι → ℂ))
    (h : ∀ v ∈ stiefelHorizontal z, fderiv ℝ G z v = L (fderiv ℝ F z v)) :
    stiefelSign G z = orientSign L * stiefelSign F z := by
  have h1 : orientSign (L.prodMap (LinearMap.id : (RelationIndex s → ℂ) × (Fin s → ℂ) →ₗ[ℝ] _)) =
      orientSign L := by
    rw [orientSign_prodMap rfl rfl, orientSign_id, mul_one]
  rw [stiefelSign, stiefelSign, ← h1, ← orientSign_comp hdim]
  exact orientSign_prod_eq_of_ker (A := (fderiv ℝ G z).toLinearMap)
    (B := L ∘ₗ (fderiv ℝ F z).toLinearMap) (normalMap z) fun v hv ↦ h v (ker_normalMap z ▸ hv)

/-- The sign of a zero depends only on the restriction of `F` to the Stiefel manifold. -/
theorem stiefelSign_congr {F G : (Fin s → 𝔼 n) → ι → ℂ} (h : ∀ z ∈ stiefelFrames s n, F z = G z)
    {z : Fin s → 𝔼 n} (hz : z ∈ stiefelFrames s n) (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) : stiefelSign F z = stiefelSign G z :=
  orientSign_prod_eq_of_ker _ fun _ hv ↦ fderiv_eq_of_eqOn_stiefelFrames h hz hF hG
    (mem_stiefelHorizontal.1 (ker_normalMap z ▸ hv)).1

/-! ### Dimensions -/

theorem two_mul_card_increasingPairs (s : ℕ) :
    2 * Fintype.card (IncreasingPairs s) = s * (s - 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ s - 1 - i), Finset.sum_range_reflect (fun i ↦ i),
    mul_comm, Finset.sum_range_id_mul_two]

theorem card_relationIndex (s : ℕ) : Fintype.card (RelationIndex s) = s * s := by
  have h := two_mul_card_increasingPairs s
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, ← two_mul, h]
  rcases s with _ | s
  · rfl
  · simp only [Nat.add_sub_cancel]
    ring

theorem card_sum_relationIndex (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1)) :
    Fintype.card (ι ⊕ RelationIndex s) = Fintype.card (Fin s) * (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : s + 1 + m - s - 1 = m := by omega
  have h2 : s + 1 + m - 1 = s + m := by omega
  rw [Fintype.card_sum, card_relationIndex, hcard, Fintype.card_fin, h1, h2]
  ring

theorem finrank_frames (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1)) :
    finrank ℂ (Fin s → 𝔼 n) = finrank ℂ ((ι → ℂ) × (RelationIndex s → ℂ) × (Fin s → ℂ)) := by
  have h := finrank_source (J := Fin s) (n := n) (by omega) (card_sum_relationIndex hn hcard)
  rw [h]
  simp only [finrank_prod, finrank_pi, Fintype.card_sum]
  ring

/-- The sign of a nondegenerate zero is `1` or `-1`. -/
theorem stiefelSign_eq_one_or_neg_one (hn : s + 1 ≤ n)
    (hcard : Fintype.card ι = s * (n - s - 1)) {F : (Fin s → 𝔼 n) → ι → ℂ} {z : Fin s → 𝔼 n}
    (h : IsStiefelNondegenerateZero F z) : stiefelSign F z = 1 ∨ stiefelSign F z = -1 := by
  have hdim := finrank_frames (n := n) hn hcard
  refine orientSign_eq_one_or_neg_one hdim ?_
  have h1 : Function.Injective ((fderiv ℝ F z).toLinearMap.prod (normalMap z)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hv' : v ∈ stiefelHorizontal z := ker_normalMap z ▸ congrArg Prod.snd hv
    exact h.eq_zero hv' (congrArg Prod.fst hv)
  have : FiniteDimensional ℝ (Fin s → 𝔼 n) := inferInstance
  refine ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1⟩
  rw [finrank_real_of_complex, finrank_real_of_complex, hdim]

/-! ### Reduction to the product of the spheres -/

/-- The equations of the Stiefel manifold and an equivariant extension of `F` form an equivariant
map on the product of the unit spheres. Its zeros are the zeros of `F` in the Stiefel manifold, with
the same signs. -/
theorem exists_extension_zeros (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    {w : ι → Fin s → ℤ} {F : (Fin s → 𝔼 n) → ι → ℂ} (hF : IsStiefelEquivariant w F)
    (hd : ∀ z ∈ stiefelFrames s n, ContDiffAt ℝ 1 F z) :
    ∃ G : (Fin s → 𝔼 n) → ι ⊕ RelationIndex s → ℂ,
      IsTorusEquivariant (Sum.elim w (relationWeight s)) G ∧ Differentiable ℝ G ∧
      (∀ z, z ∈ unitSpheres (Fin s) n ∧ G z = 0 ↔ z ∈ stiefelFrames s n ∧ F z = 0) ∧
      ∀ z ∈ stiefelFrames s n, zeroSign G z = stiefelSign F z ∧
        (IsStiefelNondegenerateZero F z → IsNondegenerateZero G z) := by
  obtain ⟨H, hH, hHd, hHF⟩ := exists_equivariant_extension hF hd
  let G : (Fin s → 𝔼 n) → ι ⊕ RelationIndex s → ℂ := fun z ↦ Sum.elim (H z) (stiefelRelation z)
  have hG0 (z : Fin s → 𝔼 n) :
      z ∈ unitSpheres (Fin s) n ∧ G z = 0 ↔ z ∈ stiefelFrames s n ∧ F z = 0 := by
    have h1 : G z = 0 ↔ H z = 0 ∧ stiefelRelation z = 0 := by
      simp only [G, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    rw [h1, mem_stiefelFrames_iff]
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨h2, h4⟩, (hHF z (mem_stiefelFrames_iff.2 ⟨h2, h4⟩)).symm.trans h3⟩
    · rintro ⟨⟨h2, h4⟩, h3⟩
      exact ⟨h2, (hHF z (mem_stiefelFrames_iff.2 ⟨h2, h4⟩)).trans h3, h4⟩
  have hdG (z : Fin s → 𝔼 n) : HasFDerivAt G (ContinuousLinearMap.pi (Sum.elim
      (fun l ↦ .proj l ∘L fderiv ℝ H z) fun q ↦ .proj q ∘L fderiv ℝ stiefelRelation z)) z := by
    obtain ⟨A, hA, -⟩ := hasFDerivAt_stiefelRelation z
    refine hasFDerivAt_pi.2 fun q ↦ ?_
    rcases q with l | q
    · exact hasFDerivAt_pi'.1 (hHd z).hasFDerivAt l
    · exact hasFDerivAt_pi'.1 hA.differentiableAt.hasFDerivAt q
  refine ⟨G, fun t z hz q ↦ ?_, fun z ↦ (hdG z).differentiableAt, hG0, fun z hz ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rcases q with l | q
    exacts [hH t z hz l, stiefelRelation_smul t z q]
  · rw [stiefelSign_congr (fun y hy ↦ (hHF y hy).symm) hz ((hd z hz).differentiableAt one_ne_zero)
      (hHd z), zeroSign, zeroMap_eq (hdG z), stiefelSign]
    let e : ((ι ⊕ RelationIndex s → ℂ) × (Fin s → ℂ)) ≃ₗ[ℂ]
        (ι → ℂ) × (RelationIndex s → ℂ) × (Fin s → ℂ) :=
      ((LinearEquiv.sumArrowLequivProdArrow ι (RelationIndex s) ℂ ℂ).prodCongr
        (.refl ℂ (Fin s → ℂ))).trans (.prodAssoc ℂ _ _ _)
    rw [← orientSign_comp_left e]
    rfl
  · have hz' := (hG0 z).2 ⟨hz, h.1⟩
    refine isNondegenerateZero_of_injective (finrank_source (by omega)
      (card_sum_relationIndex hn hcard)) hz'.2 fun v hv hv' ↦ ?_
    rw [(hdG z).fderiv] at hv'
    have h1 : fderiv ℝ H z v = 0 := funext fun l ↦ congrFun hv' (.inl l)
    have h2 : fderiv ℝ stiefelRelation z v = 0 := funext fun q ↦ congrFun hv' (.inr q)
    have h3 : v ∈ stiefelHorizontal z := by
      rw [← ker_normalMap]
      exact Prod.ext h2 (funext hv)
    rw [← fderiv_eq_of_eqOn_stiefelFrames (fun y hy ↦ (hHF y hy).symm) hz
      ((hd z hz).differentiableAt one_ne_zero) (hHd z) (mem_stiefelHorizontal.1 h3).1] at h1
    exact h.eq_zero h3 h1

/-- The sign is the same at all points of a torus orbit of zeros. -/
theorem stiefelSign_smul (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    {w : ι → Fin s → ℤ} {F : (Fin s → 𝔼 n) → ι → ℂ} (hF : IsStiefelEquivariant w F)
    (hd : ∀ z ∈ stiefelFrames s n, ContDiffAt ℝ 1 F z) {z : Fin s → 𝔼 n}
    (hz : z ∈ stiefelFrames s n) (h0 : F z = 0) (t : Fin s → Circle) :
    stiefelSign F (t • z) = stiefelSign F z := by
  obtain ⟨G, hG, hGd, hG0, hGs⟩ := exists_extension_zeros hn hcard hF hd
  have hz' := (hG0 z).2 ⟨hz, h0⟩
  rw [← (hGs z hz).1, ← (hGs _ (smul_mem_stiefelFrames t hz)).1]
  exact zeroSign_smul hG (fun z _ ↦ hGd z) hz'.1 hz'.2 t

omit [Fintype ι] in
theorem isStiefelTransversal_iff {F : (Fin s → 𝔼 n) → ι → ℂ}
    {G : (Fin s → 𝔼 n) → ι ⊕ RelationIndex s → ℂ}
    (h : ∀ z, z ∈ unitSpheres (Fin s) n ∧ G z = 0 ↔ z ∈ stiefelFrames s n ∧ F z = 0)
    {R : Finset (Fin s → 𝔼 n)} : IsStiefelTransversal F R ↔ IsZeroTransversal G R := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 (z) (hz : z ∈ R) := (h z).2 ⟨h1 z hz, h2 z hz⟩
    refine ⟨fun z hz ↦ (h5 z hz).1, fun z hz ↦ (h5 z hz).2, fun z hz hz' ↦ ?_, h4⟩
    exact h3 z ((h z).1 ⟨hz, hz'⟩).1 ((h z).1 ⟨hz, hz'⟩).2
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 (z) (hz : z ∈ R) := (h z).1 ⟨h1 z hz, h2 z hz⟩
    refine ⟨fun z hz ↦ (h5 z hz).1, fun z hz ↦ (h5 z hz).2, fun z hz hz' ↦ ?_, h4⟩
    exact h3 z ((h z).2 ⟨hz, hz'⟩).1 ((h z).2 ⟨hz, hz'⟩).2

/-! ### The formula -/

/-- The product `∏_{i<j} (x_j² - x_i²)`. -/
def squareDifferences (s : ℕ) (K : Type*) [CommRing K] : MvPolynomial (Fin s) K :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (X j ^ 2 - X i ^ 2)

/-- The product of the weights of the equations is `2ˢ ∏_i x_i ∏_{i<j} (x_j² - x_i²)`. -/
theorem prod_relationWeight (s : ℕ) :
    (∏ q, ∑ j, C (relationWeight s q j) * X j : MvPolynomial (Fin s) ℤ) =
      C (2 ^ s) * (∏ i, X i) * squareDifferences s ℤ := by
  have h1 (i : Fin s) : ∑ j, C ((Pi.single i 1 : Fin s → ℤ) j) * X j =
      (X i : MvPolynomial (Fin s) ℤ) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have ha (i i' : Fin s) : ∑ j, C ((Pi.single i 1 + Pi.single i' 1 : Fin s → ℤ) j) * X j =
      (X i + X i' : MvPolynomial (Fin s) ℤ) := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, h1]
  have hb (i i' : Fin s) : ∑ j, C ((Pi.single i 1 - Pi.single i' 1 : Fin s → ℤ) j) * X j =
      (X i - X i' : MvPolynomial (Fin s) ℤ) := by
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h1]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [relationWeight, Sum.elim_inl, Sum.elim_inr, ha, hb]
  rw [← Finset.prod_mul_distrib, Fintype.prod_sigma, squareDifferences]
  congr 1
  · simp_rw [← two_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
    rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_coe_sort (Finset.Ioi i)]
    exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- The coefficient of `∏_j x_j^{n-1}` in the product with all weights of the equations. -/
theorem coeff_mul_prod_relationWeight (hn : s + 1 ≤ n) (P : MvPolynomial (Fin s) ℤ)
    {m m' : Fin s →₀ ℕ} (hm : ∀ j, m j = n - 2) (hm' : ∀ j, m' j = n - 1) :
    (P * ∏ q, ∑ j, C (relationWeight s q j) * X j).coeff m' =
      2 ^ s * (P * squareDifferences s ℤ).coeff m := by
  let u : Fin s →₀ ℕ := ∑ i, Finsupp.single i 1
  have hu (j : Fin s) : u j = 1 := by
    simp [u, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hX : (∏ i, X i : MvPolynomial (Fin s) ℤ) = monomial u 1 := by
    simp only [X, u, monomial_sum_one]
  have h1 : m' = m + u := Finsupp.ext fun j ↦ by
    rw [Finsupp.add_apply, hu, hm, hm']
    have := j.pos
    omega
  rw [prod_relationWeight, hX, show P * (C (2 ^ s) * monomial u 1 * squareDifferences s ℤ) =
    C (2 ^ s) * (P * squareDifferences s ℤ * monomial u 1) by ring, coeff_C_mul, h1,
    coeff_mul_monomial, mul_one]

/-- **Lemma 2.2(ii)** as a signed count. Let `F` be a map from the Stiefel manifold `V_{2s}(ℝⁿ)` to
`ℂ^ι`, `|ι| = s (n - s - 1)`, with `F_l (t z) = t^{w_l} F_l (z)` for `t` in the torus `(S¹)ˢ`, that
is, a section of the sum of the complex line bundles with the first Chern classes `⟨w_l, x⟩` over
`Fl_{n,s}`. Let `F` be continuously differentiable, with nondegenerate zeros. Then it has only
finitely many orbits of zeros, and the sum of their signs, which is the integral of the Euler class
`∏_l ⟨w_l, x⟩` over `Fl_{n,s}`, is

`2ˢ [x₁^{n-2} ⋯ x_s^{n-2}] ∏_l ⟨w_l, x⟩ ∏_{i<j} (x_j² - x_i²)`.

The orientation of `Fl_{n,s}` is the one described at `SymRestr.stiefelSign`. For the other
orientation the sign of the right side changes. If the classes `x_j` are replaced by `-x_j`, it
changes by the factor `(-1)^{s (n - s - 1)}`, which also depends only on `n` and `s`. -/
theorem lemma_2_2_ii (hn : s + 1 ≤ n) (hcard : Fintype.card ι = s * (n - s - 1))
    {w : ι → Fin s → ℤ} {F : (Fin s → 𝔼 n) → ι → ℂ} (hF : IsStiefelEquivariant w F)
    (hd : ∀ z ∈ stiefelFrames s n, ContDiffAt ℝ 1 F z)
    (h0 : ∀ z ∈ stiefelFrames s n, F z = 0 → IsStiefelNondegenerateZero F z) :
    (∃ R, IsStiefelTransversal F R) ∧ ∀ R, IsStiefelTransversal F R →
      ∀ m : Fin s →₀ ℕ, (∀ j, m j = n - 2) → ∑ z ∈ R, stiefelSign F z =
        2 ^ s * ((∏ l, ∑ j, C (w l j) * X j) * ∏ i, ∏ j ∈ Finset.Ioi i, (X j ^ 2 - X i ^ 2) :
          MvPolynomial (Fin s) ℤ).coeff m := by
  obtain ⟨G, hG, hGd, hG0, hGs⟩ := exists_extension_zeros hn hcard hF hd
  have hcard' := card_sum_relationIndex hn hcard
  have h0' (z) (hz : z ∈ unitSpheres (Fin s) n) (hz' : G z = 0) : IsNondegenerateZero G z :=
    have h := (hG0 z).1 ⟨hz, hz'⟩
    (hGs z h.1).2 (h0 z h.1 h.2)
  refine ⟨?_, fun R hR m hm ↦ ?_⟩
  · obtain ⟨R, hR⟩ := exists_isZeroTransversal (by omega) hcard' hG (fun z _ ↦ hGd z) h0'
    exact ⟨R, (isStiefelTransversal_iff hG0).2 hR⟩
  · rw [Finset.sum_congr rfl fun z hz ↦ (hGs z (hR.mem_stiefelFrames z hz)).1.symm]
    rw [sum_zeroSign_eq_coeff (by omega) hcard' hG (fun z _ ↦ hGd z) h0'
      ((isStiefelTransversal_iff hG0).1 hR) (m := Finsupp.equivFunOnFinite.symm fun _ ↦ n - 1)
      fun _ ↦ rfl, Fintype.prod_sum_type]
    exact coeff_mul_prod_relationWeight hn _ hm fun _ ↦ rfl

/-- **Formula (2.2)** as a signed count: for `s = 2` and `n ≥ 4` the signed number of the zero
orbits of a map as in `SymRestr.lemma_2_2_ii` is

`4 ([x^{n-2} y^{n-4}] P - [x^{n-4} y^{n-2}] P)`, where `P = ∏_l (w_{l,1} x + w_{l,2} y)`. -/
theorem formula_2_3 (hn : 4 ≤ n) (hcard : Fintype.card ι = 2 * (n - 3))
    {w : ι → Fin 2 → ℤ} {F : (Fin 2 → 𝔼 n) → ι → ℂ} (hF : IsStiefelEquivariant w F)
    (hd : ∀ z ∈ stiefelFrames 2 n, ContDiffAt ℝ 1 F z)
    (h0 : ∀ z ∈ stiefelFrames 2 n, F z = 0 → IsStiefelNondegenerateZero F z) :
    (∃ R, IsStiefelTransversal F R) ∧ ∀ R, IsStiefelTransversal F R →
      ∑ z ∈ R, stiefelSign F z =
        4 * ((∏ l, (C (w l 0) * X 0 + C (w l 1) * X 1) : MvPolynomial (Fin 2) ℤ).coeff
            (Finsupp.single 0 (n - 2) + Finsupp.single 1 (n - 4)) -
          (∏ l, (C (w l 0) * X 0 + C (w l 1) * X 1) : MvPolynomial (Fin 2) ℤ).coeff
            (Finsupp.single 0 (n - 4) + Finsupp.single 1 (n - 2))) := by
  obtain ⟨h1, h2⟩ := lemma_2_2_ii (s := 2) (by omega) (by rw [hcard]; rfl) hF hd h0
  refine ⟨h1, fun R hR ↦ ?_⟩
  let u (i : Fin 2) : Fin 2 →₀ ℕ := Finsupp.single i 2
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 (n - 2) + Finsupp.single 1 (n - 4)
  let b : Fin 2 →₀ ℕ := Finsupp.single 0 (n - 4) + Finsupp.single 1 (n - 2)
  have hab : a + u 1 = b + u 0 := by
    ext j
    fin_cases j <;> simp [a, b, u] <;> omega
  have hX (i : Fin 2) : (X i ^ 2 : MvPolynomial (Fin 2) ℤ) = monomial (u i) 1 := X_pow_eq_monomial
  have hI : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hI' : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [h2 R hR (a + u 1) fun j ↦ by fin_cases j <;> simp [a, u]; omega]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, hI, hI', Finset.prod_singleton,
    Finset.prod_empty, mul_one, mul_sub, hX, coeff_sub, coeff_mul_monomial]
  rw [hab, coeff_mul_monomial, mul_one]
  rfl

end SymRestr
