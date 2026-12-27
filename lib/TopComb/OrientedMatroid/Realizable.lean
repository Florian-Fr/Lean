module

public import TopComb.OrientedMatroid.ConformalDecomposition
public import TopComb.PseudosphereArrangements.SignedIsomorphisms

/-!
# Minors of vector configurations and realizable oriented matroids

The circuits, vectors, cocircuits and covectors of a deletion and of a contraction of an oriented
matroid are described by those of the oriented matroid. The contraction of a set `A` of elements of
the oriented matroid of a vector configuration belongs to the projection of the other vectors along
the span of the vectors of `A`. An oriented matroid is *realizable* over an ordered field if it is
the oriented matroid of a vector configuration; this property is invariant under duality, minors,
relabeling and reorientation.

## Main definitions

* `OrientedMatroid.IsRealizable K M`: `M` is the oriented matroid of a family of vectors in some
  `K ^ r`.

## Main results

* `OrientedMatroid.cocircuits_delete`, `OrientedMatroid.circuits_delete`,
  `OrientedMatroid.vectors_delete`, `OrientedMatroid.cocircuits_contract`,
  `OrientedMatroid.circuits_contract`, `OrientedMatroid.vectors_contract`: the minors.
* `OrientedMatroid.contract_ofVectors`: contraction of a configuration as a projection, and
  `OrientedMatroid.contract_singleton_ofVectors` for the projection of the vectors along one of them
  to a hyperplane.
* `OrientedMatroid.IsRealizable.dual`, `OrientedMatroid.IsRealizable.delete`,
  `OrientedMatroid.IsRealizable.contract`, `OrientedMatroid.IsSignedIso.isRealizable_iff`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 6.3 and 7.4.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb.OrientedMatroid

open SignVector VectorConfiguration Module

/-! ### The four families of a minor -/

section Minors

variable {E : Type*} {M : OrientedMatroid E} {A : Set E}

/-- The cocircuits of a deletion are the minimal ones among the nonzero restrictions of the
cocircuits. -/
theorem cocircuits_delete [Finite E] (M : OrientedMatroid E) (A : Set E) :
    (M.delete A).cocircuits = minimalNonzero ((· ∘ ((↑) : ↥Aᶜ → E)) '' M.cocircuits) := by
  -- below every nonzero covector of the deletion there is the restriction of a cocircuit
  have key : ∀ Z ∈ (M.delete A).covectors, Z ≠ 0 →
      ∃ C ∈ M.cocircuits, C ∘ ((↑) : ↥Aᶜ → E) ≤ₛ Z ∧ C ∘ ((↑) : ↥Aᶜ → E) ≠ 0 := by
    rintro _ ⟨Y, hY, rfl⟩ h0
    obtain ⟨e, he⟩ := Function.ne_iff.1 h0
    obtain ⟨C, hC, h1, h2⟩ := exists_cocircuit_conforms hY he
    exact ⟨C, hC, fun e he => h1 e he, Function.ne_iff.2 ⟨e, fun h => he (h2.symm.trans h)⟩⟩
  ext X
  constructor
  · rintro ⟨hX, h0, h1⟩
    obtain ⟨C, hC, h2, h3⟩ := key X hX h0
    refine ⟨⟨C, hC, h1 _ ⟨C, hC.1, rfl⟩ h3 h2⟩, h0, ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    exact h1 _ ⟨D, hD.1, rfl⟩
  · rintro ⟨⟨C, hC, rfl⟩, h0, h1⟩
    refine ⟨⟨C, hC.1, rfl⟩, h0, fun Z hZ hZ0 hZC => hZC.antisymm ?_⟩
    obtain ⟨D, hD, h2, h3⟩ := key Z hZ hZ0
    exact h1 _ ⟨D, hD, rfl⟩ h3 (h2.trans hZC) ▸ h2

/-- The cocircuits of a contraction are the restrictions of the cocircuits that vanish on the
contracted set. -/
theorem cocircuits_contract (M : OrientedMatroid E) (A : Set E) :
    (M.contract A).cocircuits =
      (· ∘ ((↑) : ↥Aᶜ → E)) '' {C | C ∈ M.cocircuits ∧ ∀ e ∈ A, C e = 0} := by
  have hne : ∀ {Y : E → SignType}, (∀ e ∈ A, Y e = 0) → Y ≠ 0 → Y ∘ ((↑) : ↥Aᶜ → E) ≠ 0 := by
    intro Y hA h0 h
    exact h0 (funext fun e => by
      by_cases he : e ∈ A
      · exact hA e he
      · exact congrFun h ⟨e, he⟩)
  have hext : ∀ {Y Z : E → SignType}, (∀ e ∈ A, Y e = 0) → (∀ e ∈ A, Z e = 0) →
      Y ∘ ((↑) : ↥Aᶜ → E) = Z ∘ ((↑) : ↥Aᶜ → E) → Y = Z := by
    intro Y Z hY hZ h
    funext e
    by_cases he : e ∈ A
    · rw [hY e he, hZ e he]
    · exact congrFun h ⟨e, he⟩
  ext X
  constructor
  · rintro ⟨hX, h0, h1⟩
    obtain ⟨Y, hY, hA, rfl⟩ := mem_covectors_contract.1 hX
    refine ⟨Y, ⟨⟨hY, fun h => h0 (h ▸ rfl), fun Z hZ hZ0 hZY => ?_⟩, hA⟩, rfl⟩
    have hZA : ∀ e ∈ A, Z e = 0 := fun e he => hZY.zeros_subset (hA e he)
    exact hext hZA hA (h1 _ (mem_covectors_contract.2 ⟨Z, hZ, hZA, rfl⟩) (hne hZA hZ0)
      fun e he => hZY e he)
  · rintro ⟨C, ⟨hC, hA⟩, rfl⟩
    refine ⟨mem_covectors_contract.2 ⟨C, hC.1, hA, rfl⟩, hne hA hC.2.1, fun Z hZ hZ0 hZC => ?_⟩
    obtain ⟨Y, hY, hYA, rfl⟩ := mem_covectors_contract.1 hZ
    rw [hC.2.2 Y hY (fun h => hZ0 (h ▸ rfl)) fun e he => ?_]
    by_cases heA : e ∈ A
    · exact absurd (hYA e heA) he
    · exact hZC ⟨e, heA⟩ he

/-- The vectors of a deletion are the restrictions of the vectors that vanish on the deleted set. -/
theorem vectors_delete [Finite E] (M : OrientedMatroid E) (A : Set E) :
    (M.delete A).vectors =
      (· ∘ ((↑) : ↥Aᶜ → E)) '' {Y | Y ∈ M.vectors ∧ ∀ e ∈ A, Y e = 0} := by
  rw [← covectors_dual, dual_delete]
  ext X
  rw [mem_covectors_contract]
  simp only [Set.mem_image, Set.mem_ofPred_eq, covectors_dual, and_assoc]

/-- The vectors of a contraction are the restrictions of the vectors. -/
theorem vectors_contract [Finite E] (M : OrientedMatroid E) (A : Set E) :
    (M.contract A).vectors = (· ∘ ((↑) : ↥Aᶜ → E)) '' M.vectors := by
  rw [← covectors_dual, dual_contract]
  rfl

/-- The circuits of a deletion are the restrictions of the circuits that vanish on the deleted
set. -/
theorem circuits_delete [Finite E] (M : OrientedMatroid E) (A : Set E) :
    (M.delete A).circuits =
      (· ∘ ((↑) : ↥Aᶜ → E)) '' {C | C ∈ M.circuits ∧ ∀ e ∈ A, C e = 0} := by
  rw [← cocircuits_dual, dual_delete, cocircuits_contract, cocircuits_dual]

/-- The circuits of a contraction are the minimal ones among the nonzero restrictions of the
circuits. -/
theorem circuits_contract [Finite E] (M : OrientedMatroid E) (A : Set E) :
    (M.contract A).circuits = minimalNonzero ((· ∘ ((↑) : ↥Aᶜ → E)) '' M.circuits) := by
  rw [← cocircuits_dual, dual_contract, cocircuits_delete, cocircuits_dual]

end Minors

/-! ### Contractions of configurations -/

section Contraction

variable {E K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] [Finite E]

/-- **Contraction is projection**: if the kernel of a linear map `L` is the span of the vectors of
`A`, then the images of the other vectors under `L` have the oriented matroid that is the
contraction of `A`. -/
theorem contract_ofVectors_of_ker (v : E → V) (A : Set E) {L : V →ₗ[K] W}
    (hL : LinearMap.ker L = Submodule.span K (v '' A)) :
    (ofVectors K v).contract A = ofVectors K fun e : ↥Aᶜ => L (v e) := by
  ext X
  rw [mem_covectors_contract, mem_covectors_ofVectors]
  constructor
  · rintro ⟨Y, ⟨f, hf⟩, hA, rfl⟩
    have h : f ∈ (LinearMap.ker L).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator, hL]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨e, he, rfl⟩ := hx
        rw [← sign_eq_zero_iff, hf, hA e he]
      | zero => exact map_zero f
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.mem_range] at h
    obtain ⟨g, rfl⟩ := h
    exact ⟨g, fun e => hf e⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun e => SignType.sign (g (L (v e))), ⟨g ∘ₗ L, fun _ => rfl⟩, fun e he => ?_,
      funext hg⟩
    have h : v e ∈ LinearMap.ker L := hL ▸ Submodule.subset_span ⟨e, he, rfl⟩
    change SignType.sign (g (L (v e))) = 0
    rw [LinearMap.mem_ker.1 h, map_zero, sign_zero]

/-- The contraction of a set `A` in the oriented matroid of a configuration is the oriented matroid
of the other vectors in the quotient by the span of the vectors of `A`. -/
theorem contract_ofVectors (v : E → V) (A : Set E) :
    (ofVectors K v).contract A =
      ofVectors K fun e : ↥Aᶜ => (Submodule.span K (v '' A)).mkQ (v e) :=
  contract_ofVectors_of_ker v A (Submodule.ker_mkQ _)

/-- **Contraction of one element** (G. M. Ziegler, *Lectures on Polytopes*, Proposition 6.12): if
the functional `c` is not zero at `v i`, then the projections of the other vectors along `v i` to
the hyperplane `c = 0` have the oriented matroid that is the contraction of `i`. -/
theorem contract_singleton_ofVectors (v : E → V) (i : E) {c : V →ₗ[K] K} (hc : c (v i) ≠ 0) :
    (ofVectors K v).contract {i} =
      ofVectors K fun j : ↥({i}ᶜ : Set E) => v j - (c (v j) / c (v i)) • v i := by
  let L : V →ₗ[K] V := LinearMap.id - ((c (v i))⁻¹ • c).smulRight (v i)
  have hL : ∀ x, L x = x - (c x / c (v i)) • v i := fun x => by
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [contract_ofVectors_of_ker v {i} (L := L)]
  · simp only [hL]
  · ext x
    rw [LinearMap.mem_ker, hL, Set.image_singleton, Submodule.mem_span_singleton, sub_eq_zero]
    constructor
    · exact fun h => ⟨_, h.symm⟩
    · rintro ⟨a, rfl⟩
      rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hc]

/-- The contraction of an element with `v i = 0` is the deletion of it. -/
theorem contract_singleton_ofVectors_of_eq_zero (v : E → V) (i : E) (hi : v i = 0) :
    (ofVectors K v).contract {i} = ofVectors K fun j : ↥({i}ᶜ : Set E) => v j :=
  contract_ofVectors_of_ker v {i} (L := LinearMap.id) (by simp [hi])

/-- The deletion of a set of elements in the oriented matroid of a configuration. -/
theorem delete_ofVectors (v : E → V) (A : Set E) :
    (ofVectors K v).delete A = ofVectors K fun e : ↥Aᶜ => v e := restrict_ofVectors v _

end Contraction

/-! ### Realizable oriented matroids -/

section Realizable

variable {E F : Type*} [Finite E] [Finite F]

/-- An oriented matroid is realizable over the ordered field `K` if it is the oriented matroid of a
family of vectors in some `K ^ r` (G. M. Ziegler, *Lectures on Polytopes*, Definitions 6.5 and
7.27). -/
def IsRealizable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : OrientedMatroid E) : Prop :=
  ∃ (r : ℕ) (v : E → Fin r → K), M = ofVectors K v

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : OrientedMatroid E}
  {N : OrientedMatroid F}

/-- The oriented matroid of a subspace is realized by a spanning family in a space whose dimension
is the rank. -/
theorem exists_ofSubmodule_eq (U : Submodule K (E → K)) :
    ∃ v : E → Fin (finrank K U) → K, Submodule.span K (Set.range v) = ⊤ ∧
      ofSubmodule U = ofVectors K v := by
  let L : Dual K U ≃ₗ[K] (Fin (finrank K U) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq, finrank_fin_fun])
  refine ⟨L ∘ coordinates U, ?_, ofVectors_congr (values_comp (coordinates U) L.injective).symm⟩
  rw [Set.range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span, span_coordinates,
    Submodule.map_top, LinearEquiv.range]

theorem isRealizable_ofSubmodule (U : Submodule K (E → K)) : (ofSubmodule U).IsRealizable K := by
  obtain ⟨v, -, h⟩ := exists_ofSubmodule_eq U
  exact ⟨_, v, h⟩

/-- The oriented matroid of a configuration in any vector space is realizable. -/
theorem isRealizable_ofVectors {V : Type*} [AddCommGroup V] [Module K V] (v : E → V) :
    (ofVectors K v).IsRealizable K := by
  rw [ofVectors_eq_ofSubmodule]
  exact isRealizable_ofSubmodule _

/-- The realizable oriented matroids are those of the subspaces of `E → K`. -/
theorem isRealizable_iff_exists_submodule :
    M.IsRealizable K ↔ ∃ U : Submodule K (E → K), M = ofSubmodule U :=
  ⟨fun ⟨_, v, h⟩ => ⟨values K v, h.trans (ofVectors_eq_ofSubmodule v)⟩,
    fun ⟨U, h⟩ => h ▸ isRealizable_ofSubmodule U⟩

/-- A realizable oriented matroid of rank `r` is realized by a spanning family in `K ^ r`. -/
theorem IsRealizable.exists_span_eq_top (h : M.IsRealizable K) :
    ∃ v : E → Fin M.rank → K, Submodule.span K (Set.range v) = ⊤ ∧ M = ofVectors K v := by
  obtain ⟨U, rfl⟩ := isRealizable_iff_exists_submodule.1 h
  rw [rank_ofSubmodule]
  exact exists_ofSubmodule_eq U

/-- The dual of a realizable oriented matroid is realizable. -/
theorem IsRealizable.dual (h : M.IsRealizable K) : M.dual.IsRealizable K := by
  have := Fintype.ofFinite E
  obtain ⟨U, rfl⟩ := isRealizable_iff_exists_submodule.1 h
  exact dual_ofSubmodule U ▸ isRealizable_ofSubmodule _

theorem isRealizable_dual_iff : M.dual.IsRealizable K ↔ M.IsRealizable K :=
  ⟨fun h => by simpa using h.dual, IsRealizable.dual⟩

theorem IsRealizable.restrict (h : M.IsRealizable K) (f : F → E) :
    (M.restrict f).IsRealizable K := by
  obtain ⟨r, v, rfl⟩ := h
  exact ⟨r, v ∘ f, restrict_ofVectors v f⟩

theorem IsRealizable.delete (h : M.IsRealizable K) (A : Set E) : (M.delete A).IsRealizable K :=
  h.restrict _

theorem IsRealizable.contract (h : M.IsRealizable K) (A : Set E) :
    (M.contract A).IsRealizable K := by
  rw [← isRealizable_dual_iff, dual_contract]
  exact h.dual.delete A

/-- A configuration `w` that is relabeled and reoriented. -/
theorem isSignedIso_ofVectors {V : Type*} [AddCommGroup V] [Module K V] (π : E ≃ F) (ε : E → ℤˣ)
    (w : F → V) :
    IsSignedIso (ofVectors K fun e => ((ε e : ℤ) : K) • w (π e)) (ofVectors K w) π ε := by
  have h : ∀ (u : ℤˣ) (a : K),
      SignType.sign (((u : ℤ) : K) * a) = SignType.sign (u : ℤ) * SignType.sign a := by
    intro u a
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Left.sign_neg]
  intro X
  rw [mem_covectors_ofVectors, mem_covectors_ofVectors]
  refine exists_congr fun f => ?_
  have h1 : ∀ e, SignType.sign (f (((ε e : ℤ) : K) • w (π e))) = twist π ε X e ↔
      SignType.sign (f (w (π e))) = X (π e) := fun e => by
    rw [map_smul, smul_eq_mul, h, twist]
    generalize SignType.sign (f (w (π e))) = a
    generalize X (π e) = b
    generalize ε e = u
    revert u a b
    decide
  simp only [h1]
  exact π.forall_congr_left.trans (by simp)

/-- **Realizability does not depend on the labels and on the orientations of the elements.** -/
theorem IsSignedIso.isRealizable_iff {π : E ≃ F} {ε : E → ℤˣ} (h : IsSignedIso M N π ε) :
    M.IsRealizable K ↔ N.IsRealizable K := by
  constructor
  · rintro ⟨r, v, rfl⟩
    refine ⟨r, fun j => ((ε (π.symm j) : ℤ) : K) • v (π.symm j), OrientedMatroid.ext ?_⟩
    ext X
    rw [← h X]
    have h1 := isSignedIso_ofVectors (K := K) π ε fun j =>
      ((ε (π.symm j) : ℤ) : K) • v (π.symm j)
    rw [← h1 X]
    refine Set.ext_iff.1 (congrArg covectors ?_) _
    refine congrArg _ (funext fun e => ?_)
    rw [π.symm_apply_apply, smul_smul, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
      one_smul]
  · rintro ⟨r, w, rfl⟩
    refine ⟨r, fun e => ((ε e : ℤ) : K) • w (π e), OrientedMatroid.ext ?_⟩
    ext X
    obtain ⟨Y, rfl⟩ := twist_surjective π ε X
    rw [h Y, isSignedIso_ofVectors π ε w Y]

omit [Finite E] in
theorem IsSignedIso.refl (M : OrientedMatroid E) : IsSignedIso M M (Equiv.refl E) 1 := fun X => by
  rw [show twist (Equiv.refl E) 1 X = X from funext fun e => by simp [twist]]

omit [Finite E] [Finite F] in
theorem IsSignedIso.symm {π : E ≃ F} {ε : E → ℤˣ} (h : IsSignedIso M N π ε) :
    IsSignedIso N M π.symm (ε ∘ π.symm) := fun X => by
  rw [← h]
  refine iff_of_eq (congrArg (· ∈ M.covectors) (funext fun e => ?_))
  simp only [twist, Function.comp_apply, π.symm_apply_apply]
  generalize ε e = u
  generalize X e = a
  revert u a
  decide

omit [Finite E] [Finite F] in
theorem IsSignedIso.trans {G : Type*} {N' : OrientedMatroid G} {π : E ≃ F} {ε : E → ℤˣ} {ρ : F ≃ G}
    {δ : F → ℤˣ} (h : IsSignedIso M N π ε) (h' : IsSignedIso N N' ρ δ) :
    IsSignedIso M N' (π.trans ρ) fun e => ε e * δ (π e) := fun X => by
  rw [← h', ← h]
  refine iff_of_eq (congrArg (· ∈ M.covectors) (funext fun e => ?_))
  simp only [twist, Equiv.trans_apply]
  generalize ε e = u
  generalize δ (π e) = u'
  generalize X (ρ (π e)) = a
  revert u u' a
  decide

end Realizable

end TopComb.OrientedMatroid
