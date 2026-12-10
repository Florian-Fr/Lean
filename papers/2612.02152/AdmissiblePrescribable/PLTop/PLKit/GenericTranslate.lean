module

public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# Generic translates cut dimension by the codimension (lemma GT)

Let `T ⊆ E × F` have dimension `≤ s` and let `Γ ⊆ E` have dimension `≤ k`. For a generic
translation `v ∈ E`, the points of `T` lying over `Γ + v` form a set of dimension
`≤ s - (dim E - k)`.

The proof works one affine subspace `A` of the cover of `T` and one `Π` of the cover of `Γ` at a
time. Let `S` be the projection of `A` to `E`.
* If `dir S ⊔ dir Π = ⊤`, the set lies in an affine subspace with direction
  `dir A ⊓ (dir Π × F)`. That subspace has dimension `dim A + dim Pi - dim E`, for every `v`.
* Otherwise a nonempty intersection forces `v` into `S - Π`, an affine subspace of direction
  `dir S ⊔ dir Π ≠ ⊤`, which a generic `v` avoids.

This is the engine of clause 3♭ of C1♭: the tuple sets of the surgered sheet near the new
intersection are the points of a set `T̃` over a generic translate of the U-turn.
-/

noncomputable section

open Set Filter Module

namespace AdmissiblePrescribable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- `dir A ⊓ (P × F)` has dimension `≤ dim A + dim P - dim E` when the projection of `dir A`
together with `P` spans `E`. -/
theorem finrank_inf_comap_fst_le (V : Submodule ℝ (E × F)) (P : Submodule ℝ E)
    (hspan : V.map (LinearMap.fst ℝ E F) ⊔ P = ⊤) :
    (finrank ℝ ↥(V ⊓ P.comap (LinearMap.fst ℝ E F)) : ℤ) + finrank ℝ E ≤
      finrank ℝ V + finrank ℝ P := by
  set B := P.comap (LinearMap.fst ℝ E F)
  -- `V ⊔ B = ⊤`
  have htop : V ⊔ B = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hz : z.1 ∈ V.map (LinearMap.fst ℝ E F) ⊔ P := hspan ▸ Submodule.mem_top
    obtain ⟨x, hx, π, hπ, hxπ⟩ := Submodule.mem_sup.1 hz
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
    refine Submodule.mem_sup.2 ⟨a, ha, (π, z.2 - a.2), ?_, ?_⟩
    · simpa [B] using hπ
    · ext
      · simpa using hxπ
      · simp
  -- `dim B ≤ dim P + dim F`, by rank-nullity for the first projection on `B`
  have hB : finrank ℝ B ≤ finrank ℝ P + finrank ℝ F := by
    let f : B →ₗ[ℝ] E := (LinearMap.fst ℝ E F).domRestrict B
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : finrank ℝ (LinearMap.range f) ≤ finrank ℝ P := by
      refine Submodule.finrank_mono (s := LinearMap.range f) (t := P) ?_
      rintro _ ⟨b, rfl⟩
      exact b.2
    have h3 : finrank ℝ (LinearMap.ker f) ≤ finrank ℝ F := by
      refine LinearMap.finrank_le_finrank_of_injective
        (f := (LinearMap.snd ℝ E F) ∘ₗ B.subtype ∘ₗ (LinearMap.ker f).subtype) ?_
      rintro ⟨⟨z, hzB⟩, hz⟩ ⟨⟨z', hz'B⟩, hz'⟩ h
      have hz0 : z.1 = 0 := by simpa [f] using hz
      have hz'0 : z'.1 = 0 := by simpa [f] using hz'
      have h2 : z.2 = z'.2 := by simpa using h
      ext
      · rw [hz0, hz'0]
      · exact h2
    omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V B
  rw [htop, finrank_top, finrank_prod] at hsum
  have hsum' : (finrank ℝ ↥(V ⊓ B) : ℤ) + (finrank ℝ E + finrank ℝ F) =
      finrank ℝ V + finrank ℝ B := by exact_mod_cast (by omega : _)
  omega

/-- The transverse case of GT: if the projection of `dir A` and `dir Π` span `E`, the points of
`A` over `Π + v` lie in an affine subspace of dimension `≤ dim A + dim Π - dim E`, for every `v`. -/
theorem dimLE_affine_over_of_sup_eq_top (A : AffineSubspace ℝ (E × F))
    (Pi : AffineSubspace ℝ E) {s k : ℤ} (hA : (finrank ℝ A.direction : ℤ) ≤ s)
    (hPi : (finrank ℝ Pi.direction : ℤ) ≤ k)
    (hspan : A.direction.map (LinearMap.fst ℝ E F) ⊔ Pi.direction = ⊤) (v : E) :
    DimLE {z : E × F | z ∈ A ∧ z.1 - v ∈ Pi} (s - (finrank ℝ E - k)) := by
  rcases Set.eq_empty_or_nonempty {z : E × F | z ∈ A ∧ z.1 - v ∈ Pi} with h | ⟨z₀, hz₀A, hz₀Pi⟩
  · rw [h]
    exact dimLE_empty _
  refine dimLE_of_subset (P := AffineSubspace.mk' z₀
    (A.direction ⊓ Pi.direction.comap (LinearMap.fst ℝ E F))) ?_ ?_
  · rintro z ⟨hzA, hzPi⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_inf]
    refine ⟨AffineSubspace.vsub_mem_direction hzA hz₀A, ?_⟩
    have := AffineSubspace.vsub_mem_direction hzPi hz₀Pi
    simpa [vsub_eq_sub, sub_sub_sub_cancel_right] using this
  · rw [AffineSubspace.direction_mk']
    have := finrank_inf_comap_fst_le A.direction Pi.direction hspan
    omega

/-- **GT for one pair of affine subspaces.** For a generic translation `v`, the points of `A`
over `Π + v` lie in an affine subspace of dimension `≤ dim A + dim Pi - dim E`. -/
theorem eventually_dimLE_affine_over_translate (A : AffineSubspace ℝ (E × F))
    (Pi : AffineSubspace ℝ E) {s k : ℤ} (hA : (finrank ℝ A.direction : ℤ) ≤ s)
    (hPi : (finrank ℝ Pi.direction : ℤ) ≤ k) :
    ∀ᶠ v in genericFilter E,
      DimLE {z : E × F | z ∈ A ∧ z.1 - v ∈ Pi} (s - (finrank ℝ E - k)) := by
  by_cases hspan : A.direction.map (LinearMap.fst ℝ E F) ⊔ Pi.direction = ⊤
  · exact Filter.Eventually.of_forall (dimLE_affine_over_of_sup_eq_top A Pi hA hPi hspan)
  · -- degenerate case: a nonempty intersection puts `v` in a proper affine subspace
    rcases (A : Set (E × F)).eq_empty_or_nonempty with hAe | ⟨z₀, hz₀⟩
    · refine Filter.Eventually.of_forall fun v => ?_
      convert dimLE_empty (E := E × F) _ using 1
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hz
      exact absurd (show z ∈ (A : Set (E × F)) from hz) (by rw [hAe]; exact id)
    rcases (Pi : Set E).eq_empty_or_nonempty with hPie | ⟨π₀, hπ₀⟩
    · refine Filter.Eventually.of_forall fun v => ?_
      convert dimLE_empty (E := E × F) _ using 1
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ hz
      exact absurd (show z.1 - v ∈ (Pi : Set E) from hz) (by rw [hPie]; exact id)
    filter_upwards [eventually_genericFilter_not_mem (AffineSubspace.mk' (z₀.1 - π₀)
      (A.direction.map (LinearMap.fst ℝ E F) ⊔ Pi.direction))
      (by rwa [AffineSubspace.direction_mk'])] with v hv
    convert dimLE_empty (E := E × F) _ using 1
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hzA hzPi
    apply hv
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    have h1 : z.1 - z₀.1 ∈ A.direction.map (LinearMap.fst ℝ E F) :=
      Submodule.mem_map.2 ⟨z - z₀, AffineSubspace.vsub_mem_direction hzA hz₀, by simp⟩
    have h2 : (z.1 - v) - π₀ ∈ Pi.direction := AffineSubspace.vsub_mem_direction hzPi hπ₀
    have : v - (z₀.1 - π₀) = (z.1 - z₀.1) - ((z.1 - v) - π₀) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

/-- **GT.** If `T ⊆ E × F` has dimension `≤ s` and `Γ ⊆ E` has dimension `≤ k`, then for a
generic translation `v` the points of `T` over `Γ + v` form a set of dimension
`≤ s - (dim E - k)`. -/
theorem DimLE.eventually_dimLE_over_translate {T : Set (E × F)} {Γ : Set E} {s k : ℤ}
    (hT : DimLE T s) (hΓ : DimLE Γ k) :
    ∀ᶠ v in genericFilter E, DimLE {z : E × F | z ∈ T ∧ z.1 - v ∈ Γ} (s - (finrank ℝ E - k)) := by
  obtain ⟨n, A, hTA, hA⟩ := hT
  obtain ⟨m, P, hΓP, hP⟩ := hΓ
  have h : ∀ i j, ∀ᶠ v in genericFilter E,
      DimLE {z : E × F | z ∈ A i ∧ z.1 - v ∈ P j} (s - (finrank ℝ E - k)) :=
    fun i j => eventually_dimLE_affine_over_translate (A i) (P j) (hA i) (hP j)
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with v hv
  have hcov : {z : E × F | z ∈ T ∧ z.1 - v ∈ Γ} ⊆
      ⋃ ij ∈ (Set.univ : Set (Fin n × Fin m)), {z : E × F | z ∈ A ij.1 ∧ z.1 - v ∈ P ij.2} := by
    rintro z ⟨hzT, hzΓ⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hTA hzT)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hΓP hzΓ)
    exact Set.mem_biUnion (Set.mem_univ (i, j)) ⟨hi, hj⟩
  exact (DimLE.biUnion Set.finite_univ fun ij _ => hv ij.1 ij.2).mono hcov le_rfl

/-- **The set `T̃`.** If `Ξ` is affine with injective linear part, the pairs `(y, x)` with `x ∈ S`
and `Ξ y = Z x` form a set of dimension at most that of `S`: for each `x` there is at most one
`y`. -/
theorem DimLE.coincidence_of_injective {E₁ E₂ G : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [FiniteDimensional ℝ E₂] [AddCommGroup G] [Module ℝ G]
    (Ξ : E₁ →ᵃ[ℝ] G) (hΞ : Function.Injective Ξ.linear) (Z : E₂ →ᵃ[ℝ] G) {S : Set E₂} {β : ℤ}
    (hS : DimLE S β) : DimLE {p : E₁ × E₂ | p.2 ∈ S ∧ Ξ p.1 = Z p.2} β := by
  obtain ⟨n, A, hSA, hA⟩ := hS
  -- the directions: pairs `(u, w)` with `w ∈ dir A` and `Ξ u = Z w` (linear parts)
  let D : Submodule ℝ E₂ → Submodule ℝ (E₁ × E₂) := fun V =>
    V.comap (LinearMap.snd ℝ E₁ E₂) ⊓
      LinearMap.ker (Ξ.linear ∘ₗ LinearMap.fst ℝ E₁ E₂ - Z.linear ∘ₗ LinearMap.snd ℝ E₁ E₂)
  have hD : ∀ V : Submodule ℝ E₂, finrank ℝ (D V) ≤ finrank ℝ V := fun V => by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := ((LinearMap.snd ℝ E₁ E₂).domRestrict (D V)).codRestrict V fun z => z.2.1) ?_
    rintro ⟨⟨u, w⟩, hu⟩ ⟨⟨u', w'⟩, hu'⟩ h
    have hw : w = w' := congrArg Subtype.val h
    subst hw
    have h1 : Ξ.linear u = Z.linear w := by
      have := hu.2
      simpa [sub_eq_zero] using this
    have h2 : Ξ.linear u' = Z.linear w := by
      have := hu'.2
      simpa [sub_eq_zero] using this
    have : u = u' := hΞ (h1.trans h2.symm)
    subst this
    rfl
  -- each piece of the cover of `S` contributes one affine subspace (or nothing)
  have hpiece : ∀ i, DimLE {p : E₁ × E₂ | p.2 ∈ A i ∧ Ξ p.1 = Z p.2} β := fun i => by
    rcases Set.eq_empty_or_nonempty {p : E₁ × E₂ | p.2 ∈ A i ∧ Ξ p.1 = Z p.2} with h | ⟨p₀, hp₀⟩
    · rw [h]
      exact dimLE_empty _
    refine dimLE_of_subset (P := AffineSubspace.mk' p₀ (D (A i).direction)) ?_ ?_
    · rintro p ⟨hpA, hpZ⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      refine ⟨?_, ?_⟩
      · exact AffineSubspace.vsub_mem_direction hpA hp₀.1
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        change Ξ.linear (p.1 - p₀.1) - Z.linear (p.2 - p₀.2) = 0
        have a : Ξ.linear (p.1 - p₀.1) = Ξ p.1 - Ξ p₀.1 := Ξ.linear_apply_vsub p.1 p₀.1
        have b : Z.linear (p.2 - p₀.2) = Z p.2 - Z p₀.2 := Z.linear_apply_vsub p.2 p₀.2
        rw [a, b, hpZ, hp₀.2, sub_self]
    · rw [AffineSubspace.direction_mk']
      exact (Int.ofNat_le.2 (hD _)).trans (hA i)
  have hcov : {p : E₁ × E₂ | p.2 ∈ S ∧ Ξ p.1 = Z p.2} ⊆
      ⋃ i ∈ (Set.univ : Set (Fin n)), {p : E₁ × E₂ | p.2 ∈ A i ∧ Ξ p.1 = Z p.2} := by
    rintro p ⟨hpS, hpZ⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hSA hpS)
    exact Set.mem_biUnion (Set.mem_univ i) ⟨hi, hpZ⟩
  exact (DimLE.biUnion Set.finite_univ fun i _ => hpiece i).mono hcov le_rfl

end AdmissiblePrescribable
