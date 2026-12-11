module

public import TopComb.MW.GenPos.HalfStar
public import TopComb.MW.GenPos.LinkPath
public import TopComb.MW.GenPos.PushOff
public import TopComb.PLMfd.BallLink

@[expose] public section

/-!
# Local geometry for `PushOffStmt 1`

* `TopComb.MW.PushOne.exists_generic`: a point of an affine subspace `P`, satisfying finitely many
  strict affine inequalities that hold at a given point of `P`, and avoiding finitely many affine
  subspaces of smaller dimension.
* `TopComb.MW.PushOne.finrank_inf_lt`: slicing an affine subspace by one that misses one of its
  points lowers the dimension.
* `TopComb.MW.PushOne.dimLE_bad`: the *bad set* of the link of a vertex `w` (the link points `ℓ` such
  that the segment `(w, ℓ]` meets finitely many affine subspaces of dimension `≤ m - 3`) has
  dimension `≤ m - 3`. This is the input of lemma (C′) in the link, a PL `(m - 1)`-sphere.
-/

noncomputable section

open Set Metric Module Filter Topology Geometry TopComb

namespace TopComb.MW

namespace PushOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Generic points -/

/-- **Generic points.** In an affine subspace `P`, near a point `x₀` where finitely many affine
functions are positive, there is a point where they are still positive, off finitely many affine
subspaces of smaller dimension. -/
theorem exists_generic [FiniteDimensional ℝ E] {P : AffineSubspace ℝ E} {x₀ : E} (hx₀ : x₀ ∈ P)
    {ι : Type*} [Finite ι] (g : ι → E →ᴬ[ℝ] ℝ) (hg : ∀ k, 0 < g k x₀) (𝓠 : Set (AffineSubspace ℝ E))
    (h𝓠 : 𝓠.Finite) (hdim : ∀ Q ∈ 𝓠, finrank ℝ Q.direction < finrank ℝ P.direction) :
    ∃ x ∈ P, (∀ k, 0 < g k x) ∧ ∀ Q ∈ 𝓠, x ∉ Q := by
  classical
  set S := h𝓠.toFinset
  let Q : Fin S.card → AffineSubspace ℝ E := fun j => (S.equivFin.symm j).1
  have hQ : ∀ j, ¬ P.direction ≤ (Q j).direction := fun j h => by
    have h1 := Submodule.finrank_mono h
    have h2 := hdim _ ((Set.Finite.mem_toFinset h𝓠).1 (S.equivFin.symm j).2)
    change finrank ℝ (S.equivFin.symm j).1.direction < _ at h2
    have : Q j = (S.equivFin.symm j).1 := rfl
    rw [this] at h1
    omega
  have hO : ∀ v ∈ P.direction, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      x₀ + t • v ∈ {x | x ∈ P ∧ ∀ k, 0 < g k x} := by
    intro v hv
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, 0 < g k (x₀ + t • v) := by
      rw [eventually_all]
      intro k
      have hc : Continuous fun t : ℝ => g k (x₀ + t • v) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.eventually (lt_mem_nhds (hg k))
    obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun t ht => ⟨?_, hεt ?_⟩⟩
    · have : x₀ + t • v = t • v +ᵥ x₀ := by rw [vadd_eq_add, add_comm]
      rw [this]
      exact AffineSubspace.vadd_mem_of_mem_direction (P.direction.smul_mem t hv) hx₀
    · rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  obtain ⟨x, ⟨hxP, hxg⟩, hxQ⟩ := exists_mem_forall_not_mem hO Q hQ
  refine ⟨x, hxP, hxg, fun Q' hQ' hxQ' => ?_⟩
  have hmem : Q' ∈ S := (Set.Finite.mem_toFinset h𝓠).2 hQ'
  apply hxQ (S.equivFin ⟨Q', hmem⟩)
  simpa [Q] using hxQ'

/-! ### Slicing -/

/-- **Slicing.** If `A` has a point off `H`, then `A ⊓ H` has smaller dimension than `A`
(or is empty). -/
theorem finrank_inf_le [FiniteDimensional ℝ E] {A H : AffineSubspace ℝ E} {x : E} (hxA : x ∈ A)
    (hxH : x ∉ H) : finrank ℝ (A ⊓ H).direction + 1 ≤ finrank ℝ A.direction ∨
      (A ⊓ H : Set E) = ∅ := by
  rcases (A ⊓ H : Set E).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact Or.inr h
  left
  have hdir := AffineSubspace.direction_inf_of_mem_inf hy
  obtain ⟨hyA, hyH⟩ := (AffineSubspace.mem_inf_iff y A H).1 hy
  have hlt : (A ⊓ H).direction < A.direction := by
    rw [hdir]
    refine lt_of_le_of_ne inf_le_left fun heq => hxH ?_
    have hv : x -ᵥ y ∈ A.direction := AffineSubspace.vsub_mem_direction hxA hyA
    rw [← heq] at hv
    have := AffineSubspace.vadd_mem_of_mem_direction hv.2 hyH
    rwa [vsub_vadd] at this
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- **The bad set of a link has codimension two.** Let `w` be a vertex of the finite complex
`K` and `𝓡` finitely many affine subspaces of dimension `≤ d`. The points `ℓ` of the link of `w`
such that some point `lineMap w ℓ s`, `0 < s ≤ 1`, lies in a member of `𝓡` form a set of
dimension `≤ d`. -/
theorem dimLE_bad [FiniteDimensional ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (w : E) {𝓡 : Set (AffineSubspace ℝ E)} (h𝓡 : 𝓡.Finite) {d : ℕ}
    (h𝓡d : ∀ Q ∈ 𝓡, finrank ℝ Q.direction ≤ d) :
    DimLE {ℓ ∈ (faceLink K {w}).space | ∃ s ∈ Ioc (0 : ℝ) 1, ∃ Q ∈ 𝓡,
      AffineMap.lineMap w ℓ s ∈ Q} (d : ℤ) := by
  have hfin : ((faceLink K {w}).faces ×ˢ 𝓡).Finite := (finite_faces_faceLink hK _).prod h𝓡
  refine (DimLE.biUnion hfin fun q hq => dimLE_of_subset
    (P := (q.2 ⊔ affineSpan ℝ {w}) ⊓ affineSpan ℝ (q.1 : Set E)) subset_rfl ?_).mono ?_ le_rfl
  · obtain ⟨⟨-, hdisj, hτw⟩, hQ⟩ := hq
    have hwτ : w ∉ q.1 := Finset.disjoint_singleton_right.1 hdisj
    rw [Finset.union_singleton] at hτw
    have hw : w ∉ affineSpan ℝ (q.1 : Set E) := notMem_affineSpan_of_insert_mem hτw hwτ
    have h1 := SpherePath.finrank_sup_affineSpan_singleton_le q.2 w
    have h2 := h𝓡d q.2 hQ
    rcases finrank_inf_le (A := q.2 ⊔ affineSpan ℝ {w}) (H := affineSpan ℝ (q.1 : Set E))
        (le_sup_right (a := q.2) (mem_affineSpan ℝ (mem_singleton w))) hw with h | h
    · exact_mod_cast (show finrank ℝ ((q.2 ⊔ affineSpan ℝ {w}) ⊓
        affineSpan ℝ (q.1 : Set E)).direction ≤ d by omega)
    · have : (q.2 ⊔ affineSpan ℝ {w}) ⊓ affineSpan ℝ (q.1 : Set E) = ⊥ :=
        (AffineSubspace.coe_eq_bot_iff _).1 h
      rw [this, AffineSubspace.direction_bot, finrank_bot]
      exact_mod_cast Nat.zero_le d
  · rintro ℓ ⟨hℓ, s, hs, Q, hQ, hsQ⟩
    obtain ⟨τ, hτ, hℓτ⟩ := SimplicialComplex.mem_space_iff.1 hℓ
    refine mem_iUnion₂.2 ⟨(τ, Q), ⟨hτ, hQ⟩, (AffineSubspace.mem_inf_iff _ _ _).2 ⟨?_,
      convexHull_subset_affineSpan _ hℓτ⟩⟩
    by_contra hcon
    have hwℓ : ℓ ≠ w := fun h => notMem_space_faceLink (h ▸ hℓ)
    refine SpherePath.segment_disjoint hcon _ (SectorPath.lineMap_mem_segment w ℓ ⟨hs.1.le, hs.2⟩) ?_ hsQ
    intro h
    have := SpherePath.lineMap_injective hwℓ.symm (h.trans (AffineMap.lineMap_apply_zero w ℓ).symm)
    exact hs.1.ne' this


/-! ### Links and fat faces in a triangulation of a neighbourhood -/

/-- In a triangulation of `M ∩ C`, `C` a neighbourhood of the vertex `w`, the link of `w` is the
base of a cone neighbourhood of `w` in `M`. -/
theorem isConeNbhd_link [DecidableEq E] {M C : Set E} {K : SimplicialComplex ℝ E}
    (hK : Triangulates K (M ∩ C)) {w : E} (hw : w ∈ K.vertices) (hC : C ∈ 𝓝 w)
    (hne : (faceLink K {w}).space.Nonempty) : IsConeNbhd M w (faceLink K {w}).space := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isConeNbhd_faceLink hK.1 hw hne
  refine ⟨h1, h2, h3, h4.trans (hK.2 ▸ inter_subset_left), ?_⟩
  rw [hK.2, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hC)] at h5
  exact h5

/-- **The link of an interior vertex is a PL sphere.** -/
theorem isPLSphere_link [FiniteDimensional ℝ E] [DecidableEq E] {m : ℕ} {M C : Set E}
    {K : SimplicialComplex ℝ E} (hK : Triangulates K (M ∩ C)) {w : E} (hw : w ∈ K.vertices)
    (hC : C ∈ 𝓝 w) (hwM : w ∈ M) (hint : IsPLInteriorPoint (m + 1) M w)
    (hne : (faceLink K {w}).space.Nonempty) : IsPLSphere m (faceLink K {w}).space :=
  hint.isPLSphere_of_isConeNbhd hwM (isConeNbhd_link hK hw hC hne)

/-- The global coordinates of a point of `|K|` at finitely many points sum to at most one. -/
theorem sum_lam_le {K : SimplicialComplex ℝ E} [Fintype K.vertices] [DecidableEq K.vertices]
    [DecidableEq E] {x : E} (hx : x ∈ K.space) (F : Finset E) :
    ∑ y ∈ F, HalfStar.lam K x y ≤ 1 := by
  classical
  obtain ⟨hz, -⟩ := HalfStar.gc_spec hx
  obtain ⟨hnn, hsum, -⟩ := mem_realizedCoords_iff.1 hz
  have h1 : ∑ y ∈ F, HalfStar.lam K x y = ∑ y ∈ F.filter (· ∈ K.vertices), HalfStar.lam K x y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rfl
    · simp [HalfStar.lam, extWeights, h]
  rw [h1, ← Finset.sum_subtype_eq_sum_filter]
  calc ∑ v ∈ F.subtype (· ∈ K.vertices), HalfStar.lam K x v
      = ∑ v ∈ F.subtype (· ∈ K.vertices), HalfStar.gc K x v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [HalfStar.lam, extWeights_coe]
    _ ≤ ∑ v, HalfStar.gc K x v := Finset.sum_le_univ_sum_of_nonneg fun v => hnn v
    _ = 1 := hsum


section Fat

open TopComb.RegNbhd

variable {s : ℕ}

/-- **Fat faces.** In a triangulation of `M ∩ C` (`M` a PL `m`-manifold, `C` a neighbourhood of
`y`), a face `σ` with `y` in its open simplex lies in a face with at least `m + 1` vertices:
otherwise the faces containing `σ`, which cover a neighbourhood of `y` in `M`, would cover a
neighbourhood of `y` in a PL `m`-ball by finitely many affine subspaces of dimension `< m`. -/
theorem exists_fat_face {m : ℕ} {M C : Set (Fin s → ℝ)} (hM : IsPLManifold m M)
    {K : SimplicialComplex ℝ (Fin s → ℝ)} (hK : Triangulates K (M ∩ C)) {σ : Finset (Fin s → ℝ)}
    (hσ : σ ∈ K.faces) {y : Fin s → ℝ} (hyσ : y ∈ affineSpan ℝ (σ : Set (Fin s → ℝ)))
    (hypos : ∀ j, 0 < simplexCoord (K.indep hσ) j y) (hyM : y ∈ M) (hC : C ∈ 𝓝 y) :
    ∃ ρ ∈ K.faces, σ ⊆ ρ ∧ m + 1 ≤ ρ.card := by
  classical
  set St := ⋃ ρ ∈ {ρ ∈ K.faces | σ ⊆ ρ}, convexHull ℝ (ρ : Set (Fin s → ℝ))
  set Rest := ⋃ ρ ∈ {ρ ∈ K.faces | ¬ σ ⊆ ρ}, convexHull ℝ (ρ : Set (Fin s → ℝ))
  have hRest : IsClosed Rest := Set.Finite.isClosed_biUnion (hK.1.subset fun ρ hρ => hρ.1)
    fun ρ _ => (ρ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hyRest : y ∉ Rest := by
    intro h
    obtain ⟨ρ, ⟨hρ, hσρ⟩, hyρ⟩ := mem_iUnion₂.1 h
    have hyc : y ∈ convexHull ℝ (σ : Set (Fin s → ℝ)) :=
      (mem_convexHull_iff_simplexCoord (K.indep hσ)).2 ⟨hyσ, fun j => (hypos j).le⟩
    have hy' := K.inter_subset_convexHull hσ hρ ⟨hyc, hyρ⟩
    obtain ⟨j, hjσ, hjρ⟩ := Finset.not_subset.1 hσρ
    have h0 := simplexCoord_eq_zero_of_mem_affineSpan (K.indep hσ) Finset.inter_subset_left
      (by rw [Finset.coe_inter]; exact convexHull_subset_affineSpan _ hy') (i := ⟨j, hjσ⟩)
      (fun h => hjρ (Finset.mem_inter.1 h).2)
    exact (hypos ⟨j, hjσ⟩).ne' h0
  have hSt : St ∈ 𝓝[M] y := by
    have h1 : St ∈ 𝓝[K.space] y := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hRest.isOpen_compl.mem_nhds hyRest))
        fun x ⟨hxK, hxR⟩ => ?_
      obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hxK
      by_cases hσρ : σ ⊆ ρ
      · exact mem_iUnion₂.2 ⟨ρ, ⟨hρ, hσρ⟩, hxρ⟩
      · exact absurd (mem_iUnion₂.2 ⟨ρ, ⟨hρ, hσρ⟩, hxρ⟩) hxR
    rwa [hK.2, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hC)] at h1
  obtain ⟨B, hBM, hB, hBy⟩ := hM.2 y hyM
  have hyB : y ∈ B := mem_of_mem_nhdsWithin hyM hBy
  have hStB : St ∈ 𝓝[B] y := nhdsWithin_mono _ hBM hSt
  by_contra hcon
  push Not at hcon
  apply GenPosFam.not_dimLE_of_mem_nhdsWithin hB hyB hStB
  have hfinS : {ρ | ρ ∈ K.faces ∧ σ ⊆ ρ}.Finite := hK.1.subset fun ρ (hρ : ρ ∈ K.faces ∧ σ ⊆ ρ) => hρ.1
  refine DimLE.biUnion hfinS fun ρ hρ' =>
    dimLE_of_subset (P := affineSpan ℝ (ρ : Set (Fin s → ℝ))) (convexHull_subset_affineSpan _) ?_
  obtain ⟨hρ, hσρ⟩ := hρ'
  have hind := K.indep hρ
  have hcard := hcon ρ hρ hσρ
  have hne : ρ.Nonempty := K.nonempty_of_mem_faces hρ
  have hfr := hind.finrank_vectorSpan (n := ρ.card - 1) (by
    rw [Fintype.card_coe]; have := hne.card_pos; omega)
  have hvs : vectorSpan ℝ (Set.range ((↑) : ρ → Fin s → ℝ)) =
      vectorSpan ℝ (ρ : Set (Fin s → ℝ)) := by simp
  rw [direction_affineSpan, ← hvs, hfr]
  have := hne.card_pos
  omega

end Fat

end PushOne

end TopComb.MW
