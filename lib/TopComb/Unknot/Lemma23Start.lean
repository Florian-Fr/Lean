module

public import TopComb.Unknot.SubdivPure
public import TopComb.Unknot.UnknotInduction
public import TopComb.PLMfd.Ball
public import TopComb.PLTop.Codim
public import TauCeti.Topology.PL.Simplicial

@[expose] public section

/-!
# Zeeman's Lemma 23: the start configuration

Zeeman, *Seminar on combinatorial topology*, Ch. IV, Lemma 23.

The induction over the stages (`TopComb.exists_sunnyChain_point`, `Lemma23.lean`) starts from a
stage configuration `TopComb.ConeEmbedding Q C v m g`: a cone `C = v * K` on a pure complex with top
simplices of `m` vertices, embedded by a PL map `g` with finite vertical fibres, with the pulled
back double points covered by affine subspaces of dimension `≤ m - 2` missing the apex. This file
produces it from the hypotheses of `TopComb.Lemma23Stmt`: a PL `m`-ball `X ⊆ F × ℝ` which is a
finite union of non-vertical simplices over `Q`, with `dim cl(doublePts X) ≤ m - 2` (Lemma 22 (ii),
(iii)).

## Construction

* **The domain.** Let `Δ = conv V` be an `m`-simplex spanning `ℝ^m` (the vertices of an affine
  basis). It is a PL `m`-ball (`TopComb.isPLBall_of_isCell`), so `X ≅ Δ` by a PL homeomorphism `f`
  with PL inverse `h`.
* **The cover.** `h` is affine on finitely many convex pieces `Cᵢ` covering `X`. If
  `cl(doublePts X) ⊆ ⋃ⱼ Pⱼ` with `dim Pⱼ ≤ m - 2`, then the pulled-back double points lie in the
  affine subspaces `Aᵢ(Pⱼ)` (images under the affine pieces of `h`), of dimension `≤ m - 2`.
* **The apex.** A point `v` of the interior of `Δ` off these finitely many proper subspaces
  (`TopComb.exists_mem_forall_not_mem`).
* **The cone.** The proper faces of `Δ` form a pure complex `∂Δ` with top simplices of `m`
  vertices triangulating the intrinsic frontier of `Δ`; TauCeti's
  `space_cone_of_space_eq_intrinsicFrontier` makes `C = v * ∂Δ` a triangulation of `Δ`, and
  `TopComb.Stage.isConeComplex_cone` makes it a cone configuration.
* **The PL structure.** TauCeti's `IsPLOn.exists_isSubdivision_eqOn` subdivides `C` so that `f` is
  affine on every simplex.

## Main results

* `TopComb.Lemma23Start.exists_coneEmbedding`: the start configuration.
* `TopComb.Lemma23Start.lemma23Stmt_of_stage`: **`Lemma23Stmt` from the stage statement**
  `TopComb.Lemma23StageStmt` (for the domains `ℝ^m`).
-/

noncomputable section

open Set Geometry Module TauCeti
open TopComb (DimLE)

namespace TopComb

namespace Lemma23Start

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The complex of a simplex and its boundary -/

/-- **The complex of all faces of a simplex** `conv V`, `V` affinely independent. -/
def simplexCx (V : Finset E) (hV : AffineIndependent ℝ ((↑) : ↥(V : Set E) → E)) :
    SimplicialComplex ℝ E where
  faces := {t | t.Nonempty ∧ t ⊆ V}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts htne => ⟨htne, hts.trans hs.2⟩⟩
  indep := fun hs => hV.mono (Finset.coe_subset.2 hs.2)
  inter_subset_convexHull := fun {s t} hs ht => by
    classical
    have h := (hV.mono (Finset.coe_subset.2 (Finset.union_subset hs.2 ht.2))).convexHull_inter'
      (t₁ := s) (t₂ := t)
    exact h.ge

variable {V : Finset E} {hV : AffineIndependent ℝ ((↑) : ↥(V : Set E) → E)}

theorem mem_simplexCx_faces {t : Finset E} : t ∈ (simplexCx V hV).faces ↔ t.Nonempty ∧ t ⊆ V :=
  Iff.rfl

theorem simplexCx_faces_finite : (simplexCx V hV).faces.Finite :=
  (V.powerset.finite_toSet).subset fun _ ht => Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2)

/-- A proper face of a simplex lies in its intrinsic frontier. -/
theorem convexHull_subset_intrinsicFrontier [FiniteDimensional ℝ E]
    (hV : AffineIndependent ℝ ((↑) : ↥(V : Set E) → E)) (hVne : V.Nonempty) {t : Finset E} (htV : t ⊆ V) (ht : t ≠ V) :
    convexHull ℝ (t : Set E) ⊆ intrinsicFrontier ℝ (convexHull ℝ (V : Set E)) := by
  intro x hx
  rw [← (V.finite_toSet.isClosed_convexHull ℝ).sdiff_intrinsicInterior]
  refine ⟨convexHull_mono (Finset.coe_subset.2 htV) hx, fun hxi => ht ?_⟩
  have htne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with rfl | h
    · simp at hx
    · exact h
  exact le_antisymm htV (Stage.subset_of_mem_intrinsicInterior (K := simplexCx V hV)
    ⟨hVne, subset_rfl⟩ ⟨htne, htV⟩ hxi hx)

/-- **The boundary complex of a simplex**: its proper faces. -/
def bdryCx (V : Finset E) (hV : AffineIndependent ℝ ((↑) : ↥(V : Set E) → E)) :
    SimplicialComplex ℝ E :=
  subcomplexIn (simplexCx V hV) (intrinsicFrontier ℝ (convexHull ℝ (V : Set E)))

theorem bdryCx_faces_finite : (bdryCx V hV).faces.Finite :=
  simplexCx_faces_finite.subset fun _ ht => ht.1

/-- The boundary complex triangulates the intrinsic frontier. -/
theorem space_bdryCx [FiniteDimensional ℝ E] (hVne : V.Nonempty) :
    (bdryCx V hV).space = intrinsicFrontier ℝ (convexHull ℝ (V : Set E)) := by
  refine (space_subcomplexIn_subset _ _).antisymm fun x hx => ?_
  have hVf : V ∈ (simplexCx V hV).faces := ⟨hVne, subset_rfl⟩
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1
    (SimplicialComplex.intrinsicFrontier_convexHull_subset_iUnion hVf hx)
  obtain ⟨⟨htV, -⟩, hxt⟩ := mem_iUnion.1 hxt
  exact SimplicialComplex.mem_space_iff.2
    ⟨t, ⟨ht, convexHull_subset_intrinsicFrontier hV hVne ht.2 htV⟩, hxt⟩

/-- The interior of a nonempty simplex is not in its frontier. -/
theorem not_convexHull_subset_intrinsicFrontier [FiniteDimensional ℝ E] (hVne : V.Nonempty) :
    ¬ convexHull ℝ (V : Set E) ⊆ intrinsicFrontier ℝ (convexHull ℝ (V : Set E)) := by
  intro h
  obtain ⟨x, hx⟩ := ((Finset.coe_nonempty.2 hVne).convexHull (𝕜 := ℝ)).intrinsicInterior
    (convex_convexHull ℝ _)
  have := h (intrinsicInterior_subset hx)
  rw [← (V.finite_toSet.isClosed_convexHull ℝ).sdiff_intrinsicInterior] at this
  exact this.2 hx

/-- **The boundary complex of an `m`-simplex is pure**, with top simplices of `m` vertices. -/
theorem isPure_bdryCx [FiniteDimensional ℝ E] {m : ℕ} (hcard : V.card = m + 1) :
    Stage.IsPure (bdryCx V hV) m := by
  classical
  have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
  rintro t ⟨⟨htne, htV⟩, htfr⟩
  have htV' : t ≠ V := by
    rintro rfl
    exact not_convexHull_subset_intrinsicFrontier hVne htfr
  obtain ⟨w, hwV, hwt⟩ := Finset.exists_of_ssubset (htV.ssubset_of_ne htV')
  have hcard' : (V.erase w).card = m := by rw [Finset.card_erase_of_mem hwV]; omega
  have hsub : t ⊆ V.erase w := fun y hy =>
    Finset.mem_erase.2 ⟨fun h => hwt (h ▸ hy), htV hy⟩
  refine ⟨V.erase w, ⟨⟨htne.mono hsub, Finset.erase_subset _ _⟩, ?_⟩, hcard', hsub⟩
  exact convexHull_subset_intrinsicFrontier hV hVne (Finset.erase_subset _ _)
    (fun h => Finset.notMem_erase w V (by rw [h]; exact hwV))

theorem bdryCx_faces_nonempty [FiniteDimensional ℝ E] {m : ℕ} (hcard : V.card = m + 1)
    (hm : 0 < m) : (bdryCx V hV).faces.Nonempty := by
  classical
  have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨w, hwV⟩ := hVne
  have hcard' : (V.erase w).card = m := by rw [Finset.card_erase_of_mem hwV]; omega
  refine ⟨V.erase w, ⟨⟨Finset.card_pos.1 (by omega), Finset.erase_subset _ _⟩, ?_⟩⟩
  exact convexHull_subset_intrinsicFrontier hV ⟨w, hwV⟩ (Finset.erase_subset _ _)
    (fun h => Finset.notMem_erase w V (by rw [h]; exact hwV))

/-! ### Finite vertical fibres -/

section Fibres

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A finite union of non-vertical simplices meets every vertical line in a finite set.** -/
theorem finite_fibre_of_isNonverticalPoly {Q : Set F} {X : Set (F × ℝ)} (h : IsNonverticalPoly Q X)
    (y : F) : {q ∈ X | q.1 = y}.Finite := by
  obtain ⟨n, d, s, hs, -, rfl⟩ := h
  have : {q ∈ ⋃ i, convexHull ℝ (range (s i)) | q.1 = y} =
      ⋃ i, {q ∈ convexHull ℝ (range (s i)) | q.1 = y} := by
    ext q; simp only [mem_ofPred_eq, mem_iUnion]; tauto
  rw [this]
  refine finite_iUnion fun i => Subsingleton.finite ?_
  rintro p ⟨hp, hpy⟩ p' ⟨hp', hp'y⟩
  rw [← simplexBaryMap_image_modelSimplex] at hp hp'
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨w', hw', rfl⟩ := hp'
  have h1 : simplexBaryMap (fun j => (s i j).1) w = simplexBaryMap (fun j => (s i j).1) w' := by
    rw [← fst_simplexBaryMap, ← fst_simplexBaryMap, hpy, hp'y]
  rw [injOn_simplexBaryMap (hs i) hw hw' h1]

end Fibres

/-! ### Avoiding finitely many proper affine subspaces -/

/-- In a finite-dimensional space, a nonempty open set contains a point off finitely many affine
subspaces of dimension less than the space. -/
theorem exists_mem_open_forall_notMem [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O)
    (hne : O.Nonempty) {n : ℕ} (A : Fin n → AffineSubspace ℝ E)
    (hA : ∀ k, finrank ℝ (A k).direction < finrank ℝ E) : ∃ v ∈ O, ∀ k, v ∉ A k := by
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO c₀ hc₀
  refine TopComb.exists_mem_forall_not_mem (W := ⊤) (c₀ := c₀) ?_ A fun k h => ?_
  · intro w _
    refine ⟨δ / (‖w‖ + 1), div_pos hδ (by positivity), fun t ht => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1.le]
    calc t * ‖w‖ ≤ δ / (‖w‖ + 1) * ‖w‖ := by gcongr; exact ht.2.le
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg w]
  · have := Submodule.finrank_mono h
    rw [finrank_top] at this
    exact absurd (hA k) (not_lt.2 this)

/-! ### The start configuration -/

section Start

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An `m`-simplex spanning `ℝ^m`. -/
theorem exists_simplex (m : ℕ) :
    ∃ V : Finset (Fin m → ℝ), AffineIndependent ℝ ((↑) : ↥(V : Set (Fin m → ℝ)) → Fin m → ℝ) ∧
      affineSpan ℝ (V : Set (Fin m → ℝ)) = ⊤ ∧ V.card = m + 1 := by
  classical
  obtain ⟨s, b, hb⟩ := AffineBasis.exists_affineBasis ℝ (Fin m → ℝ) (Fin m → ℝ)
  have hfin : s.Finite := by
    have : Finite s := b.finite
    exact Set.toFinite s
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · rw [hfin.coe_toFinset]
    exact hb ▸ b.ind
  · rw [hfin.coe_toFinset, ← Subtype.range_coe (s := s), ← hb]
    exact b.tot
  · have hind : AffineIndependent ℝ ((↑) : s → Fin m → ℝ) := hb ▸ b.ind
    have htot : affineSpan ℝ (range ((↑) : s → Fin m → ℝ)) = ⊤ := hb ▸ b.tot
    have : Fintype s := hfin.fintype
    have h := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 htot
    rw [Module.finrank_fin_fun] at h
    rw [Set.Finite.card_toFinset, h]

/-- **The start configuration of Lemma 23.** Let `X ⊆ F × ℝ` be a PL `m`-ball which is a finite
union of non-vertical simplices over `Q`, with `dim cl(doublePts X) ≤ m - 2`. Then `X = g |C|` for
a stage configuration `ConeEmbedding Q C v m g` with domain `ℝ^m`. -/
theorem exists_coneEmbedding {Q : Set F} {X : Set (F × ℝ)} {m : ℕ} (hX : IsPLBallE m X)
    (hnv : IsNonverticalPoly Q X) (hdp : DimLE (closure (doublePts X)) ((m : ℤ) - 2)) :
    ∃ (C : SimplicialComplex ℝ (Fin m → ℝ)) (v : Fin m → ℝ) (g : (Fin m → ℝ) → F × ℝ),
      ConeEmbedding Q C v m g ∧ g '' C.space = X := by
  classical
  -- the domain simplex
  obtain ⟨V, hV, hspan, hcard⟩ := exists_simplex m
  set Δ := convexHull ℝ (V : Set (Fin m → ℝ)) with hΔ
  have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
  have hΔcell : IsConvexCell Δ := isCell_convexHull hV
  have hΔne : Δ.Nonempty := (Finset.coe_nonempty.2 hVne).convexHull
  have hΔdim : finrank ℝ (vectorSpan ℝ Δ) = m := by
    rw [← direction_affineSpan, hΔ, affineSpan_convexHull, hspan, AffineSubspace.direction_top,
      finrank_top, Module.finrank_fin_fun]
  have hΔball : IsPLBallE m Δ := by
    have := isPLBall_of_isCell hΔcell hΔne
    rwa [hΔdim] at this
  -- the PL homeomorphism `Δ ≅ X`
  obtain ⟨e₁⟩ := hΔball
  obtain ⟨e₂⟩ := hX
  obtain ⟨f, h, hf, hh, hfe, hhe⟩ := (e₁.symm.trans e₂).exists_maps
  have hfX : f '' Δ = X := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfe ⟨x, hx⟩]
      exact Subtype.coe_prop _
    · intro hy
      refine ⟨_, ((e₁.symm.trans e₂).toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
      rw [hfe]
      simp
  have hhf : ∀ x ∈ Δ, h (f x) = x := by
    intro x hx
    have h1 : f x ∈ X := hfX ▸ mem_image_of_mem f hx
    rw [hhe ⟨f x, h1⟩]
    have : (⟨f x, h1⟩ : X) = (e₁.symm.trans e₂).toHomeomorph ⟨x, hx⟩ :=
      Subtype.ext (hfe ⟨x, hx⟩)
    rw [this, Homeomorph.symm_apply_apply]
  have hfinj : InjOn f Δ := fun x hx y hy hxy => by
    rw [← hhf x hx, ← hhf y hy, hxy]
  -- the cover of the pulled-back double points
  have hXc : IsCompact X := hnv.isCompact
  obtain ⟨n', Cs, As, -, hcov, heq⟩ :=
    isPiecewiseAffineOn_iff.1 (hh.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hXc)
  obtain ⟨n, P, hPcov, hPdim⟩ := hdp
  let B : Fin n × Fin n' → AffineSubspace ℝ (Fin m → ℝ) := fun ji =>
    (P ji.1).map (As ji.2).toAffineMap
  have hBdim : ∀ ji, finrank ℝ (B ji).direction + 2 ≤ m := by
    intro ji
    have h1 : finrank ℝ (B ji).direction ≤ finrank ℝ (P ji.1).direction := by
      show finrank ℝ ((P ji.1).map (As ji.2).toAffineMap).direction ≤ _
      rw [AffineSubspace.map_direction]
      exact Submodule.finrank_map_le _ _
    have h2 := hPdim ji.1
    omega
  have hBcov : ∀ x ∈ Δ, f x ∈ closure (doublePts X) → ∃ ji, x ∈ B ji := by
    intro x hx hfx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hPcov hfx)
    have hfxX : f x ∈ X := hfX ▸ mem_image_of_mem f hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hfxX)
    refine ⟨(j, i), f x, hj, ?_⟩
    show (As i) (f x) = x
    rw [← heq i ⟨hfxX, hi⟩, hhf x hx]
  -- the apex
  let e := (finProdFinEquiv : Fin n × Fin n' ≃ Fin (n * n'))
  have hint : (interior Δ).Nonempty :=
    (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.2
      (by rw [affineSpan_convexHull, hspan])
  obtain ⟨v, hvint, hvB⟩ := exists_mem_open_forall_notMem isOpen_interior hint
    (fun k => B (e.symm k)) fun k => by
      have := hBdim (e.symm k)
      rw [Module.finrank_fin_fun]
      omega
  have hvi : v ∈ intrinsicInterior ℝ Δ := interior_subset_intrinsicInterior hvint
  -- the cone (with the classical decidable equality, as in `Stage.isConeComplex_cone`)
  let : DecidableEq (Fin m → ℝ) := Classical.decEq _
  have hK₀ := space_bdryCx (hV := hV) hVne
  have hapex := SimplicialComplex.IsConeApex.of_space_eq_intrinsicFrontier (convex_convexHull ℝ _)
    hK₀ hvi
  have hCsp : ((bdryCx V hV).cone v hapex).space = Δ :=
    SimplicialComplex.space_cone_of_space_eq_intrinsicFrontier
      (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ _) hK₀ hvi
  have hCcone : IsConeComplex ((bdryCx V hV).cone v hapex) v m :=
    Stage.isConeComplex_cone bdryCx_faces_finite hapex (isPure_bdryCx hcard)
      (by rcases Nat.eq_zero_or_pos m with h0 | hpos
          · exact Or.inl h0
          · exact Or.inr (bdryCx_faces_nonempty hcard hpos))
  -- the PL structure
  obtain ⟨J, hJC, hJf, hJA⟩ := (show TauCeti.IsPLOn f ((bdryCx V hV).cone v hapex).space from hCsp ▸ hf).exists_isSubdivision_eqOn
    hCcone.finite
  refine ⟨(bdryCx V hV).cone v hapex, v, f, ⟨hCcone, ⟨J, hJC, hJf, ⟨fun s hs => ?_, ?_⟩⟩, ?_, ?_, ?_⟩, by rw [hCsp, hfX]⟩
  · obtain ⟨A, hA⟩ := hJA s hs
    exact ⟨A.toAffineMap, hA⟩
  · rw [hJC.space_eq, hCsp]; exact hfinj
  · rw [hCsp, hfX]; exact finite_fibre_of_isNonverticalPoly hnv
  · rw [hCsp, hfX]; exact fun q hq => hnv.fst_mem hq
  · refine ⟨n * n', fun k => B (e.symm k), fun k => hBdim _, fun k => hvB k, ?_⟩
    rintro x ⟨hx, hfx⟩
    rw [hCsp] at hx
    rw [hCsp, hfX] at hfx
    obtain ⟨ji, hji⟩ := hBcov x hx hfx
    exact mem_iUnion.2 ⟨e ji, by simpa using hji⟩

end Start

/-! ### `Lemma23Stmt` from the stage statement -/

/-- **Zeeman's Lemma 23 from the stage statement.** If every stage configuration over every
`Q` with domain `ℝ^m` has a sunny chain to the next stage (`TopComb.Lemma23StageStmt`), then
`TopComb.Lemma23Stmt` holds. Only (ii) and (iii) of Lemma 22 and the ball hypothesis are used. -/
theorem lemma23Stmt_of_stage
    (hstage : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (m : ℕ) (Q : Set F), Lemma23StageStmt (Fin m → ℝ) Q) : Lemma23Stmt := by
  intro F _ _ _ k e he lo top m K hKf hdim hball hsub hbdry hnv hdp
  obtain ⟨C, v, g, hce, himg⟩ := exists_coneEmbedding hball hnv hdp
  obtain ⟨pt, hpt⟩ := exists_sunnyChain_point (hstage F m (convexHull ℝ (range e))) m C v g hce
  rw [himg] at hpt
  obtain ⟨N, Ys, dim, c, hseq, h0, hN, hpoly⟩ := hpt.exists_isSunnySeq
  refine ⟨N, Ys, dim, c, pt, hseq, h0, hN, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rwa [h0]
  · exact hpoly j hj hpos

end Lemma23Start

end TopComb
