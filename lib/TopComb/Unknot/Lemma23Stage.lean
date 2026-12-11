module

public import TopComb.Unknot.Lemma23Glue
public import TopComb.Unknot.FstSimplicial
public import TopComb.Unknot.UnknotInduction

@[expose] public section

/-!
# One stage of Zeeman's Lemma 23

Zeeman, *Seminar on combinatorial topology*, Ch. IV, Lemma 23. **Main result:**
`TopComb.Stage23.lemma23StageStmt_of_blisterFr`, i.e. `TopComb.Lemma23StageStmt` from the blister
statement `TopComb.BlisterFrStmt` (`BlisterStmt` with the two frontier clauses), for every
finite-dimensional domain.

**Assembly**, in six steps S1–S6.
* **S1.** Write `C = v * K` (`TopComb.Stage23.cone_baseCx`).
  `TopComb.exists_subdivision_cone_skeleton` gives a subdivision `K'` with every point of the affine
  cover of the double points in `|C₀|`, where `C' = v * K'` and `|C₀| = coneSkelSpace C' v c`.
* **S2.** `g`'s PL complex is adapted to the faces of `C'` and to the cells `A k ∩ σ`. That gives
  `TL₀` (inside `⋃ A k`) and `T₀` (triangulating `|C₀|`). Then:
  * `x ↦ (g x).1` is made simplicial on `TL₀` (`TopComb.Stage23.exists_isSubdivision_fst_simplicial`);
  * the subdivision is extended to `T₀` (TauCeti's `IsSubdivision.exists_finite_extension`);
  * the blisters come from `TopComb.BlisterFrStmt` (`TopComb.Stage23.exists_isBlisterFamily`).
* **S3–S4** (`C ↘ C₀ ∪ Z`). `TopComb.Stage23.sunnyChain_sigma_all`.
* **S5** (the blisters onto their tops). `TopComb.Stage23.sunnyChain_raise_all`, in the order
  given by the Sublemma.
* **S6.** The next configuration is the cone `v * K'^{(c-1)}` on the skeleton, embedded by
  `g ∘ e` (`Lemma23Glue.lean`). The new double points are covered by the affine spans of the faces
  of `TL` with fewer than `c` vertices (`TopComb.Stage23.mem_lowFace_of_double`).
-/

noncomputable section

open Set Geometry Metric Module

namespace TopComb

namespace Stage23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affinely independent set inside an affine subspace has at most `dim + 1` points. -/
theorem card_le_of_subset_affineSubspace [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ K.faces) {A : AffineSubspace ℝ E} (h : (s : Set E) ⊆ A) :
    s.card ≤ finrank ℝ A.direction + 1 := by
  have h1 := Stage.finrank_vectorSpan_face hs
  have h2 : vectorSpan ℝ (s : Set E) ≤ A.direction := vectorSpan_mono ℝ h
  have := Submodule.finrank_mono h2
  omega

/-- A line through a point off an affine subspace meets it at most once. -/
theorem subsingleton_line_inter {v : E} {A : AffineSubspace ℝ E} (hv : v ∉ A) (y : E) :
    {t : ℝ | v + t • (y - v) ∈ A}.Subsingleton := by
  intro t₁ h₁ t₂ h₂
  by_contra hne
  apply hv
  have hd : (t₂ - t₁) • (y - v) ∈ A.direction := by
    have := AffineSubspace.vsub_mem_direction h₂ h₁
    rwa [vsub_eq_sub, show v + t₂ • (y - v) - (v + t₁ • (y - v)) = (t₂ - t₁) • (y - v) by
      rw [sub_smul]; abel] at this
  have hd' := A.direction.smul_mem (-t₁ / (t₂ - t₁)) hd
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hd' h₁
  convert hmem using 1
  rw [vadd_eq_add, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne)), neg_smul]
  abel

/-- **One stage of Zeeman's Lemma 23**, from the blister statement. -/
theorem lemma23StageStmt_of_blisterFr (hB : BlisterFrStmt) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (Qb : Set F) : Lemma23StageStmt E Qb := by
  classical
  intro c C v g hce
  have hC := hce.cone
  obtain ⟨J, hJC, hJf, hgJ⟩ := hce.pl
  obtain ⟨n, A, hAdim, hvA, hAcov⟩ := hce.lcover
  /- S1: the cone on a subdivision of the base, with the double points in `|C₀|` -/
  set K := baseCx C v
  have hv := isConeApex_baseCx hC
  have hKf : K.faces.Finite := finite_baseCx hC.finite
  have hcone : K.cone v hv = C := cone_baseCx hC
  obtain ⟨K', hK'K, hK'f, hK'cov⟩ := exists_subdivision_cone_skeleton hKf hv A hvA
  have hv' : K'.IsConeApex v := isConeApex_of_space_subset hv hK'K.space_eq.le
  set C' := K'.cone v hv'
  have hC'sub : C'.IsSubdivision C := hcone ▸ Stage.isSubdivision_cone hK'K hv hv'
  have hC'C : C'.space = C.space := hC'sub.space_eq
  have hpure : Stage.IsPure K' (c + 1) := Stage.IsSubdivision.isPure hK'K hK'f (isPure_baseCx hC)
  have hK'ne : K'.faces.Nonempty := by
    obtain ⟨d, hvd, hdc, hdC, -⟩ := hC.pure' hC.apex
    have hdne : d.Nonempty := Finset.card_pos.1 (by omega)
    have hdK : d ∈ K.faces := ⟨C.down_closed hdC (Finset.subset_insert v d) hdne, hvd⟩
    obtain ⟨y, hy⟩ := hdne
    have hyK : y ∈ K'.space := by
      rw [hK'K.space_eq]
      exact SimplicialComplex.mem_space_iff.2 ⟨d, hdK, subset_convexHull ℝ _ hy⟩
    obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 hyK
    exact ⟨s, hs⟩
  have hC' : IsConeComplex C' v (c + 1) := Stage.isConeComplex_cone hK'f hv' hpure (Or.inr hK'ne)
  have hC'f : C'.faces.Finite := hC'.finite
  have hAskel : ∀ k, ∀ x ∈ (A k : Set E) ∩ C'.space, x ∈ coneSkelSpace C' v c := by
    intro k x ⟨hxA, hxC⟩
    rw [hC'C, ← hcone] at hxC
    obtain ⟨s, hs, hsc, hxs⟩ := hK'cov k x ⟨hxA, hxC⟩
    have hvs : v ∉ s := hv'.notMem_of_mem_faces hs
    refine ⟨insert v s, SimplicialComplex.insert_mem_cone_faces hv' hs, ?_, by
      rwa [Finset.coe_insert]⟩
    rw [Finset.erase_insert hvs]
    have := hAdim k
    omega
  /- S2: adapt `g`'s complex to the faces of `C'` and the cells `A k ∩ σ` -/
  have : Finite C'.faces := hC'f.to_subtype
  let Dc : Option (Fin n) × C'.faces → Set E := fun i => match i.1 with
    | none => convexHull ℝ ((i.2 : Finset E) : Set E)
    | some k => (A k : Set E) ∩ convexHull ℝ ((i.2 : Finset E) : Set E)
  have hDc : ∀ i, TauCeti.IsConvexPolyhedron (Dc i) := by
    rintro ⟨_ | k, f⟩
    · exact (C'.indep f.2).isConvexPolyhedron_convexHull
    · exact (isConvexPolyhedron_affineSubspace (A k)).inter
        (C'.indep f.2).isConvexPolyhedron_convexHull
  obtain ⟨N, hNJ, hNf, hadN, -⟩ := exists_isSubdivision_adapted (F := E) hJf hDc
    (X := ∅) (f := fun (m : Empty) => (id : E → E)) (fun m => m.elim)
  have hgN := hgJ.of_isSubdivision hNJ
  have hNC : N.space = C'.space := hNJ.space_eq.trans (hJC.space_eq.trans hC'C.symm)
  -- every face of `N` through a point of `A k` lies in `A k`
  have hNA : ∀ σ ∈ N.faces, ∀ k, ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)),
      x ∈ (A k : Set E) → convexHull ℝ (σ : Set E) ⊆ A k := by
    intro σ hσ k x hx hxA
    have hxC : x ∈ C'.space :=
      hNC ▸ SimplicialComplex.convexHull_subset_space hσ (intrinsicInterior_subset hx)
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.1 hxC
    exact (hadN σ hσ (some k, ⟨f, hf⟩) ⟨x, hx, hxA, hxf⟩).trans inter_subset_left
  have hNskel : ∀ σ ∈ N.faces, ∀ x ∈ intrinsicInterior ℝ (convexHull ℝ (σ : Set E)),
      x ∈ coneSkelSpace C' v c → ∃ f ∈ C'.faces, (f.erase v).card ≤ c ∧
        convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (f : Set E) := by
    intro σ hσ x hx ⟨f, hf, hfc, hxf⟩
    exact ⟨f, hf, hfc, hadN σ hσ (none, ⟨f, hf⟩) ⟨x, hx, hxf⟩⟩
  set TL₀ := subcomplexIn N (⋃ k, (A k : Set E))
  set T₀ := subcomplexIn N (coneSkelSpace C' v c)
  have hTL₀f : TL₀.faces.Finite := finite_faces_subcomplexIn hNf _
  have hT₀f : T₀.faces.Finite := finite_faces_subcomplexIn hNf _
  have hTL₀A : ∀ σ ∈ TL₀.faces, ∃ k, convexHull ℝ (σ : Set E) ⊆ A k := by
    intro σ hσ
    obtain ⟨x, hx⟩ := nonempty_intrinsicInterior_of_mem_faces hσ.1
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hσ.2 (intrinsicInterior_subset hx))
    exact ⟨k, hNA σ hσ.1 k x hx hk⟩
  have hTL₀sp : TL₀.space = (⋃ k, (A k : Set E)) ∩ C'.space := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact ⟨hσ.2 hxσ, hNC ▸ SimplicialComplex.convexHull_subset_space hσ.1 hxσ⟩
    · rintro x ⟨hxA, hxC⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hxA
      obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior
        (hNC.symm ▸ hxC)
      exact SimplicialComplex.mem_space_iff.2 ⟨σ, ⟨hσ, (hNA σ hσ k x hxσ hk).trans
        (subset_iUnion (fun k => (A k : Set E)) k)⟩, intrinsicInterior_subset hxσ⟩
  have hT₀sp : T₀.space = coneSkelSpace C' v c := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact hσ.2 hxσ
    · intro x hx
      have hxC : x ∈ N.space := hNC ▸ coneSkelSpace_subset hx
      obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior hxC
      obtain ⟨f, hf, hfc, hσf⟩ := hNskel σ hσ x hxσ hx
      refine SimplicialComplex.mem_space_iff.2 ⟨σ, ⟨hσ, hσf.trans fun y hy => ?_⟩,
        intrinsicInterior_subset hxσ⟩
      exact ⟨f, hf, hfc, hy⟩
  have hTL₀T₀ : TL₀ ≤ T₀ := by
    intro σ hσ
    refine ⟨hσ.1, fun y hy => hAskel ?_ y ⟨?_, ?_⟩⟩
    · exact (hTL₀A σ hσ).choose
    · exact (hTL₀A σ hσ).choose_spec hy
    · exact hNC ▸ SimplicialComplex.convexHull_subset_space hσ.1 hy
  have hgTL₀ : IsPLEmbedding TL₀ g :=
    ⟨fun σ hσ => hgN.affine σ hσ.1, hgN.injOn.mono fun x hx => by
      obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact SimplicialComplex.mem_space_iff.2 ⟨σ, hσ.1, hxσ⟩⟩
  obtain ⟨TL, K₀, hTLsub, hTLf, hsimp⟩ := exists_isSubdivision_fst_simplicial hTL₀f hgTL₀
  obtain ⟨T, hTsub, hTres, hTf⟩ := hTLsub.exists_finite_extension hTL₀T₀ hT₀f hTLf
  have hTLT : TL ≤ T := fun σ hσ => by
    rw [← hTres] at hσ; exact (SimplicialComplex.mem_restrict_faces.1 hσ).1
  have hTsp : T.space = coneSkelSpace C' v c := hTsub.space_eq.trans hT₀sp
  have hTskel : ∀ s ∈ T.faces, ∃ f ∈ C'.faces, (f.erase v).card ≤ c ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (f : Set E) := by
    intro s hs
    obtain ⟨σ, hσ, hsσ⟩ := hTsub.exists_convexHull_subset hs
    obtain ⟨x, hx⟩ := nonempty_intrinsicInterior_of_mem_faces hσ
    obtain ⟨f, hf, hfc, hσf⟩ := hNskel σ hσ.1 x hx (hσ.2 (intrinsicInterior_subset hx))
    exact ⟨f, hf, hfc, hsσ.trans hσf⟩
  have hTLA : ∀ s ∈ TL.faces, ∃ k, convexHull ℝ (s : Set E) ⊆ A k := by
    intro s hs
    obtain ⟨σ, hσ, hsσ⟩ := hTLsub.exists_convexHull_subset hs
    obtain ⟨k, hk⟩ := hTL₀A σ hσ
    exact ⟨k, hsσ.trans hk⟩
  have hcardTL : ∀ s ∈ TL.faces, s.card ≤ c := by
    intro s hs
    obtain ⟨k, hk⟩ := hTLA s hs
    have := card_le_of_subset_affineSubspace hs ((subset_convexHull ℝ _).trans hk)
    have := hAdim k
    omega
  have hTLsp : TL.space = (⋃ k, (A k : Set E)) ∩ C'.space := hTLsub.space_eq.trans hTL₀sp
  have hvTL : v ∉ TL.space := by
    rw [hTLsp]
    rintro ⟨h, -⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hvA k hk
  have hlines : ∀ y, y ≠ v → {t : ℝ | v + t • (y - v) ∈ TL.space}.Finite := by
    intro y _
    refine (Set.finite_iUnion fun k => (subsingleton_line_inter (hvA k) y).finite).subset ?_
    intro t ht
    rw [mem_ofPred_eq, hTLsp] at ht
    obtain ⟨k, hk⟩ := mem_iUnion.1 ht.1
    exact mem_iUnion.2 ⟨k, hk⟩
  have hLTL : ∀ x ∈ C'.space, g x ∈ closure (doublePts (g '' C'.space)) → x ∈ TL.space := by
    intro x hx hdp
    rw [hTLsp]
    refine ⟨hAcov ⟨hC'C ▸ hx, by rwa [← hC'C]⟩, hx⟩
  have hL : ∀ x ∈ C'.space, g x ∈ closure (doublePts (g '' C'.space)) →
      x ∈ coneSkelSpace C' v c := by
    intro x hx hdp
    have := hLTL x hx hdp
    rw [hTLsp] at this
    obtain ⟨k, hk⟩ := mem_iUnion.1 this.1
    exact hAskel k x ⟨hk, hx⟩
  have hTLaff : ∀ s ∈ TL.faces, ∃ B : E →ᵃ[ℝ] F × ℝ, EqOn g B (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨σ, hσ, hsσ⟩ := hTLsub.exists_convexHull_subset hs
    obtain ⟨B, hB⟩ := hgN.affine σ hσ.1
    exact ⟨B, hB.mono hsσ⟩
  have hTLC : TL.space ⊆ C'.space := by rw [hTLsp]; exact inter_subset_right
  have hinj : InjOn g C'.space := hNC ▸ hgN.injOn
  have hfin : ∀ y : F, {q ∈ g '' C'.space | q.1 = y}.Finite := by rw [hC'C]; exact hce.fibres
  have hproj : ∀ q ∈ g '' C'.space, q.1 ∈ Qb := by rw [hC'C]; exact hce.proj
  /- the blisters -/
  obtain ⟨DB, Z, bot, top, e, hZ⟩ := exists_isBlisterFamily hB hC' hTf hTLT hTsp hTskel hcardTL
    hvTL hlines
  choose W hW using hZ.hull
  set P : Finset E → Finset E := fun B =>
    if h : B ∈ TL.faces ∧ B.card = c then B ∪ W B h.1 h.2 else B
  have hP : ∀ B ∈ TL.faces, B.card = c → Z B = convexHull ℝ (P B : Set E) := by
    intro B hB' hc
    simp only [P, hB', hc, and_self, ↓reduceDIte, Finset.coe_union]
    exact hW B hB' hc
  /- S3–S5: the two collapses -/
  obtain ⟨hch₁, Q₁, hQ₁f, hgQ₁, hQ₁sp⟩ := sunnyChain_sigma_all (Qb := Qb) hC' hZ hC'f hTLf hP
    hfin hproj hL hNf hgN hNC
  obtain ⟨hch₂, -⟩ := sunnyChain_raise_all (Qb := Qb) hZ hC'f hTLf hP hfin hproj hinj hTLC hTLaff
    hsimp hcardTL hLTL hQ₁f hgQ₁ hQ₁sp
  /- S6: the next configuration -/
  set K'' := skelCx K' c
  have hv'' : K''.IsConeApex v := isConeApex_of_space_subset hv' (space_skelCx_subset K' c)
  set C'' := K''.cone v hv''
  have hC'' : IsConeComplex C'' v c := by
    refine Stage.isConeComplex_cone (finite_skelCx hK'f c) hv'' (isPure_skelCx hpure) ?_
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · exact Or.inl h0
    · obtain ⟨σ, hσ⟩ := hK'ne
      obtain ⟨y, hy⟩ := K'.nonempty_of_mem_faces hσ
      exact Or.inr ⟨{y}, K'.down_closed hσ (Finset.singleton_subset_iff.2 hy)
        (Finset.singleton_nonempty y), by rw [Finset.card_singleton]; exact hpos⟩
  have hC''sp : C''.space = coneSkelSpace C' v c := space_cone_skelCx hv' c hv''
  set g' := g ∘ eG TL c bot e
  have himg : g' '' C''.space = g '' Yr C' TL v c Z top {B | B ∈ TL.faces ∧ B.card = c} := by
    rw [hC''sp, image_comp, eG_image hZ]
  have hYC : Yr C' TL v c Z top {B | B ∈ TL.faces ∧ B.card = c} ⊆ C'.space :=
    fun y hy => Y₁_subset hZ hy.1
  obtain ⟨J'', hJ''C, hJ''f, hgJ''⟩ := exists_pl_eG hZ hTLf hNf hgN hNC hC''.finite hC''sp
  -- the new cover: affine spans of the faces of `TL` with fewer than `c` vertices
  set Lw := {σ | σ ∈ TL.faces ∧ σ.card + 1 ≤ c}
  have hLwf : Lw.Finite := hTLf.subset fun _ h => h.1
  set Lf := hLwf.toFinset
  set A' : Fin Lf.card → AffineSubspace ℝ E := fun i =>
    affineSpan ℝ (((Lf.equivFin.symm i).1 : Finset E) : Set E)
  have hLf : ∀ i, (Lf.equivFin.symm i).1 ∈ TL.faces ∧
      (Lf.equivFin.symm i).1.card + 1 ≤ c := fun i =>
    (Set.Finite.mem_toFinset _).1 (Lf.equivFin.symm i).2
  refine ⟨C'', v, g', ⟨hC'', ⟨J'', hJ''C, hJ''f, hgJ''⟩, fun y => ?_, fun q hq => ?_,
    ⟨Lf.card, A', fun i => ?_, fun i => ?_, ?_⟩⟩, ?_⟩
  · rw [himg]
    exact (hfin y).subset fun q ⟨hq, hqy⟩ => ⟨image_mono hYC hq, hqy⟩
  · rw [himg] at hq
    exact hproj q (image_mono hYC hq)
  · have h1 := Stage.finrank_vectorSpan_face (hLf i).1
    have h2 := direction_affineSpan ℝ (((Lf.equivFin.symm i).1 : Finset E) : Set E)
    have := (hLf i).2
    change finrank ℝ (affineSpan ℝ (((Lf.equivFin.symm i).1 : Finset E) : Set E)).direction + 2 ≤ c
    rw [h2]
    omega
  · obtain ⟨k, hk⟩ := hTLA _ (hLf i).1
    intro hvi
    exact hvA k (affineSpan_le.2 ((subset_convexHull ℝ _).trans hk) hvi)
  · rintro x ⟨hx, hdp⟩
    rw [himg] at hdp
    rw [hC''sp] at hx
    obtain ⟨σ, hσ, hσc, hxσ⟩ := mem_lowFace_of_double hZ hLTL hcardTL hx hdp
    have hσL : σ ∈ Lf := (Set.Finite.mem_toFinset _).2 ⟨hσ, hσc⟩
    refine mem_iUnion.2 ⟨Lf.equivFin ⟨σ, hσL⟩, ?_⟩
    simp only [A', Equiv.symm_apply_apply]
    exact convexHull_subset_affineSpan _ hxσ
  · rw [himg, ← hC'C]
    exact hch₁.trans hch₂

/-- **One stage of Lemma 23 for the domains `ℝ^m`**, in the form
`TopComb.Lemma23Start.lemma23Stmt_of_stage` consumes. -/
theorem lemma23StageStmt_fin (hB : BlisterFrStmt) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (m : ℕ)
      (Q : Set F), Lemma23StageStmt (Fin m → ℝ) Q :=
  fun _ _ _ _ _ Q => lemma23StageStmt_of_blisterFr hB Q

/-- **Zeeman's Lemma 23** from the blister statement and the start lemma. The start lemma
(`hstart`) is the form of `TopComb.Lemma23Start.lemma23Stmt_of_stage`, taken as a hypothesis. -/
theorem lemma23Stmt_of_blisterFr (hB : BlisterFrStmt)
    (hstart : (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (m : ℕ) (Q : Set F), Lemma23StageStmt (Fin m → ℝ) Q) → Lemma23Stmt) : Lemma23Stmt :=
  hstart (lemma23StageStmt_fin hB)

end Stage23

end TopComb
