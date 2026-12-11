module

public import TopComb.Unknot.Lemma23Blister

@[expose] public section

/-!
# Lemma 23 assembly: `C ↘ C₀ ∪ Z` as a sunny chain (steps S3–S4)

One stage of Lemma 23 (`TopComb.Unknot.Lemma23Stage`) starts from `g |C|`, where `C` is a
cone configuration with top simplices `Σ = v * D` (`#D = c + 1`). The blisters `Z B`
(`TopComb.Stage23.IsBlisterFamily`) hang in the top simplices. In every top simplex the region
`R = cl(Σ \ ⋃ Z)` under the blisters collapses along `u = v − ŵ` onto its topmost points. Taken
over all top simplices, this is a sunny chain from `g |C|` to `g (|C₀| ∪ ⋃ Z)`
(`TopComb.Stage23.sunnyChain_sigma_all`).

**Steps.**
* **One top simplex** (`TopComb.Stage23.step_sigma`) is `TopComb.Stage.sunnyChain_sigma`.
  * The current complex is first re-adapted to the faces of `C` and to the Carathéodory pieces of
    the blisters (`TopComb.Stage23.exists_adapted`).
  * Freeness (`hloc`): a non-topmost point of the region lies on no facet `v * (D \ {d})`. So
    every face of the current complex through it lies in a face of `C` containing `D`, which
    lies in `Σ` (`TopComb.Stage23.face_subset_simplex`).
  * Sunniness (`hnd`): the pulled-back double points lie in `|C₀|`, and `|C₀| ∩ Σ` is the union of
    the facets through `v`, which are topmost.
* **The removed sets** `rem D` lie in `Σ_D \ |C₀|`, miss every blister, and are disjoint for
  different `D`.
* **What is left** is `|C₀| ∪ ⋃ Z` (`TopComb.Stage23.diff_iUnion_rem`): a topmost point of the region
  off the blisters lies on a facet through `v`, because from any other point a small step up stays
  in `Σ` (`TopComb.Stage23.exists_add_smul_mem_simplex`).
-/

noncomputable section

open Set Geometry Metric

namespace TopComb

namespace Stage23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Generic facts -/

theorem sub_mem_vectorSpan_of_mem_convexHull {s : Set E} {x y : E} (hx : x ∈ convexHull ℝ s)
    (hy : y ∈ convexHull ℝ s) : y - x ∈ vectorSpan ℝ s := by
  rw [← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hy)
    (convexHull_subset_affineSpan _ hx)

theorem finsetCentroid_mem_convexHull {D : Finset E} (h : D.Nonempty) :
    finsetCentroid D ∈ convexHull ℝ (D : Set E) := by
  rw [Finset.mem_convexHull']
  refine ⟨fun _ => (D.card : ℝ)⁻¹, fun _ _ => by positivity, ?_, rfl⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
  exact_mod_cast h.card_pos.ne'

/-- The apex of an affinely independent `insert v D` is off the affine span of `D`. -/
theorem notMem_affineSpan_of_insert {v : E} {D : Finset E} [DecidableEq E]
    (hind : AffineIndependent ℝ ((↑) : ↥((insert v D : Finset E) : Set E) → E)) (hvD : v ∉ D) :
    v ∉ affineSpan ℝ (D : Set E) := by
  have h : AffineIndepOn ℝ id (insert v (D : Set E)) := by
    unfold AffineIndepOn; rw [← Finset.coe_insert]; exact hind
  have := ((affineIndepOn_insert (k := ℝ) (p := id)
    (show v ∉ (D : Set E) from fun h => hvD h)).1 h).2
  simpa using this

/-- The direction `u = v − ŵ` is nonzero. -/
theorem upDir_ne_zero {v : E} {D : Finset E} [DecidableEq E]
    (hind : AffineIndependent ℝ ((↑) : ↥((insert v D : Finset E) : Set E) → E)) (hvD : v ∉ D)
    (hD : D.Nonempty) : v - finsetCentroid D ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  exact notMem_affineSpan_of_insert hind hvD
    (h ▸ convexHull_subset_affineSpan _ (finsetCentroid_mem_convexHull hD))

/-- The affinely independent subsets of a finite set (Carathéodory pieces). -/
def pieces (P : Finset E) : Set (Finset E) :=
  {t | t ⊆ P ∧ AffineIndependent ℝ ((↑) : ↥(t : Set E) → E)}

theorem pieces_finite (P : Finset E) : (pieces P).Finite :=
  (P.powerset.finite_toSet).subset fun _ ht => Finset.mem_coe.2 (Finset.mem_powerset.2 ht.1)

theorem convexHull_eq_iUnion_pieces (P : Finset E) :
    convexHull ℝ (P : Set E) = ⋃ t ∈ pieces P, convexHull ℝ (t : Set E) := by
  rw [convexHull_eq_union]
  ext x
  simp only [mem_iUnion, pieces, mem_ofPred_eq, exists_prop, Finset.coe_subset, and_assoc]
  exact Iff.rfl

theorem convexHull_pieces_subset {P t : Finset E} (ht : t ∈ pieces P) :
    convexHull ℝ (t : Set E) ⊆ convexHull ℝ (P : Set E) :=
  convexHull_mono (Finset.coe_subset.2 ht.1)

/-! ### Adapting the current complex -/

section Adapt

variable [FiniteDimensional ℝ E]

/-- `Q` is **adapted** to the family of simplices `cells`: a face whose open simplex meets one of
them lies in it. -/
def IsAdapted (Q : SimplicialComplex ℝ E) (cells : Set (Finset E)) : Prop :=
  ∀ q ∈ Q.faces, ∀ t ∈ cells,
    (intrinsicInterior ℝ (convexHull ℝ (q : Set E)) ∩ convexHull ℝ (t : Set E)).Nonempty →
      convexHull ℝ (q : Set E) ⊆ convexHull ℝ (t : Set E)

/-- **Re-adapting**: a finite PL embedding has a subdivision adapted to finitely many affinely
independent simplices. -/
theorem exists_adapted {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : SimplicialComplex ℝ E} (hQ : Q.faces.Finite) {g : E → F × ℝ} (hg : IsPLEmbedding Q g)
    {cells : Set (Finset E)} (hcf : cells.Finite)
    (hci : ∀ t ∈ cells, AffineIndependent ℝ ((↑) : ↥(t : Set E) → E)) :
    ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧ Q'.space = Q.space ∧
      IsAdapted Q' cells := by
  have : Finite cells := hcf.to_subtype
  obtain ⟨Q', hQ'Q, hQ'f, hadapt, -⟩ := exists_isSubdivision_adapted (F := E) hQ
    (D := fun t : cells => convexHull ℝ ((t : Finset E) : Set E))
    (fun t => (hci t.1 t.2).isConvexPolyhedron_convexHull)
    (X := ∅) (f := fun (m : Empty) => (id : E → E)) (fun m => m.elim)
  exact ⟨Q', hQ'f, hg.of_isSubdivision hQ'Q, hQ'Q.space_eq,
    fun q hq t ht hne => hadapt q hq ⟨t, ht⟩ hne⟩

/-- In an adapted complex whose space lies in `|C|`, every face lies in a face of `C`. -/
theorem IsAdapted.exists_face {Q C : SimplicialComplex ℝ E} {cells : Set (Finset E)}
    (h : IsAdapted Q cells) (hC : C.faces ⊆ cells) (hQC : Q.space ⊆ C.space) {q : Finset E}
    (hq : q ∈ Q.faces) : ∃ f ∈ C.faces, convexHull ℝ (q : Set E) ⊆ convexHull ℝ (f : Set E) := by
  obtain ⟨y, hy⟩ := nonempty_intrinsicInterior_of_mem_faces hq
  have hyC := hQC (SimplicialComplex.convexHull_subset_space hq (intrinsicInterior_subset hy))
  obtain ⟨f, hf, hyf⟩ := SimplicialComplex.mem_space_iff.1 hyC
  exact ⟨f, hf, h q hq f (hC hf) ⟨y, hy, hyf⟩⟩

end Adapt

/-! ### The top simplices and their regions -/

section Sigma

variable [DecidableEq E]

/-- The blisters hanging in the top simplex `v * D`. -/
def BIdx (TL : SimplicialComplex ℝ E) (c : ℕ) (DB : Finset E → Finset E) (D : Finset E) :
    Type _ :=
  {B : Finset E // B ∈ TL.faces ∧ B.card = c ∧ DB B = D}

omit [DecidableEq E] in
theorem finite_bIdx {TL : SimplicialComplex ℝ E} (hTL : TL.faces.Finite) (c : ℕ)
    (DB : Finset E → Finset E) (D : Finset E) : Finite (BIdx TL c DB D) :=
  (hTL.subset (t := {B | B ∈ TL.faces ∧ B.card = c ∧ DB B = D}) fun _ hB => hB.1).to_subtype

/-- The region under the blisters of `v * D`. -/
def rg (TL : SimplicialComplex ℝ E) (c : ℕ) (DB : Finset E → Finset E) (Z : Finset E → Set E)
    (v : E) (D : Finset E) : Set E :=
  Stage.region (convexHull ℝ (insert v (D : Set E))) (fun i : BIdx TL c DB D => Z i.1)

/-- The points removed in `v * D` by steps S3–S4: the region minus its topmost points. -/
def rem (TL : SimplicialComplex ℝ E) (c : ℕ) (DB : Finset E → Finset E) (Z : Finset E → Set E)
    (v : E) (D : Finset E) : Set E :=
  rg TL c DB Z v D \ Cyl.topSet (rg TL c DB Z v D) (v - finsetCentroid D)

/-- `D` spans a top simplex `v * D` of the cone configuration `C`. -/
def IsTop (C : SimplicialComplex ℝ E) (v : E) (c : ℕ) (D : Finset E) : Prop :=
  v ∉ D ∧ D.card = c + 1 ∧ insert v D ∈ C.faces

theorem finite_isTop {C : SimplicialComplex ℝ E} (hC : C.faces.Finite) (v : E) (c : ℕ) :
    {D | IsTop C v c D}.Finite := by
  refine (hC.image fun f => f.erase v).subset fun D hD => ⟨insert v D, hD.2.2, ?_⟩
  exact Finset.erase_insert hD.1

variable {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} {D : Finset E}

theorem IsTop.nonempty (hD : IsTop C v c D) : D.Nonempty :=
  Finset.card_pos.1 (by rw [hD.2.1]; omega)

theorem IsTop.indep (hD : IsTop C v c D) :
    AffineIndependent ℝ ((↑) : ↥((insert v D : Finset E) : Set E) → E) :=
  C.indep hD.2.2

theorem IsTop.simplex_subset (hD : IsTop C v c D) :
    convexHull ℝ (insert v (D : Set E)) ⊆ C.space := by
  rw [← Finset.coe_insert]; exact SimplicialComplex.convexHull_subset_space hD.2.2

/-- Moving up from a facet through `v` leaves `v * D`. -/
theorem IsTop.facet_up [FiniteDimensional ℝ E] (hD : IsTop C v c D) {d : E} (hd : d ∈ D) {x : E}
    (hx : x ∈ convexHull ℝ (insert v ((D.erase d : Finset E) : Set E))) {t : ℝ} (ht : 0 < t) :
    x + t • (v - finsetCentroid D) ∉ convexHull ℝ (insert v (D : Set E)) :=
  Stage.add_smul_not_mem_simplex hD.1 hD.nonempty hD.indep hd hx ht

/-- **A face of `C` through a point of `v * D` off the facets through `v` lies in `v * D`.** -/
theorem face_subset_simplex (hC : IsConeComplex C v (c + 1)) (hD : IsTop C v c D) {x : E}
    (hxf : ∀ d ∈ D, x ∉ convexHull ℝ (insert v ((D.erase d : Finset E) : Set E)))
    (hxS : x ∈ convexHull ℝ (insert v (D : Set E))) {f : Finset E} (hf : f ∈ C.faces)
    (hxf' : x ∈ convexHull ℝ (f : Set E)) :
    convexHull ℝ (f : Set E) ⊆ convexHull ℝ (insert v (D : Set E)) := by
  rw [← Finset.coe_insert] at hxS ⊢
  have hx := C.inter_subset_convexHull hf hD.2.2 ⟨hxf', hxS⟩
  have hDf : D ⊆ f := by
    intro d hd
    by_contra hdf
    apply hxf d hd
    refine convexHull_mono ?_ hx
    rintro y ⟨hyf, hyS⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hyS) with rfl | hy
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (Finset.mem_erase.2 ⟨by rintro rfl; exact hdf hyf, hy⟩)
  obtain ⟨d', hvd', hd'c, -, hfd'⟩ := hC.pure' hf
  have hDd' : D ⊆ d' := fun y hy =>
    (Finset.mem_insert.1 (hfd' (hDf hy))).resolve_left fun h => hD.1 (h ▸ hy)
  have : D = d' := Finset.eq_of_subset_of_card_le hDd' (by rw [hd'c, hD.2.1])
  subst this
  exact convexHull_mono (Finset.coe_subset.2 hfd')

/-- Two different top simplices meet inside `|C₀|`. -/
theorem simplex_inter_subset {D' : Finset E} (hD : IsTop C v c D) (hD' : IsTop C v c D')
    (hne : D ≠ D') :
    convexHull ℝ (insert v (D : Set E)) ∩ convexHull ℝ (insert v (D' : Set E)) ⊆
      coneSkelSpace C v c := by
  intro x hx
  rw [← Finset.coe_insert, ← Finset.coe_insert] at hx
  have hx' := C.inter_subset_convexHull hD.2.2 hD'.2.2 hx
  rw [← Finset.coe_inter] at hx'
  have hsub : insert v D ∩ insert v D' ⊆ insert v D := Finset.inter_subset_left
  have hne' : (insert v D ∩ insert v D').Nonempty := ⟨v, by simp⟩
  refine ⟨_, C.down_closed hD.2.2 hsub hne', ?_, hx'⟩
  have h1 : (insert v D ∩ insert v D').erase v ⊆ D ∩ D' := by
    intro y hy
    obtain ⟨hyv, hy⟩ := Finset.mem_erase.1 hy
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hy
    exact Finset.mem_inter.2 ⟨(Finset.mem_insert.1 h1).resolve_left hyv,
      (Finset.mem_insert.1 h2).resolve_left hyv⟩
  have h2 : (D ∩ D').card < D.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, ?_⟩)
    intro h
    have hDD' : D ⊆ D' := h ▸ Finset.inter_subset_right
    exact hne (Finset.eq_of_subset_of_card_le hDD' (by rw [hD.2.1, hD'.2.1]))
  have := Finset.card_le_card h1
  rw [hD.2.1] at h2
  omega

/-! ### The regions -/

variable {TL : SimplicialComplex ℝ E} {DB : Finset E → Finset E}
  {Z bot top : Finset E → Set E} {e : Finset E → E → E}

omit [DecidableEq E] in
theorem rg_subset (D : Finset E) : rg TL c DB Z v D ⊆ convexHull ℝ (insert v (D : Set E)) :=
  Stage.region_subset ((Set.toFinite _).isClosed_convexHull ℝ)

/-- (H) gives the up-closedness of a blister in its top simplex. -/
theorem IsBlisterFamily.upClosed (hZ : IsBlisterFamily C v c TL DB Z bot top e) {B : Finset E}
    (hB : B ∈ TL.faces) (hc : B.card = c) :
    Stage.UpClosed (Z B) (convexHull ℝ (insert v (DB B : Set E))) (v - finsetCentroid (DB B)) := by
  intro p hp t ht hpt
  obtain ⟨s, hs0, -, hseg, hout⟩ := hZ.up B hB hc p hp
  have hts : t ≤ s := by
    by_contra h
    exact hout t (lt_of_not_ge h) hpt
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simpa using hseg (left_mem_segment ℝ _ _)
  · exact hseg (Cyl.add_smul_mem_segment p _ (ht'.trans_le hts) ht hts)

theorem IsBlisterFamily.isClosed (hZ : IsBlisterFamily C v c TL DB Z bot top e) {B : Finset E}
    (hB : B ∈ TL.faces) (hc : B.card = c) : IsClosed (Z B) := by
  obtain ⟨W, hW⟩ := hZ.hull B hB hc
  rw [hW, ← Finset.coe_union]
  exact (Finset.finite_toSet _).isClosed_convexHull ℝ

variable [FiniteDimensional ℝ E]

/-- A point of a facet through `v` is topmost in the region. -/
theorem mem_topSet_of_facet (hD : IsTop C v c D) {x : E} (hx : x ∈ rg TL c DB Z v D) {d : E}
    (hd : d ∈ D) (hxd : x ∈ convexHull ℝ (insert v ((D.erase d : Finset E) : Set E))) :
    x ∈ Cyl.topSet (rg TL c DB Z v D) (v - finsetCentroid D) :=
  ⟨hx, fun _ ht h => hD.facet_up hd hxd ht (rg_subset D h)⟩

/-- **The removed points lie in `Σ_D \ |C₀|`.** -/
theorem rem_subset (hD : IsTop C v c D) :
    rem TL c DB Z v D ⊆ convexHull ℝ (insert v (D : Set E)) \ coneSkelSpace C v c := by
  rintro x ⟨hx, hxT⟩
  refine ⟨rg_subset D hx, fun hx0 => hxT ?_⟩
  have := inter_simplex_subset hD.2.2 hD.1 hD.2.1
    ⟨hx0, rg_subset D hx⟩
  obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 this
  exact mem_topSet_of_facet hD hx hd hxd

/-- **The removed points miss every blister.** -/
theorem rem_disjoint_blister (hZ : IsBlisterFamily C v c TL DB Z bot top e) (hD : IsTop C v c D) {B : Finset E} (hB : B ∈ TL.faces)
    (hc : B.card = c) : Z B ∩ rem TL c DB Z v D = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hxZ, hxR, hxT⟩
  have hsimp := (hZ.simplex B hB hc)
  by_cases hBD : DB B = D
  · subst hBD
    obtain ⟨t, ht, hxt⟩ : ∃ t : ℝ, 0 < t ∧ x + t • (v - finsetCentroid (DB B)) ∈
        rg TL c DB Z v (DB B) := by
      by_contra h
      push Not at h
      exact hxT ⟨hxR, fun t ht h' => h t ht h'⟩
    have hV : ∀ x ∈ convexHull ℝ (insert v (DB B : Set E)), ∀ y ∈ convexHull ℝ
        (insert v (DB B : Set E)), y - x ∈ vectorSpan ℝ (insert v (DB B : Set E)) :=
      fun x hx y hy => sub_mem_vectorSpan_of_mem_convexHull hx hy
    have hup := hZ.upClosed hB hc
    have hxtZ := hup x hxZ t ht.le (rg_subset _ hxt)
    exact Stage.not_mem_region (i := (⟨B, hB, hc, rfl⟩ : BIdx TL c DB (DB B))) hV hsimp.2.2.2
      (hZ.uint B hB hc) hup hxZ ht hxtZ ht le_rfl hxt
  · have hBtop : IsTop C v c (DB B) := ⟨hsimp.1, hsimp.2.1, hsimp.2.2.1⟩
    have h1 := rem_subset hD ⟨hxR, hxT⟩
    exact h1.2 (simplex_inter_subset hBtop hD hBD ⟨hsimp.2.2.2 hxZ, h1.1⟩)

omit [FiniteDimensional ℝ E] in
/-- **Topmost points of the region lie in `|C₀|` or in a blister.** -/
theorem topSet_subset (hZ : IsBlisterFamily C v c TL DB Z bot top e) (hTL : TL.faces.Finite) (hD : IsTop C v c D) {x : E}
    (hx : x ∈ Cyl.topSet (rg TL c DB Z v D) (v - finsetCentroid D)) :
    x ∈ coneSkelSpace C v c ∪ ⋃ i : BIdx TL c DB D, Z i.1 := by
  have := finite_bIdx hTL c DB D
  set U := ⋃ i : BIdx TL c DB D, Z i.1
  by_cases hxU : x ∈ U
  · exact Or.inr hxU
  left
  have hxS := rg_subset D hx.1
  by_cases hfac : ∃ d ∈ D, x ∈ convexHull ℝ (insert v ((D.erase d : Finset E) : Set E))
  · obtain ⟨d, hd, hxd⟩ := hfac
    exact facet_subset_coneSkelSpace hD.2.2 hD.1 hD.2.1 hd hxd
  push Not at hfac
  exfalso
  obtain ⟨ε, hε, hup⟩ := exists_add_smul_mem_simplex hD.1 hD.nonempty hD.indep hxS hfac
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun i => hZ.isClosed i.2.1 i.2.2.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUc.isOpen_compl x hxU
  set u := v - finsetCentroid D
  set t := min (ε / 2) (δ / (2 * (‖u‖ + 1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  have hmem := hup t ht.le htε
  have hdist : x + t • u ∈ ball x δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : t ≤ δ / (2 * (‖u‖ + 1)) := min_le_right _ _
    have h2 : t * ‖u‖ ≤ δ / (2 * (‖u‖ + 1)) * (‖u‖ + 1) :=
      mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
    have h3 : δ / (2 * (‖u‖ + 1)) * (‖u‖ + 1) = δ / 2 := by
      field_simp
    linarith
  exact hx.2 t ht (subset_closure ⟨hmem, hball hdist⟩)

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- A point of `v * D` outside the region lies in a blister of `v * D`. -/
theorem mem_blister_of_not_mem_rg {x : E} (hxS : x ∈ convexHull ℝ (insert v (D : Set E)))
    (hx : x ∉ rg TL c DB Z v D) : x ∈ ⋃ i : BIdx TL c DB D, Z i.1 := by
  by_contra h
  exact hx (subset_closure ⟨hxS, h⟩)

/-- The simplices to adapt to: the faces of `C` and the Carathéodory pieces of the blisters. -/
def cells (C TL : SimplicialComplex ℝ E) (c : ℕ) (P : Finset E → Finset E) : Set (Finset E) :=
  C.faces ∪ ⋃ B ∈ {B | B ∈ TL.faces ∧ B.card = c}, pieces (P B)

omit [DecidableEq E] [FiniteDimensional ℝ E] in
theorem cells_finite (hCf : C.faces.Finite) (hTL : TL.faces.Finite) (P : Finset E → Finset E) :
    (cells C TL c P).Finite :=
  hCf.union (Set.Finite.biUnion (hTL.subset (t := {B | B ∈ TL.faces ∧ B.card = c})
    fun _ hB => hB.1) fun _ _ => pieces_finite _)

omit [DecidableEq E] [FiniteDimensional ℝ E] in
theorem cells_indep {P : Finset E → Finset E} {t : Finset E} (ht : t ∈ cells C TL c P) :
    AffineIndependent ℝ ((↑) : ↥(t : Set E) → E) := by
  rcases ht with ht | ht
  · exact C.indep ht
  · obtain ⟨B, -, hB⟩ := mem_iUnion₂.1 ht
    exact hB.2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Qb : Set F}

/-- **Steps S3–S4 in one top simplex**, transported through `g`:
`TopComb.Stage.sunnyChain_sigma`. -/
theorem step_sigma (hC : IsConeComplex C v (c + 1)) (hZ : IsBlisterFamily C v c TL DB Z bot top e)
    (hCf : C.faces.Finite) (hTL : TL.faces.Finite) {P : Finset E → Finset E}
    (hP : ∀ B ∈ TL.faces, B.card = c → Z B = convexHull ℝ (P B : Set E)) {g : E → F × ℝ}
    (hfin : ∀ y : F, {q ∈ g '' C.space | q.1 = y}.Finite) (hproj : ∀ q ∈ g '' C.space, q.1 ∈ Qb)
    (hL : ∀ x ∈ C.space, g x ∈ closure (doublePts (g '' C.space)) → x ∈ coneSkelSpace C v c)
    {Q : SimplicialComplex ℝ E} (hQ : Q.faces.Finite) (hg : IsPLEmbedding Q g)
    (hQC : Q.space ⊆ C.space) (hD : IsTop C v c D)
    (hSQ : convexHull ℝ (insert v (D : Set E)) ⊆ Q.space) :
    SunnyChain Qb (g '' Q.space) (g '' (Q.space \ rem TL c DB Z v D)) ∧
      ∃ Q' : SimplicialComplex ℝ E, Q'.faces.Finite ∧ IsPLEmbedding Q' g ∧
        Q'.space = Q.space \ rem TL c DB Z v D := by
  obtain ⟨Q₁, hQ₁f, hg₁, hQ₁sp, had⟩ := exists_adapted hQ hg (cells_finite hCf hTL P)
    (fun t ht => cells_indep ht)
  rw [← hQ₁sp] at hSQ hQC ⊢
  have := finite_bIdx hTL c DB D
  set κ := ↥(⋃ i : BIdx TL c DB D, pieces (P i.1))
  have : Finite κ := (Set.finite_iUnion fun i : BIdx TL c DB D => pieces_finite (P i.1)).to_subtype
  set S := convexHull ℝ (insert v (D : Set E))
  set u := v - finsetCentroid D
  have hpiece : ∀ k : κ, ∃ i : BIdx TL c DB D, (k : Finset E) ∈ pieces (P i.1) := fun k =>
    mem_iUnion.1 k.2
  have hΔZ : ∀ k : κ, ∃ i : BIdx TL c DB D, convexHull ℝ ((k : Finset E) : Set E) ⊆ Z i.1 := by
    intro k
    obtain ⟨i, hi⟩ := hpiece k
    exact ⟨i, by rw [hP i.1 i.2.1 i.2.2.1]; exact convexHull_pieces_subset hi⟩
  have hZΔ : (⋃ i : BIdx TL c DB D, Z i.1) = ⋃ k : κ, convexHull ℝ ((k : Finset E) : Set E) := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [hP i.1 i.2.1 i.2.2.1, convexHull_eq_iUnion_pieces] at hi
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hi
      exact mem_iUnion.2 ⟨⟨t, mem_iUnion.2 ⟨i, ht⟩⟩, hxt⟩
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      obtain ⟨i, hi⟩ := hΔZ k
      exact mem_iUnion.2 ⟨i, hi hk⟩
  have hsimp := fun i : BIdx TL c DB D => hZ.simplex i.1 i.2.1 i.2.2.1
  have hV : ∀ x ∈ S, ∀ y ∈ S, y - x ∈ vectorSpan ℝ (insert v (D : Set E)) :=
    fun x hx y hy => sub_mem_vectorSpan_of_mem_convexHull hx hy
  have hSC : S = convexHull ℝ ((insert v D : Finset E) : Set E) := by rw [Finset.coe_insert]
  have hfin₁ : ∀ y : F, {q ∈ g '' Q₁.space | q.1 = y}.Finite := fun y =>
    (hfin y).subset fun q ⟨hq, hqy⟩ => ⟨image_mono hQC hq, hqy⟩
  have hproj₁ : ∀ q ∈ g '' Q₁.space, q.1 ∈ Qb := fun q hq => hproj q (image_mono hQC hq)
  have key := Stage.sunnyChain_sigma (ι := BIdx TL c DB D) (κ := κ) hQ₁f hg₁ hfin₁ hproj₁
    (S := S) (convex_convexHull ℝ _) ((Set.toFinite _).isClosed_convexHull ℝ) hSQ hV
    (u := u) (upDir_ne_zero hD.indep hD.1 hD.nonempty)
    (Stage.uInterior_simplex hD.1 hD.nonempty hD.indep)
    (Z := fun i => Z i.1) (fun i => hZ.isClosed i.2.1 i.2.2.1)
    (fun i => by have := (hsimp i).2.2.2; rwa [i.2.2.2] at this)
    (fun i => by have := hZ.uint i.1 i.2.1 i.2.2.1; rwa [i.2.2.2] at this)
    (fun i => by have := hZ.upClosed i.2.1 i.2.2.1; rwa [i.2.2.2] at this)
    (Δ := fun k => convexHull ℝ ((k : Finset E) : Set E)) hΔZ hZΔ
    (fun q hq hne => by
      rw [hSC] at hne ⊢; exact had q hq _ (Or.inl hD.2.2) hne)
    (fun q hq k hne => by
      obtain ⟨i, hi⟩ := hpiece k
      exact had q hq _ (Or.inr (mem_iUnion₂.2 ⟨i.1, ⟨i.2.1, i.2.2.1⟩, hi⟩)) hne)
    (fun x hx hxT q hq hxq => by
      have hfac : ∀ d ∈ D, x ∉ convexHull ℝ (insert v ((D.erase d : Finset E) : Set E)) :=
        fun d hd hxd => hxT (mem_topSet_of_facet hD hx hd hxd)
      obtain ⟨f, hf, hqf⟩ := had.exists_face (fun t ht => Or.inl ht) hQC hq
      exact hqf.trans (face_subset_simplex hC hD hfac (rg_subset D hx) hf (hqf hxq)))
    (fun x hx hxT hdp => by
      have hxR : x ∈ rem TL c DB Z v D := ⟨hx, hxT⟩
      have hxC : x ∈ C.space := hD.simplex_subset (rg_subset D hx)
      have := hL x hxC (subset_closure (doublePts_mono (image_mono hQC) hdp))
      exact (rem_subset hD hxR).2 this)
  exact key

omit [FiniteDimensional ℝ E] in
theorem coneSkelSpace_subset : coneSkelSpace C v c ⊆ C.space := fun _ ⟨_, hf, _, hxf⟩ =>
  SimplicialComplex.convexHull_subset_space hf hxf

/-- **What steps S3–S4 leave**: `|C| \ ⋃ rem = |C₀| ∪ ⋃ Z`. -/
theorem diff_iUnion_rem (hC : IsConeComplex C v (c + 1))
    (hZ : IsBlisterFamily C v c TL DB Z bot top e) (hTL : TL.faces.Finite) {Ds : Set (Finset E)}
    (hDs : ∀ D, IsTop C v c D → D ∈ Ds) (hDs' : ∀ D ∈ Ds, IsTop C v c D) :
    C.space \ ⋃ D ∈ Ds, rem TL c DB Z v D =
      coneSkelSpace C v c ∪ ⋃ B ∈ {B | B ∈ TL.faces ∧ B.card = c}, Z B := by
  apply subset_antisymm
  · rintro x ⟨hxC, hxR⟩
    obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.1 hxC
    obtain ⟨d, hvd, hdc, hdC, hfd⟩ := hC.pure' hf
    have hd : IsTop C v c d := ⟨hvd, hdc, hdC⟩
    have hxS : x ∈ convexHull ℝ (insert v (d : Set E)) := by
      rw [← Finset.coe_insert]; exact convexHull_mono (Finset.coe_subset.2 hfd) hxf
    have hxR' : x ∉ rem TL c DB Z v d := fun h => hxR (mem_iUnion₂.2 ⟨d, hDs d hd, h⟩)
    have hU : (⋃ i : BIdx TL c DB d, Z i.1) ⊆ ⋃ B ∈ {B | B ∈ TL.faces ∧ B.card = c}, Z B :=
      fun y hy => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact mem_iUnion₂.2 ⟨i.1, ⟨i.2.1, i.2.2.1⟩, hi⟩
    by_cases hxg : x ∈ rg TL c DB Z v d
    · have hxT : x ∈ Cyl.topSet (rg TL c DB Z v d) (v - finsetCentroid d) := by
        by_contra h; exact hxR' ⟨hxg, h⟩
      rcases topSet_subset hZ hTL hd hxT with h | h
      · exact Or.inl h
      · exact Or.inr (hU h)
    · exact Or.inr (hU (mem_blister_of_not_mem_rg hxS hxg))
  · rintro x (hx | hx)
    · refine ⟨coneSkelSpace_subset hx, fun h => ?_⟩
      obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 h
      exact (rem_subset (hDs' D hD) hxD).2 hx
    · obtain ⟨B, ⟨hB, hc⟩, hxB⟩ := mem_iUnion₂.1 hx
      have hsimp := hZ.simplex B hB hc
      have hBtop : IsTop C v c (DB B) := ⟨hsimp.1, hsimp.2.1, hsimp.2.2.1⟩
      refine ⟨hBtop.simplex_subset (hsimp.2.2.2 hxB), fun h => ?_⟩
      obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 h
      have := rem_disjoint_blister hZ (hDs' D hD) hB hc
      exact (eq_empty_iff_forall_notMem.1 this) x ⟨hxB, hxD⟩

/-- **Steps S3–S4 for all top simplices**: `g |C| ↘ g (|C₀| ∪ ⋃ Z)` sunnily. -/
theorem sunnyChain_sigma_all (hC : IsConeComplex C v (c + 1))
    (hZ : IsBlisterFamily C v c TL DB Z bot top e) (hCf : C.faces.Finite) (hTL : TL.faces.Finite)
    {P : Finset E → Finset E} (hP : ∀ B ∈ TL.faces, B.card = c → Z B = convexHull ℝ (P B : Set E))
    {g : E → F × ℝ} (hfin : ∀ y : F, {q ∈ g '' C.space | q.1 = y}.Finite)
    (hproj : ∀ q ∈ g '' C.space, q.1 ∈ Qb)
    (hL : ∀ x ∈ C.space, g x ∈ closure (doublePts (g '' C.space)) → x ∈ coneSkelSpace C v c)
    {N : SimplicialComplex ℝ E} (hN : N.faces.Finite) (hgN : IsPLEmbedding N g)
    (hNC : N.space = C.space) :
    SunnyChain Qb (g '' C.space)
        (g '' (coneSkelSpace C v c ∪ ⋃ B ∈ {B | B ∈ TL.faces ∧ B.card = c}, Z B)) ∧
      ∃ Q : SimplicialComplex ℝ E, Q.faces.Finite ∧ IsPLEmbedding Q g ∧
        Q.space = coneSkelSpace C v c ∪ ⋃ B ∈ {B | B ∈ TL.faces ∧ B.card = c}, Z B := by
  set Ds := (finite_isTop hCf v c).toFinset
  have key : ∀ s : Finset (Finset E), s ⊆ Ds →
      SunnyChain Qb (g '' C.space) (g '' (C.space \ ⋃ D ∈ s, rem TL c DB Z v D)) ∧
        ∃ Q : SimplicialComplex ℝ E, Q.faces.Finite ∧ IsPLEmbedding Q g ∧
          Q.space = C.space \ ⋃ D ∈ s, rem TL c DB Z v D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
      exact ⟨Relation.ReflTransGen.refl, N, hN, hgN, hNC⟩
    | insert D s hDs ih =>
      intro hsub
      obtain ⟨hch, Q, hQf, hgQ, hQsp⟩ := ih ((Finset.subset_insert D s).trans hsub)
      have hD : IsTop C v c D := (Set.Finite.mem_toFinset _).1 (hsub (Finset.mem_insert_self D s))
      have hQC : Q.space ⊆ C.space := hQsp ▸ sdiff_subset
      have hSQ : convexHull ℝ (insert v (D : Set E)) ⊆ Q.space := by
        rw [hQsp]
        refine fun x hx => ⟨hD.simplex_subset hx, fun h => ?_⟩
        obtain ⟨D', hD', hxD'⟩ := mem_iUnion₂.1 h
        have hD'top : IsTop C v c D' :=
          (Set.Finite.mem_toFinset _).1 (hsub (Finset.mem_insert_of_mem hD'))
        have hne : D ≠ D' := fun h' => hDs (h' ▸ hD')
        have h1 := rem_subset hD'top hxD'
        exact h1.2 (simplex_inter_subset hD hD'top hne ⟨hx, h1.1⟩)
      obtain ⟨hch', Q', hQ'f, hgQ', hQ'sp⟩ := step_sigma hC hZ hCf hTL hP hfin hproj hL hQf hgQ
        hQC hD hSQ
      have heq : Q.space \ rem TL c DB Z v D =
          C.space \ ⋃ D' ∈ insert D s, rem TL c DB Z v D' := by
        rw [hQsp, Finset.set_biUnion_insert, sdiff_sdiff, union_comm]
      rw [heq] at hch' hQ'sp
      rw [hQsp] at hch'
      exact ⟨hch.trans hch', Q', hQ'f, hgQ', hQ'sp⟩
  obtain ⟨hch, Q, hQf, hgQ, hQsp⟩ := key Ds subset_rfl
  have heq := diff_iUnion_rem hC hZ hTL (Ds := (Ds : Set (Finset E)))
    (fun D hD => (Set.Finite.mem_toFinset _).2 hD) (fun D hD => (Set.Finite.mem_toFinset _).1 hD)
  have heq' : C.space \ ⋃ D ∈ Ds, rem TL c DB Z v D =
      coneSkelSpace C v c ∪ ⋃ B ∈ {B | B ∈ TL.faces ∧ B.card = c}, Z B := by
    rw [← heq]; simp only [Finset.mem_coe]
  rw [heq'] at hch hQsp
  exact ⟨hch, Q, hQf, hgQ, hQsp⟩

end Sigma

end Stage23

end TopComb
