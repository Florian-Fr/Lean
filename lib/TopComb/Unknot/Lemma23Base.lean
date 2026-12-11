module

public import TopComb.Unknot.SigmaStep
public import TopComb.Unknot.ConeSkeleton
public import TopComb.Unknot.SimplexDir
public import TopComb.Unknot.SubdivPure

@[expose] public section

/-!
# Lemma 23 assembly: cone bookkeeping (step S1)

Zeeman, *Seminar on combinatorial topology*, Ch. IV, Lemma 23. The steps S1–S6 of one stage are
listed in `TopComb.Unknot.Lemma23Stage`.

This file collects the combinatorial and convex facts used to assemble one stage of Lemma 23
(`TopComb.Lemma23StageStmt`) from the step engines.

* **The base of a cone configuration** (`TopComb.Stage23.baseCx`). An abstract cone configuration
  `TopComb.IsConeComplex C v c` is literally TauCeti's geometric cone on the faces avoiding the apex
  (`TopComb.Stage23.cone_baseCx`). So `TopComb.exists_subdivision_cone_skeleton` and
  `TopComb.Stage.isSubdivision_cone` apply to it.
* **Cone apexes** depend only on the underlying space, so they pass to subdivisions and
  subcomplexes (`TopComb.Stage23.isConeApex_of_space_subset`).
* **The skeleton complex** `K^{(c-1)}` (`TopComb.Stage23.skelCx`). The cone on it triangulates
  `|C₀| = coneSkelSpace C v c` (`TopComb.Stage23.space_cone_skelCx`).
* **The top simplices** `Σ = v * D`. `|C₀|` meets `Σ` only in the facets `v * (D \ {d})`
  (`TopComb.Stage23.inter_simplex_subset`). Off those facets a small step up in the direction
  `u = v − ŵ` stays in `Σ` (`TopComb.Stage23.exists_add_smul_mem_simplex`).
* **Open simplices** of a complex: a point of `conv B` off the boundary `Ḃ` lies in the open
  simplex, and the open simplex misses `Ḃ`.
* Double points are monotone (`TopComb.Stage23.doublePts_mono`).
-/

noncomputable section

open Set Geometry Filter Topology Metric

namespace TopComb

namespace Stage23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The base of a cone configuration -/

/-- The faces of `C` avoiding `v`: the base of a cone configuration. -/
def baseCx (C : SimplicialComplex ℝ E) (v : E) : SimplicialComplex ℝ E where
  faces := {s | s ∈ C.faces ∧ v ∉ s}
  isRelLowerSet_faces := fun _ hs =>
    ⟨C.nonempty_of_mem_faces hs.1, fun _ hts htne =>
      ⟨C.down_closed hs.1 hts htne, fun h => hs.2 (hts h)⟩⟩
  indep := fun hs => C.indep hs.1
  inter_subset_convexHull := fun hs ht => C.inter_subset_convexHull hs.1 ht.1

theorem mem_baseCx_faces {C : SimplicialComplex ℝ E} {v : E} {s : Finset E} :
    s ∈ (baseCx C v).faces ↔ s ∈ C.faces ∧ v ∉ s := Iff.rfl

theorem finite_baseCx {C : SimplicialComplex ℝ E} {v : E} (h : C.faces.Finite) :
    (baseCx C v).faces.Finite :=
  h.subset fun _ hs => hs.1

/-- A cone apex depends only on the underlying space: it passes to complexes with smaller space. -/
theorem isConeApex_of_space_subset {K K' : SimplicialComplex ℝ E} {v : E} (h : K.IsConeApex v)
    (hsp : K'.space ⊆ K.space) : K'.IsConeApex v :=
  ⟨fun hv => h.notMem_space (hsp hv), fun _ _ hx hy hxy => h.eq_of_mem_segment (hsp hx) (hsp hy) hxy⟩

section DecEq

variable [DecidableEq E]

/-- `IsConeComplex.cone` with the ambient decidable equality. -/
theorem _root_.TopComb.IsConeComplex.cone' {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} (h : IsConeComplex C v c)
    {s : Finset E} (hs : s ∈ C.faces) (hv : v ∉ s) : insert v s ∈ C.faces := by
  convert h.cone s hs hv

/-- `IsConeComplex.pure` with the ambient decidable equality. -/
theorem _root_.TopComb.IsConeComplex.pure' {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} (h : IsConeComplex C v c)
    {s : Finset E} (hs : s ∈ C.faces) : ∃ d : Finset E, v ∉ d ∧ d.card = c ∧
      insert v d ∈ C.faces ∧ s ⊆ insert v d := by
  obtain ⟨d, h1, h2, h3, h4⟩ := h.pure s hs
  exact ⟨d, h1, h2, by convert h3, by convert h4⟩

/-- The apex of a cone configuration is a cone apex for its base. -/
theorem isConeApex_baseCx {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} (h : IsConeComplex C v c) :
    (baseCx C v).IsConeApex v := by
  -- the apex is not in a face avoiding it
  have hnot : ∀ s ∈ C.faces, v ∉ s → v ∉ convexHull ℝ (s : Set E) := by
    intro s hs hvs hv
    have := C.inter_subset_convexHull h.apex hs ⟨by simp, hv⟩
    have hemp : (({v} : Finset E) : Set E) ∩ (s : Set E) = ∅ := by
      ext y; simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff,
        Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact hvs
    rw [hemp, convexHull_empty] at this
    exact this
  refine ⟨fun hv => ?_, fun x y hx hy hxy => ?_⟩
  · obtain ⟨s, hs, hvs⟩ := SimplicialComplex.mem_space_iff.1 hv
    exact hnot s hs.1 hs.2 hvs
  · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    have hvs := h.cone' hs.1 hs.2
    have hxvs : x ∈ convexHull ℝ ((insert v s : Finset E) : Set E) := by
      refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) ?_ hxy
      exact convexHull_mono (by simp) hys
    have hxst := C.inter_subset_convexHull hvs ht.1 ⟨hxvs, hxt⟩
    have hsub : ((insert v s : Finset E) : Set E) ∩ (t : Set E) ⊆ (s : Set E) := by
      rintro z ⟨hz1, hz2⟩
      rcases Finset.mem_insert.1 hz1 with rfl | hz
      · exact absurd hz2 ht.2
      · exact hz
    have hxs : x ∈ convexHull ℝ (s : Set E) := convexHull_mono hsub hxst
    -- `v` is off the affine span of `s`
    have hvaff : v ∉ affineSpan ℝ (s : Set E) := by
      have hind : AffineIndepOn ℝ id (insert v (s : Set E)) := by
        have := C.indep hvs
        unfold AffineIndepOn
        rw [← Finset.coe_insert]
        exact this
      have := ((affineIndepOn_insert (k := ℝ) (p := id)
        (show v ∉ (s : Set E) from fun h => hs.2 h)).1 hind).2
      simpa using this
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxy
    by_contra hne
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp only [zero_smul, zero_add] at hne
      rw [show b = 1 by linarith, one_smul] at hne
      exact hne rfl
    apply hvaff
    have hx' : a • v + b • y ∈ affineSpan ℝ (s : Set E) := convexHull_subset_affineSpan _ hxs
    have hy' : y ∈ affineSpan ℝ (s : Set E) := convexHull_subset_affineSpan _ hys
    have : v = AffineMap.lineMap y (a • v + b • y) a⁻¹ := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have : a • v + b • y - y = a • (v - y) := by
        rw [show b = 1 - a by linarith, smul_sub, sub_smul, one_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ ha0, one_smul, sub_add_cancel]
    rw [this]
    exact AffineMap.lineMap_mem _ hy' hx'

/-- **A cone configuration is the cone on its base.** -/
theorem cone_baseCx {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} (h : IsConeComplex C v c) :
    (baseCx C v).cone v (isConeApex_baseCx h) = C := by
  refine SimplicialComplex.ext ?_
  ext s
  rw [SimplicialComplex.mem_cone_faces]
  constructor
  · rintro ⟨hsne, he | hs⟩
    · have : s = {v} := by
        apply Finset.eq_singleton_iff_unique_mem.2
        obtain ⟨y, hy⟩ := hsne
        refine ⟨?_, fun z hz => ?_⟩
        · by_contra hv
          have : y ∈ s.erase v := Finset.mem_erase.2 ⟨fun h' => hv (h' ▸ hy), hy⟩
          rw [he] at this; simp at this
        · by_contra hz'
          have : z ∈ s.erase v := Finset.mem_erase.2 ⟨hz', hz⟩
          rw [he] at this; simp at this
      rw [this]; exact h.apex
    · by_cases hv : v ∈ s
      · rw [← Finset.insert_erase hv]
        exact h.cone' hs.1 hs.2
      · rw [Finset.erase_eq_of_notMem hv] at hs
        exact hs.1
  · intro hs
    refine ⟨C.nonempty_of_mem_faces hs, ?_⟩
    rcases (s.erase v).eq_empty_or_nonempty with he | hne
    · exact Or.inl he
    · exact Or.inr ⟨C.down_closed hs (Finset.erase_subset v s) hne, Finset.notMem_erase v s⟩

/-- The base of a cone configuration with top simplices of `c` vertices is pure. -/
theorem isPure_baseCx {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} (h : IsConeComplex C v c) :
    Stage.IsPure (baseCx C v) c := by
  intro s hs
  obtain ⟨d, hvd, hdc, hdC, hsd⟩ := h.pure' hs.1
  have hdne : d.Nonempty := by
    obtain ⟨y, hy⟩ := C.nonempty_of_mem_faces hs.1
    have hyv : y ≠ v := fun h' => hs.2 (h' ▸ hy)
    exact ⟨y, (Finset.mem_insert.1 (hsd hy)).resolve_left hyv⟩
  refine ⟨d, ⟨C.down_closed hdC (Finset.subset_insert v d) hdne, hvd⟩, hdc, fun y hy => ?_⟩
  exact (Finset.mem_insert.1 (hsd hy)).resolve_left fun h' => hs.2 (h' ▸ hy)

/-! ### The skeleton -/

/-- The faces of `K` with at most `c` vertices. -/
def skelCx (K : SimplicialComplex ℝ E) (c : ℕ) : SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ s.card ≤ c}
  isRelLowerSet_faces := fun _ hs =>
    ⟨K.nonempty_of_mem_faces hs.1, fun _ hts htne =>
      ⟨K.down_closed hs.1 hts htne, (Finset.card_le_card hts).trans hs.2⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

omit [DecidableEq E] in
theorem skelCx_le (K : SimplicialComplex ℝ E) (c : ℕ) : skelCx K c ≤ K := fun _ hs => hs.1

omit [DecidableEq E] in
theorem finite_skelCx {K : SimplicialComplex ℝ E} (h : K.faces.Finite) (c : ℕ) :
    (skelCx K c).faces.Finite :=
  h.subset fun _ hs => hs.1

omit [DecidableEq E] in
/-- The skeleton of a pure complex is pure. -/
theorem isPure_skelCx {K : SimplicialComplex ℝ E} {c : ℕ} (h : Stage.IsPure K (c + 1)) :
    Stage.IsPure (skelCx K c) c := by
  intro s hs
  obtain ⟨d, hd, hdc, hsd⟩ := h s hs.1
  obtain ⟨t, hst, htd, htc⟩ := Finset.exists_subsuperset_card_eq hsd hs.2 (by omega)
  have htne : t.Nonempty := (K.nonempty_of_mem_faces hs.1).mono hst
  exact ⟨t, ⟨K.down_closed hd htd htne, htc.le⟩, htc, hst⟩

omit [DecidableEq E] in
theorem space_skelCx_subset (K : SimplicialComplex ℝ E) (c : ℕ) :
    (skelCx K c).space ⊆ K.space :=
  fun _ hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact SimplicialComplex.mem_space_iff.2 ⟨s, hs.1, hxs⟩

/-- The cone on the skeleton triangulates the cone on the skeleton. -/
theorem space_cone_skelCx {K : SimplicialComplex ℝ E} {v : E} (hv : K.IsConeApex v) (c : ℕ)
    (hv' : (skelCx K c).IsConeApex v) :
    ((skelCx K c).cone v hv').space = coneSkelSpace (K.cone v hv) v c := by
  ext x
  simp only [coneSkelSpace, SimplicialComplex.mem_space_iff, SimplicialComplex.mem_cone_faces,
    mem_ofPred_eq]
  constructor
  · rintro ⟨s, ⟨hsne, he | hs⟩, hxs⟩
    · exact ⟨s, ⟨hsne, Or.inl he⟩, by rw [he]; exact Nat.zero_le _, hxs⟩
    · exact ⟨s, ⟨hsne, Or.inr hs.1⟩, hs.2, hxs⟩
  · rintro ⟨s, ⟨hsne, he | hs⟩, hc, hxs⟩
    · exact ⟨s, ⟨hsne, Or.inl he⟩, hxs⟩
    · exact ⟨s, ⟨hsne, Or.inr ⟨hs, hc⟩⟩, hxs⟩

/-! ### The top simplices `v * D` -/

/-- **`|C₀|` meets a top simplex `v * D` only in its facets through `v`.** -/
theorem inter_simplex_subset {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} {D : Finset E}
    (hD : insert v D ∈ C.faces) (hvD : v ∉ D) (hDc : D.card = c + 1) :
    coneSkelSpace C v c ∩ convexHull ℝ (insert v D : Set E) ⊆
      ⋃ d ∈ D, convexHull ℝ (insert v (D.erase d) : Set E) := by
  rintro x ⟨⟨f, hf, hfc, hxf⟩, hxS⟩
  have hx := C.inter_subset_convexHull hf hD ⟨hxf, by simpa using hxS⟩
  -- some vertex of `D` is not in `f`
  obtain ⟨d, hdD, hdf⟩ : ∃ d ∈ D, d ∉ f := by
    by_contra hcon
    push Not at hcon
    have hsub : D ⊆ f.erase v := fun y hy =>
      Finset.mem_erase.2 ⟨fun h' => hvD (h' ▸ hy), hcon y hy⟩
    have := Finset.card_le_card hsub
    omega
  refine mem_iUnion₂.2 ⟨d, hdD, convexHull_mono ?_ hx⟩
  rintro y ⟨hyf, hyS⟩
  have hyS' : y ∈ insert v D := by simpa using hyS
  rcases Finset.mem_insert.1 hyS' with rfl | hy
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (Finset.mem_erase.2 ⟨fun h' => hdf (h' ▸ hyf), hy⟩)

/-- The facets `v * (D \ {d})` lie in `|C₀|`. -/
theorem facet_subset_coneSkelSpace {C : SimplicialComplex ℝ E} {v : E} {c : ℕ} {D : Finset E}
    (hD : insert v D ∈ C.faces) (hvD : v ∉ D) (hDc : D.card = c + 1) {d : E} (hd : d ∈ D) :
    convexHull ℝ (insert v (D.erase d) : Set E) ⊆ coneSkelSpace C v c := by
  intro x hx
  refine ⟨insert v (D.erase d), C.down_closed hD (Finset.insert_subset_insert v
    (Finset.erase_subset d D)) (Finset.insert_nonempty _ _), ?_, by simpa using hx⟩
  rw [Finset.erase_insert (fun h => hvD (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hd, hDc]
  omega

/-- **A small step up stays in the simplex**, from a point off the facets through `v`. -/
theorem exists_add_smul_mem_simplex {v : E} {D : Finset E} (hvD : v ∉ D) (hDne : D.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : ↥(insert v D) → E)) {x : E}
    (hx : x ∈ convexHull ℝ (insert v D : Set E))
    (hx' : ∀ d ∈ D, x ∉ convexHull ℝ (insert v (D.erase d) : Set E)) :
    ∃ ε > (0 : ℝ), ∀ t, 0 ≤ t → t < ε →
      x + t • (v - finsetCentroid D) ∈ convexHull ℝ (insert v D : Set E) := by
  set S : Finset E := insert v D
  obtain ⟨f, hf, hfi, hfj⟩ := hind.exists_continuousAffineMap_apply_affineCombination
  set w := finsetCentroid D
  set c : ℝ := (D.card : ℝ)⁻¹
  have hvS : v ∈ S := Finset.mem_insert_self v D
  set w₀ : S → ℝ := fun i => if (i : E) = v then 0 else c
  have hDsum : ∀ g : E → E, ∑ y ∈ D, (if y = v then (0 : ℝ) else c) • g y = ∑ y ∈ D, c • g y :=
    fun g => Finset.sum_congr rfl fun y hy => by
      simp [show y ≠ v from fun (h : y = v) => hvD (h ▸ hy)]
  have hw₀ : ∑ i, w₀ i = 1 := by
    rw [Finset.sum_coe_sort S (fun y => if y = v then (0 : ℝ) else c), Finset.sum_insert hvD]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (g := fun _ => c) (fun y hy => by
      simp [show y ≠ v from fun (h : y = v) => hvD (h ▸ hy)])]
    simp [c, Finset.sum_const, hDne.card_pos.ne']
  have hwcomb : Finset.univ.affineCombination ℝ ((↑) : S → E) w₀ = w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₀,
      Finset.sum_coe_sort S (fun y => (if y = v then (0 : ℝ) else c) • y), Finset.sum_insert hvD]
    simp only [↓reduceIte, zero_smul, zero_add]
    exact hDsum id
  have hfw : ∀ i, f i w = w₀ i := fun i => by rw [← hwcomb]; exact hf w₀ hw₀ i
  have hlin : ∀ i x (r : ℝ), f i (x + r • (v - w)) = f i x + r * (f i v - f i w) := by
    intro i x r
    have hx : x + r • (v - w) = (r • (v -ᵥ w)) +ᵥ x := by
      rw [vadd_eq_add, vsub_eq_sub, add_comm]
    rw [hx, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.map_vadd, LinearMap.map_smul,
      AffineMap.linear_apply_vsub]
    simp only [vadd_eq_add, vsub_eq_sub, smul_eq_mul, ContinuousAffineMap.coe_toAffineMap]
    ring
  have hκv : f ⟨v, hvS⟩ v - f ⟨v, hvS⟩ w = 1 := by
    rw [hfw, hfi ⟨v, hvS⟩]; simp [w₀]
  have hmem := fun x => Stage.mem_convexHull_iff_coords (s := S) hf hfi hfj (x := x)
  have hcoe : ((S : Finset E) : Set E) = insert v (D : Set E) := Finset.coe_insert v D
  rw [← hcoe] at hx ⊢
  obtain ⟨hxA, hxpos⟩ := (hmem x).1 hx
  -- the coordinates of `D` are positive at `x`
  have hpos : ∀ i : S, (i : E) ≠ v → 0 < f i x := by
    intro i hiv
    refine (hxpos i).lt_of_ne fun h0 => ?_
    have hiD : (i : E) ∈ D := (Finset.mem_insert.1 i.2).resolve_left hiv
    apply hx' _ hiD
    -- `x` is the combination of its coordinates, with the weight of `i` zero
    obtain ⟨μ, hμ, hxμ⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (by rwa [show ((S : Set E)) = range ((↑) : S → E) by simp] at hxA)
    have hμf : ∀ j, μ j = f j x := fun j => by rw [hxμ, hf μ hμ j]
    rw [← Finset.coe_insert, Finset.mem_convexHull']
    obtain ⟨W, hW⟩ : ∃ W : E → ℝ, ∀ j : S, W j = f j x :=
      ⟨fun y => if hy : y ∈ S then f ⟨y, hy⟩ x else 0, fun j => by simp⟩
    have hWi : W i = 0 := by rw [hW, ← h0]
    have hSeq : S = insert (i : E) (insert v (D.erase i)) := by
      rw [Finset.insert_comm, Finset.insert_erase hiD]
    have hinot : (i : E) ∉ insert v (D.erase i) := by
      simp [Finset.mem_insert, hiv]
    refine ⟨W, ?_, ?_, ?_⟩
    · intro y hy
      have hyS : y ∈ S := Finset.insert_subset_insert v (Finset.erase_subset _ _) hy
      rw [show y = ((⟨y, hyS⟩ : S) : E) from rfl, hW]; exact hxpos _
    · have h1 : ∑ y ∈ S, W y = 1 := by
        rw [← Finset.sum_coe_sort S W, ← hμ]
        exact Finset.sum_congr rfl fun j _ => by rw [hW, hμf]
      rw [hSeq, Finset.sum_insert hinot, hWi, zero_add] at h1
      exact h1
    · have h1 : ∑ y ∈ S, W y • y = x := by
        rw [← Finset.sum_coe_sort S (fun y => W y • y), hxμ,
          Finset.affineCombination_eq_linear_combination _ _ _ hμ]
        exact Finset.sum_congr rfl fun j _ => by rw [hW, hμf]
      rw [hSeq, Finset.sum_insert hinot, hWi, zero_smul, zero_add] at h1
      exact h1
  -- the open set where the coordinates of `D` are positive
  set O : Set E := ⋂ i : S, {y | (i : E) ≠ v → 0 < f i y}
  have hO : IsOpen O := isOpen_iInter_of_finite fun i => by
    by_cases hiv : (i : E) = v
    · simp [hiv]
    · simp only [hiv, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (f i).continuous
  have hxO : x ∈ O := mem_iInter.2 fun i hiv => hpos i hiv
  have hcont : Continuous fun t : ℝ => x + t • (v - w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • (v - w) ∈ O :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hxO)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun t ht htε => (hmem _).2 ⟨?_, fun i => ?_⟩⟩
  · have hvw : v - w ∈ (affineSpan ℝ (S : Set E)).direction := by
      have hwA : w ∈ affineSpan ℝ (S : Set E) := by
        rw [← hwcomb]
        have := affineCombination_mem_affineSpan (s := Finset.univ) hw₀ ((↑) : S → E)
        simpa using this
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (Finset.mem_coe.2 hvS)) hwA
    have := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hvw) hxA
    rwa [vadd_eq_add, add_comm] at this
  · by_cases hiv : (i : E) = v
    · have hi : i = ⟨v, hvS⟩ := Subtype.ext hiv
      subst hi
      rw [hlin, hκv]; nlinarith [hxpos ⟨v, hvS⟩]
    · have := mem_iInter.1 (hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact htε)) i hiv
      exact this.le

end DecEq

/-! ### Open simplices -/

section OpenSimplex

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {B : Finset E}

/-- The boundary `Ḃ` of a simplex: the union of its facets. -/
def bdry (B : Finset E) : Set E := ⋃ x ∈ B, convexHull ℝ ((B.erase x : Finset E) : Set E)

/-- A point of a simplex off its boundary lies in its open simplex. -/
theorem mem_intrinsicInterior_of_not_mem_bdry (hB : B ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (B : Set E)) (hx' : x ∉ bdry B) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (B : Set E)) := by
  obtain ⟨t, ht, htB, hxt⟩ := SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hB hx
  rcases eq_or_ne t B with rfl | hne
  · exact hxt
  · obtain ⟨y, hyB, hyt⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne htB hne)
    exact absurd (mem_iUnion₂.2 ⟨y, hyB, convexHull_mono (Finset.coe_subset.2 fun z hz =>
      Finset.mem_erase.2 ⟨by rintro rfl; exact hyt hz, htB hz⟩) (intrinsicInterior_subset hxt)⟩) hx'

/-- The open simplex misses the boundary. -/
theorem not_mem_bdry_of_mem_intrinsicInterior (hB : B ∈ K.faces) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (B : Set E))) : x ∉ bdry B := by
  intro hxb
  obtain ⟨y, hyB, hxy⟩ := mem_iUnion₂.1 hxb
  by_cases hne : (B.erase y).Nonempty
  · have hf : B.erase y ∈ K.faces := K.down_closed hB (Finset.erase_subset y B) hne
    have := Stage.subset_of_mem_intrinsicInterior hB hf hx hxy
    exact Finset.notMem_erase y B (this hyB)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.coe_empty, convexHull_empty] at hxy
    exact hxy

/-- Two distinct simplices of the same size meet inside the boundary of each. -/
theorem inter_subset_bdry {B' : Finset E} (hB : B ∈ K.faces) (hB' : B' ∈ K.faces)
    (hcard : B'.card = B.card) (hne : B' ≠ B) :
    convexHull ℝ (B : Set E) ∩ convexHull ℝ (B' : Set E) ⊆ bdry B := by
  intro x hx
  have hx' := K.inter_subset_convexHull hB hB' hx
  obtain ⟨y, hyB, hyB'⟩ : ∃ y ∈ B, y ∉ B' := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.eq_of_subset_of_card_le hcon hcard.le).symm
  refine mem_iUnion₂.2 ⟨y, hyB, convexHull_mono ?_ hx'⟩
  rintro z ⟨hzB, hzB'⟩
  exact Finset.mem_erase.2 ⟨fun h => hyB' (h ▸ hzB'), hzB⟩

end OpenSimplex

/-! ### Double points -/

section DoublePts

variable {F : Type*}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem doublePts_mono {X Y : Set (F × ℝ)} (h : X ⊆ Y) : doublePts X ⊆ doublePts Y :=
  fun _ ⟨hx, y, hy, hne, hfst⟩ => ⟨h hx, y, h hy, hne, hfst⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Two points of `X` on one vertical line at different heights are double points. -/
theorem mem_doublePts_of_lt {X : Set (F × ℝ)} {p q : F × ℝ} (hp : p ∈ X) (hq : q ∈ X)
    (hfst : p.1 = q.1) (hlt : q.2 < p.2) : q ∈ doublePts X ∧ p ∈ doublePts X :=
  ⟨⟨hq, p, hp, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hfst⟩,
    ⟨hp, q, hq, fun h => by rw [h] at hlt; exact lt_irrefl _ hlt, hfst.symm⟩⟩

end DoublePts

end Stage23

end TopComb
