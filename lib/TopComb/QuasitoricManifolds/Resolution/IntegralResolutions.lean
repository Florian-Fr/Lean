module

public import TopComb.QuasitoricManifolds.Lifting.FacetDeterminants
public import TopComb.QuasitoricManifolds.Resolution.LabelColorings
public import TopComb.QuasitoricManifolds.Resolution.LatticeReduction

/-!
# Nonsingular labellings over the integers

Let the facets of a simple polytope `Q` of dimension `d` be labelled by integral vectors such that
the labels of any two intersecting facets are a part of a basis of `ℤ^d`. Then `Q` can be truncated
at faces of codimension at least two to a polytope `P` with a nonsingular labelling over `ℤ`. The
facets of `Q` keep their labels, and two of them intersect in `P` if and only if they intersect in
`Q`.

## Main results

* `TopComb.QuasitoricManifolds.IsNumberedPair.isNonsingularLabelling_iff_isUnit_det`: nonsingular
  labellings over a commutative ring and determinants.
* `TopComb.QuasitoricManifolds.IsNonsingularLabelling.map`: the image of a nonsingular labelling
  under a homomorphism of rings.
* `TopComb.QuasitoricManifolds.exists_truncationSteps_int_of_det_ne_zero`: the reduction of the
  determinants.
* `TopComb.QuasitoricManifolds.exists_truncationSteps_isNonsingularLabelling_int`: the theorem.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Theorem 11;
  `exists_truncationSteps_isNonsingularLabelling_int` is a form of its first part.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes TopComb.Polytope Relation

namespace TopComb.QuasitoricManifolds

open LabelledFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {P : Set E}

/-- **Nonsingular labellings and determinants.** A labelling with values in `R^d` is nonsingular if
and only if the determinants of the labels of all cells are units. -/
theorem IsNumberedPair.isNonsingularLabelling_iff_isUnit_det {R : Type*} [CommRing R]
    {ν : Set E → Fin d → R} {s : LabelledFamily (Fin d → R)} {e : ℕ → Set E}
    (h : IsNumberedPair d P ν s e) : IsNonsingularLabelling R P ν ↔
      ∀ g : Fin d → ℕ, Function.Injective g → Finset.univ.image g ∈ s.cells →
        IsUnit (Matrix.of fun i => s.label (g i)).det := by
  have key (v : E) (g : Fin d → ℕ) (hg : Function.Injective g)
      (hv : Finset.univ.image g = numbers s.ground e v) :
      (LinearIndepOn R ν {F | IsFacet P F ∧ v ∈ F} ∧
        Submodule.span R (ν '' {F | IsFacet P F ∧ v ∈ F}) = ⊤) ↔
      IsUnit (Matrix.of fun i => s.label (g i)).det := by
    have hinj := h.isFacetNumbering.injOn_numbers v
    have hlab : EqOn (ν ∘ e) s.label (numbers s.ground e v : Set ℕ) := fun i hi =>
      h.label_eq i (mem_numbers.1 hi).1 ⟨v, (mem_numbers.1 hi).2⟩
    have h1 : LinearIndepOn R ν {F | IsFacet P F ∧ v ∈ F} ↔
        LinearIndepOn R s.label (numbers s.ground e v : Set ℕ) := by
      rw [← h.isFacetNumbering.image_numbers v, ← linearIndepOn_congr hlab]
      exact ⟨fun h2 => h2.comp_of_image hinj, fun h2 => h2.image_of_comp⟩
    rw [h1, ← h.image_label v, ← hv]
    let Λ : Matrix (Fin d) ℕ R := .of fun i j => s.label j i
    have h2 := (spansFace_image_iff (Λ := Λ) hg).symm.trans
      (spansFace_iff_isBasis (by rw [Finset.card_image_of_injective _ hg]; simp))
    have h3 : (Λ.submatrix id g).det = (Matrix.of fun i => s.label (g i)).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [← h3, h2, image_eq_range]
    rfl
  constructor
  · intro hn g hg hgs
    obtain ⟨v, hv, hvg⟩ := h.mem_cells_iff.1 hgs
    exact (key v g hg hvg.symm).1 (hn v hv)
  · intro hn v hv
    have hI := h.mem_cells_iff.2 ⟨v, hv, rfl⟩
    obtain ⟨g, hg, hgv⟩ := exists_enumeration (h.isUniform _ hI).2
    exact (key v g hg hgv).2 (hn g hg (hgv ▸ hI))

/-- **The image of a nonsingular labelling** under a homomorphism of rings is nonsingular. For
example, the reduction modulo `p` of a nonsingular labelling over `ℤ` is nonsingular. -/
theorem IsNonsingularLabelling.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {ν : Set E → Fin d → R} (h : IsNonsingularLabelling R P ν) (hP : IsPolytope P)
    (hs : IsSimple P) (hd : affineDim P = d) :
    IsNonsingularLabelling S P fun F i => f (ν F i) := by
  obtain ⟨A, 𝓕, e, he, hA, -⟩ := exists_isFacetNumbering hP hs
  have h1 : IsNumberedPair d P ν ⟨A, 𝓕, ν ∘ e⟩ e :=
    ⟨hP, hs, hd, hd ▸ hA, he, fun _ _ _ => rfl⟩
  have h2 : IsNumberedPair d P (fun F i => f (ν F i)) ⟨A, 𝓕, fun j i => f (ν (e j) i)⟩ e :=
    ⟨hP, hs, hd, hd ▸ hA, he, fun _ _ _ => rfl⟩
  refine h2.isNonsingularLabelling_iff_isUnit_det.2 fun g hg hgs => ?_
  have h3 := (h1.isNonsingularLabelling_iff_isUnit_det.1 h g hg hgs).map f
  rwa [RingHom.map_det] at h3

/-- Truncations for the lattice are realized by polytopes. -/
theorem IsNumberedPair.exists_truncationSteps {U : Type*} [Inhabited U] {ν : Set E → U}
    {s t : LabelledFamily U} {e : ℕ → Set E} (h : IsNumberedPair d P ν s e) {A : Finset ℕ}
    (ht : ReflTransGen (LatticeStep A) s t) :
    ∃ (P' : Set E) (ν' : Set E → U) (e' : ℕ → Set E), ReflTransGen (TruncationStep 2) P P' ∧
      IsNumberedPair d P' ν' t e' ∧ P' ⊆ P ∧ ∀ i ∈ s.ground, e' i = e i ∩ P' := by
  induction ht with
  | refl =>
    refine ⟨P, ν, e, .refl, h, subset_rfl, fun i hi => ?_⟩
    rcases (e i).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · exact (inter_eq_left.2 (h.isFacetNumbering.isFacet i hi h0).1.subset).symm
  | tail hst hstep ih =>
    obtain ⟨P', ν', e', hP', hn, hsub, he⟩ := ih
    obtain ⟨S, w, μ, hS, ⟨I, hI, hSI⟩, -, hw, rfl⟩ := hstep
    obtain ⟨f, c, ν'', hcut, -, -, hn', he'⟩ :=
      hn.exists_cut (Finset.card_pos.1 (by omega)) ⟨I, hI, hSI⟩ hw μ
    have hSg := hSI.trans (hn.isUniform I hI).1
    obtain ⟨x, hxP, hx⟩ := (hn.isFacetNumbering.exists_mem_iff S hSg).2 ⟨I, hI, hSI⟩
    have hdim := hn.isFacetNumbering.affineDim_add_card hn.isPolytope hn.isSimple hSg hxP hx
    have hsub' : upperPart P' f c ⊆ P' := inter_subset_left
    refine ⟨_, ν'', _, hP'.tail ⟨_, f, c, hcut, by omega, rfl⟩, hn', hsub'.trans hsub,
      fun i hi => ?_⟩
    rw [he' i ((latticeSteps_label_eq hst).1 hi), he i hi, inter_assoc, inter_eq_right.2 hsub']

/-- **The reduction of the determinants.** Let the labels of the facets of `P` be primitive integral
vectors that are linearly independent at every vertex. Let `𝒪` be a set of facets such that the
labels of any two intersecting elements of `𝒪` are a part of a basis of the lattice. Then there are
truncations of faces of codimension at least two after which the labelling is nonsingular over `ℤ`.
They preserve the labels and the intersections of the elements of `𝒪`. -/
theorem exists_truncationSteps_int_of_det_ne_zero (hP : IsPolytope P) (hs : IsSimple P)
    (hd : affineDim P = d) {ν : Set E → Fin d → ℤ}
    (hprim : ∀ F, IsFacet P F → IsPrimitiveVector (ν F))
    (hν : IsNonsingularLabelling ℚ P fun F i => (ν F i : ℚ)) {𝒪 : Set (Set E)}
    (h𝒪 : ∀ F ∈ 𝒪, IsFacet P F) (hsat : ∀ F ∈ 𝒪, ∀ G ∈ 𝒪, F ≠ G → (F ∩ G).Nonempty →
      ∃ (B : Basis (Fin d) ℤ (Fin d → ℤ)) (i j : Fin d), i ≠ j ∧ B i = ν F ∧ B j = ν G) :
    ∃ (P' : Set E) (ν' : Set E → Fin d → ℤ), ReflTransGen (TruncationStep 2) P P' ∧
      IsNonsingularLabelling ℤ P' ν' ∧ (∀ F ∈ 𝒪, ν' (F ∩ P') = ν F) ∧
      ∀ F ∈ 𝒪, ∀ G ∈ 𝒪, (F ∩ G).Nonempty → (F ∩ G ∩ P').Nonempty := by
  classical
  obtain ⟨A, 𝓕, e, he, hA, hfac⟩ := exists_isFacetNumbering hP hs
  have h1 : IsNumberedPair d P ν ⟨A, 𝓕, ν ∘ e⟩ e :=
    ⟨hP, hs, hd, hd ▸ hA, he, fun _ _ _ => rfl⟩
  have h2 : IsNumberedPair d P (fun F i => (ν F i : ℚ)) ⟨A, 𝓕, fun j i => (ν (e j) i : ℚ)⟩ e :=
    ⟨hP, hs, hd, hd ▸ hA, he, fun _ _ _ => rfl⟩
  let A₀ : Finset ℕ := {i ∈ A | e i ∈ 𝒪}
  have hA₀ {F : Set E} (hF : F ∈ 𝒪) : ∃ i ∈ A₀, e i = F := by
    obtain ⟨i, hi, rfl⟩ := he.exists_eq F (h𝒪 F hF)
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hF⟩, rfl⟩
  have hpair {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
      (e a ∩ e b).Nonempty ↔ ∃ I ∈ 𝓕, {a, b} ⊆ I := by
    rw [← he.exists_mem_iff {a, b} (by simp [Finset.insert_subset_iff, ha, hb])]
    constructor
    · rintro ⟨x, hxa, hxb⟩
      exact ⟨x, (hfac a ha).1.subset hxa, by simp [hxa, hxb]⟩
    · rintro ⟨x, -, hx⟩
      exact ⟨x, hx a (by simp), hx b (by simp)⟩
  have hdet : ∀ I ∈ 𝓕, facetDet (ν ∘ e) I ≠ 0 := by
    intro I hI
    obtain ⟨g, hg, rfl⟩ := exists_enumeration (h1.isUniform I hI).2
    have h3 := (h2.isNonsingularLabelling_iff_isUnit_det.1 hν g hg hI).ne_zero
    rw [facetDet_image _ hg, Int.natAbs_ne_zero]
    intro h0
    refine h3 ?_
    have h4 := (Int.castRingHom ℚ).map_det (Matrix.of fun i => (ν ∘ e) (g i))
    rw [h0, map_zero] at h4
    exact h4.symm
  have hbasis : ∀ a ∈ A₀, ∀ b ∈ A₀, a ≠ b → (∃ I ∈ 𝓕, {a, b} ⊆ I) →
      ∃ (B : Basis (Fin d) ℤ (Fin d → ℤ)) (i j : Fin d), i ≠ j ∧ B i = ν (e a) ∧
        B j = ν (e b) := by
    intro a ha b hb hab hI
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.1 hb
    exact hsat _ ha' _ hb' (fun h => hab (he.eq_of_eq a ha b hb (hfac a ha).2.1 h))
      ((hpair ha hb).2 hI)
  obtain ⟨t, hst, -, ht⟩ := exists_latticeSteps h1.isUniform hdet
    (fun i hi => hprim _ (hfac i hi)) (Finset.filter_subset _ _) hbasis
  obtain ⟨P', ν', e', hP', hn, -, he'⟩ := h1.exists_truncationSteps hst
  have hlab := latticeSteps_label_eq hst
  have hfac' := truncationSteps_isFacet le_rfl hP' hP hs
  refine ⟨P', ν', hP', hn.isNonsingularLabelling_iff_isUnit_det.2 fun g hg hgt => ?_,
    fun F hF => ?_, fun F hF G hG hne => ?_⟩
  · rw [Int.isUnit_iff_natAbs_eq, ← facetDet_image _ hg]
    exact ht _ hgt
  · obtain ⟨i, hi, rfl⟩ := hA₀ hF
    have hi' := (Finset.mem_filter.1 hi).1
    rw [← he' i hi', hn.label_eq i (hlab.1 hi') (he' i hi' ▸ (hfac'.1 _ (h𝒪 _ hF)).2.1),
      hlab.2 i hi']
    rfl
  · obtain ⟨a, ha, rfl⟩ := hA₀ hF
    obtain ⟨b, hb, rfl⟩ := hA₀ hG
    have ha' := (Finset.mem_filter.1 ha).1
    have hb' := (Finset.mem_filter.1 hb).1
    obtain ⟨I, hI, habI⟩ := latticeSteps_exists_pair_subset hst ha hb ((hpair ha' hb').1 hne)
    obtain ⟨x, hxP, hx⟩ := (hn.isFacetNumbering.exists_mem_iff {a, b}
      (habI.trans (hn.isUniform I hI).1)).2 ⟨I, hI, habI⟩
    have hxa := hx a (by simp)
    have hxb := hx b (by simp)
    rw [he' a ha'] at hxa
    rw [he' b hb'] at hxb
    exact ⟨x, ⟨hxa.1, hxb.1⟩, hxP⟩

/-- Vectors that are a part of a basis of the lattice are linearly independent over `ℚ`. -/
theorem linearIndependent_rat_of_basis {a b : Fin d → ℤ} {B : Basis (Fin d) ℤ (Fin d → ℤ)}
    {i j : Fin d} (hij : i ≠ j) (hi : B i = a) (hj : B j = b) :
    LinearIndependent ℚ ![fun l => (a l : ℚ), fun l => (b l : ℚ)] := by
  have h1 : LinearIndependent ℤ ![a, b] := by
    have h2 := B.linearIndependent.comp ![i, j] (by
      intro x y h
      fin_cases x <;> fin_cases y <;> simp_all)
    convert h2 using 1
    ext x
    fin_cases x <;> simp [hi, hj]
  rw [← LinearIndependent.iff_fractionRing (R := ℤ)]
  have h3 := h1.map' (LinearMap.compLeft (Algebra.linearMap ℤ ℚ) (Fin d)) (by
    rw [LinearMap.ker_eq_bot]
    intro x y h
    ext l
    exact Int.cast_injective (α := ℚ) (congrFun h l))
  convert h3 using 1
  ext x l
  fin_cases x <;> rfl

/-- Vectors of a basis of the lattice are primitive. -/
theorem isPrimitiveVector_basis (B : Basis (Fin d) ℤ (Fin d → ℤ)) (i : Fin d) :
    IsPrimitiveVector (B i) := by
  intro k u h
  have h1 := congrArg (fun x => B.repr x i) h
  simp only [B.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  exact .of_mul_eq_one _ h1.symm

/-- **Nonsingular labellings over the integers.** Let the facets of a simple polytope `Q` of
dimension `d` be labelled by primitive integral vectors, such that the labels of any two
intersecting facets are a part of a basis of `ℤ^d`. Then `Q` can be truncated at faces of
codimension at least two to a polytope `P` with a nonsingular labelling over `ℤ`. The facets of `Q`
keep their labels, and the intersections of two facets of `Q` are preserved. -/
theorem exists_truncationSteps_isNonsingularLabelling_int {Q : Set E} (hQ : IsPolytope Q)
    (hs : IsSimple Q) (hd : affineDim Q = d) {V : Set E → Fin d → ℤ}
    (hV : ∀ F, IsFacet Q F → IsPrimitiveVector (V F))
    (hV2 : ∀ F G, IsFacet Q F → IsFacet Q G → F ≠ G → (F ∩ G).Nonempty →
      ∃ (B : Basis (Fin d) ℤ (Fin d → ℤ)) (i j : Fin d), i ≠ j ∧ B i = V F ∧ B j = V G) :
    ∃ (P : Set E) (Λ : Set E → Fin d → ℤ), ReflTransGen (TruncationStep 2) Q P ∧
      PreservesFacetIntersections Q P ∧ IsNonsingularLabelling ℤ P Λ ∧
      ∀ F, IsFacet Q F → Λ (F ∩ P) = V F := by
  classical
  let cast : (Fin d → ℤ) → Fin d → ℚ := fun v i => v i
  have hcast : Function.Injective cast := fun x y h => by
    ext l
    exact Int.cast_injective (α := ℚ) (congrFun h l)
  let X : Set (Fin d → ℚ) := cast '' {v | IsPrimitiveVector v}
  have hX : Submodule.span ℚ X = ⊤ := by
    rw [← top_le_iff, ← (Pi.basisFun ℚ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨Pi.single i 1, ?_, ?_⟩
    · have := isPrimitiveVector_basis (Pi.basisFun ℤ (Fin d)) i
      rwa [Pi.basisFun_apply] at this
    · ext l
      rw [Pi.basisFun_apply]
      by_cases h : l = i
      · subst h
        simp [cast]
      · simp [cast, Pi.single_eq_of_ne h]
  -- the resolution over the rational numbers
  obtain ⟨P₁, ν₁, hst₁, hns₁, hlab₁, hold₁⟩ := exists_truncationSteps_of_labelling (k := ℚ)
    (ν := fun F => cast (V F)) (m := 3) hQ hs (by rw [hd, finrank_fin_fun]) hX
    (fun F hF => ⟨_, hV F hF, rfl⟩)
    (fun F hF h0 => (hV F hF).ne_zero (hcast (h0.trans (by ext; simp [cast]))))
    (fun F G hF hG hFG hne => by
      obtain ⟨B, i, j, hij, hi, hj⟩ := hV2 F G hF hG hFG hne
      rw [LinearIndepOn.pair_iff _ hFG, ← LinearIndependent.pair_iff]
      exact linearIndependent_rat_of_basis hij hi hj) fun _ _ h => h
  obtain ⟨hP₁, hs₁, hd₁, hsub₁⟩ := truncationSteps_isSimple hst₁ hQ hs
  have hpres₁ := truncationSteps_preservesFacetIntersections le_rfl hst₁ hQ hs
  choose! V₁ hV₁ using hlab₁
  have hV₁V {F : Set E} (hF : IsFacet Q F) : V₁ (F ∩ P₁) = V F :=
    hcast ((hV₁ _ (hpres₁.isFacet F hF)).2.trans (hold₁ F hF))
  -- the reduction of the determinants
  obtain ⟨P, Λ, hst₂, hns₂, hlab₂, hint₂⟩ := exists_truncationSteps_int_of_det_ne_zero
    (ν := V₁) hP₁ hs₁ (hd₁.trans hd) (fun F hF => (hV₁ F hF).1)
    (fun v hv => by
      have h1 : EqOn ν₁ (fun F => cast (V₁ F)) {F | IsFacet P₁ F ∧ v ∈ F} :=
        fun F hF => (hV₁ F hF.1).2.symm
      have h2 := hns₁ v hv
      rw [linearIndepOn_congr h1, image_congr h1] at h2
      exact h2)
    (𝒪 := (· ∩ P₁) '' {F | IsFacet Q F})
    (by rintro _ ⟨F, hF, rfl⟩; exact hpres₁.isFacet F hF)
    (by
      rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ hFG hne
      rw [hV₁V hF, hV₁V hG]
      exact hV2 F G hF hG (fun h => hFG (h ▸ rfl))
        ((hpres₁.nonempty_inter_iff F G hF hG).1 hne))
  obtain ⟨hP₂, hs₂, hd₂, hsub₂⟩ := truncationSteps_isSimple hst₂ hP₁ hs₁
  have hfac₂ := truncationSteps_isFacet le_rfl hst₂ hP₁ hs₁
  have hinter (F : Set E) : F ∩ P₁ ∩ P = F ∩ P := by rw [inter_assoc, inter_eq_right.2 hsub₂]
  have hmem {F : Set E} (hF : IsFacet Q F) : F ∩ P₁ ∈ (· ∩ P₁) '' {F | IsFacet Q F} :=
    mem_image_of_mem _ hF
  refine ⟨P, Λ, (hst₁.lift id fun _ _ h => h.mono (by omega)).trans hst₂,
    ⟨fun F hF => hinter F ▸ hfac₂.1 _ (hpres₁.isFacet F hF), fun F hF G hG h => ?_,
      fun F G hF hG => ⟨fun h => h.mono (inter_subset_inter inter_subset_left inter_subset_left),
        fun h => ?_⟩⟩, hns₂, fun F hF => ?_⟩
  · refine hpres₁.injOn hF hG (hfac₂.2 (hpres₁.isFacet F hF) (hpres₁.isFacet G hG) ?_)
    change F ∩ P₁ ∩ P = G ∩ P₁ ∩ P
    rw [hinter, hinter]
    exact h
  · have h1 := hint₂ _ (hmem hF) _ (hmem hG) ((hpres₁.nonempty_inter_iff F G hF hG).2 h)
    rwa [inter_inter_distrib_right, hinter, hinter] at h1
  · rw [← hinter F, hlab₂ _ (hmem hF), hV₁V hF]

end TopComb.QuasitoricManifolds
