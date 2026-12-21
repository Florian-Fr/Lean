module

public import TopComb.HW.FKTLemma5Prop7
public import TopComb.HW.FKTWeberGP

@[expose] public section

/-!
# Step B of Weber's theorem: general position as an invariant of the assembly (W8.1)

The situation of Weber's Prop. 7 is taken to include that `f` is in general position on
simplices, for the pairs `(T, τ)` with `τ ⊄ T`: `f(T) ∩ f(τ)` lies in the images of the facets
of `τ` up to a set of dimension `≤ dim T + dim τ - d`. The assembly of Prop. 7 has to keep this
along the moves of Lemma 6.

* `GenPos f T τ`: that property, in the form of the hypotheses `hgp`, `hTgp` of
  `weber_lemma6_prop7_gp`.
* `genPos_of_vertexGeneric`: a vertex-generic map affine on a subdivision of `K` is in general
  position on every pair `(T, τ)` with `τ ⊄ T` (the start map; vertex-generic values are dense,
  `exists_vertexGeneric_approx`). Through `finrank_inf_le_of_vertexGeneric`: the affine spans of
  the images of two simplices with at least `d + 1` vertices in all meet in dimension
  `≤ #α + #β - 2 - d`.
* `genPos_starMove_of_not`, `genPos_starMove_left`, `genPos_starMove_right`: a move on the star
  of `σ` keeps general position on the pairs of faces not containing `σ`, and on the pairs
  `(σ, T)`, `(T, σ)` for every face `T ⊉ σ` whose image meets the support `W` of the move only in
  `f(σ ∩ T)` (Lemma 5 d)); under the same condition `clean_starMove` keeps the
  clean pair `(σ, T)`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### The property -/

/-- **General position of `f` on the pair `(T, τ)`**: `f(T) ∩ f(τ)` lies in
the images of the facets of `τ` up to a set of dimension `≤ dim T + dim τ - d`. -/
def GenPos (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (T τ : Finset (Fin (N + 1))) : Prop :=
  ∃ Z : Set (Fin d → ℝ), DimLE Z ((#T : ℤ) + #τ - 2 - d) ∧
    f '' face T ∩ f '' face τ ⊆ (⋃ i ∈ τ, f '' face (τ.erase i)) ∪ Z

/-- General position depends only on the values on the two faces. -/
theorem GenPos.congr {f g : (Fin (N + 1) → ℝ) → Fin d → ℝ} {T τ : Finset (Fin (N + 1))}
    (h : GenPos f T τ) (hT : EqOn g f (face T)) (hτ : EqOn g f (face τ)) : GenPos g T τ := by
  obtain ⟨Z, hZ, hsub⟩ := h
  refine ⟨Z, hZ, ?_⟩
  have hfac : (⋃ i ∈ τ, g '' face (τ.erase i)) = ⋃ i ∈ τ, f '' face (τ.erase i) :=
    iUnion₂_congr fun i _ =>
      (hτ.mono (face_subset_face_of_subset (Finset.erase_subset i τ))).image_eq
  rw [hT.image_eq, hτ.image_eq, hfac]
  exact hsub

/-! ### Vertex-generic maps are in general position -/

/-- A finite union of affine subspaces of dimension `≤ k` has dimension `≤ k`. -/
theorem dimLE_iUnion_of_finite {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Finite ι]
    (P : ι → AffineSubspace ℝ E) {k : ℤ} (hP : ∀ i, (finrank ℝ (P i).direction : ℤ) ≤ k) :
    DimLE (⋃ i, (P i : Set E)) k := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun j => P (e.symm j), fun x hx => ?_, fun j => hP _⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨e i, by simpa using hi⟩

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
/-- Vertex genericity gives affinely independent values at `≤ d + 1` points. -/
theorem affineIndependent_of_vertexGeneric {V : Set E} {f : E → Fin d → ℝ}
    (hg : VertexGeneric V f) {S : Finset E} (hS : (S : Set E) ⊆ V) (hc : #S ≤ d + 1) :
    AffineIndependent ℝ (fun e : S => f e) := by
  classical
  rw [affineIndependent_iff]
  intro s w hw0 hw e he
  let w' : E → ℝ := fun x => if h : x ∈ S then w ⟨x, h⟩ else 0
  have hw' : ∀ x : S, w' x = w x := fun x => by simp [w', x.2]
  have hcard : #(s.map (Function.Embedding.subtype (· ∈ S))) ≤ d + 1 := by
    rw [Finset.card_map]
    exact (Finset.card_le_univ s).trans (by simpa using hc)
  have key := hg (s.map (Function.Embedding.subtype (· ∈ S)))
    (fun x hx => by obtain ⟨x', -, rfl⟩ := Finset.mem_map.1 hx; exact hS x'.2) hcard w'
    (by rw [Finset.sum_map]; simpa [hw'] using hw0)
    (by rw [Finset.sum_map]; simpa [hw'] using hw)
  have := key e.1 (Finset.mem_map_of_mem _ he)
  rwa [hw'] at this

omit [AddCommGroup E] [Module ℝ E] in
/-- **The count of R3 for intersecting spans.** If the values of `f` are vertex generic and the
two simplices have at least `d + 1` vertices in all, the affine spans of their images meet (if at
all) in dimension `≤ #α + #β - 2 - d`. -/
theorem finrank_inf_le_of_vertexGeneric [DecidableEq E] {V : Set E} {f : E → Fin d → ℝ}
    (hg : VertexGeneric V f) {α β : Finset E} (hα : (α : Set E) ⊆ V) (hβ : (β : Set E) ⊆ V)
    (hc : d + 1 ≤ #(α ∪ β)) {p : Fin d → ℝ}
    (hp : p ∈ affineSpan ℝ (f '' (α : Set E)) ⊓ affineSpan ℝ (f '' (β : Set E))) :
    (finrank ℝ (affineSpan ℝ (f '' (α : Set E)) ⊓ affineSpan ℝ (f '' (β : Set E))).direction :
      ℤ) ≤ (#α : ℤ) + #β - 2 - d := by
  classical
  set A := affineSpan ℝ (f '' (α : Set E)) with hAdef
  set B := affineSpan ℝ (f '' (β : Set E)) with hBdef
  have hpA : p ∈ A := hp.1
  have hpB : p ∈ B := hp.2
  have hαne : α.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [hAdef, Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty] at hpA
    exact AffineSubspace.notMem_bot ℝ _ p hpA
  have hβne : β.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp only [hBdef, Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty] at hpB
    exact AffineSubspace.notMem_bot ℝ _ p hpB
  rw [AffineSubspace.direction_inf_of_mem hpA hpB]
  -- `d + 1` of the vertices span everything
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hc
  have hSV : (S : Set E) ⊆ V := fun x hx => by
    rcases Finset.mem_union.1 (hSsub hx) with h | h
    exacts [hα h, hβ h]
  have hai := affineIndependent_of_vertexGeneric hg hSV hScard.le
  have hfin : finrank ℝ (vectorSpan ℝ (range fun e : S => f e)) = d :=
    hai.finrank_vectorSpan (by rw [Fintype.card_coe, hScard])
  have htop : vectorSpan ℝ (range fun e : S => f e) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_fin_fun])
  have hmem : ∀ z : S, f z ∈ A ∨ f z ∈ B := fun z => by
    rcases Finset.mem_union.1 (hSsub z.2) with h | h
    · exact Or.inl (subset_affineSpan ℝ _ ⟨z, h, rfl⟩)
    · exact Or.inr (subset_affineSpan ℝ _ ⟨z, h, rfl⟩)
  have hle : vectorSpan ℝ (range fun e : S => f e) ≤ A.direction ⊔ B.direction := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    show f x -ᵥ f y ∈ A.direction ⊔ B.direction
    rw [ ← vsub_add_vsub_cancel (f x) p (f y)]
    refine Submodule.add_mem _ ?_ ?_
    · rcases hmem x with h | h
      · exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction h hpA)
      · exact Submodule.mem_sup_right (AffineSubspace.vsub_mem_direction h hpB)
    · rcases hmem y with h | h
      · exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hpA h)
      · exact Submodule.mem_sup_right (AffineSubspace.vsub_mem_direction hpB h)
  have hsup : finrank ℝ ↥(A.direction ⊔ B.direction) = d := by
    have hsupTop : A.direction ⊔ B.direction = ⊤ := by rw [eq_top_iff, ← htop]; exact hle
    rw [hsupTop, finrank_top, Module.finrank_fin_fun]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A.direction B.direction
  have hA : finrank ℝ A.direction ≤ #α - 1 := by
    rw [hAdef, direction_affineSpan, ← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le ℝ f α (by have := hαne.card_pos; omega)
  have hB : finrank ℝ B.direction ≤ #β - 1 := by
    rw [hBdef, direction_affineSpan, ← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le ℝ f β (by have := hβne.card_pos; omega)
  have h1 := hαne.card_pos
  have h2 := hβne.card_pos
  omega

/-- A point of a simplex on which `f` is affine is mapped into the affine span of the images of
its vertices. -/
theorem mem_affineSpan_image_of_affOn {L : SimplicialComplex ℝ E} {f : E → Fin d → ℝ}
    (hf : AffOn L f) {α : Finset E} (hα : α ∈ L.faces) {x : E}
    (hx : x ∈ convexHull ℝ (α : Set E)) : f x ∈ affineSpan ℝ (f '' (α : Set E)) := by
  obtain ⟨A, hA⟩ := hf α hα
  have h1 : f '' (α : Set E) = A '' α := (hA.mono (subset_convexHull ℝ _)).image_eq
  have h2 : A x ∈ A '' convexHull ℝ (α : Set E) := ⟨x, hx, rfl⟩
  rw [AffineMap.image_convexHull] at h2
  rw [h1, hA hx]
  exact convexHull_subset_affineSpan _ h2

end Generic

/-- **Vertex-generic maps are in general position on simplices** (for the start
map). If `f` is affine on a subdivision `L` of `K` with vertex-generic values, then for faces
`T`, `τ` of `K` with `τ ⊄ T`, `f(T) ∩ f(τ)` lies in the images of the facets of `τ` up to a set of
dimension `≤ dim T + dim τ - d`: two simplices `α ⊆ T`, `β ⊆ τ` of `L` with `≤ d + 1` vertices in
all meet only in `α ∩ β ⊆ T ∩ τ` (R3), the others in affine spans of dimension
`≤ #α + #β - 2 - d`. -/
theorem genPos_of_vertexGeneric {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : AffOn L f)
    (hg : VertexGeneric L.vertices f) {T τ : Finset (Fin (N + 1))} (hT : T ∈ K.faces)
    (hτ : τ ∈ K.faces) (hτT : ¬ τ ⊆ T) : GenPos f T τ := by
  classical
  let ι := {q : Finset (Fin (N + 1) → ℝ) × Finset (Fin (N + 1) → ℝ) //
    q.1 ∈ L.faces ∧ q.2 ∈ L.faces ∧ d + 2 ≤ #(q.1 ∪ q.2) ∧
      convexHull ℝ (q.1 : Set (Fin (N + 1) → ℝ)) ⊆ face T ∧
      convexHull ℝ (q.2 : Set (Fin (N + 1) → ℝ)) ⊆ face τ}
  have : Finite ι := by
    have : Finite (L.faces ×ˢ L.faces : Set _) := (hL.finite.prod hL.finite).to_subtype
    exact Finite.of_injective
      (fun q : ι => (⟨q.1, q.2.1, q.2.2.1⟩ : (L.faces ×ˢ L.faces : Set _)))
      fun q q' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have hV : ∀ s ∈ L.faces, (s : Set (Fin (N + 1) → ℝ)) ⊆ L.vertices := fun s hs e he =>
    mem_vertices_of_mem hs he
  let P : ι → AffineSubspace ℝ (Fin d → ℝ) := fun q =>
    affineSpan ℝ (f '' (q.1.1 : Set (Fin (N + 1) → ℝ))) ⊓
      affineSpan ℝ (f '' (q.1.2 : Set (Fin (N + 1) → ℝ)))
  refine ⟨⋃ q, (P q : Set (Fin d → ℝ)), dimLE_iUnion_of_finite P fun q => ?_, ?_⟩
  · obtain ⟨⟨α, β⟩, hα, hβ, hc, hαT, hβτ⟩ := q
    dsimp only at hα hβ hc hαT hβτ
    have hαc : #α ≤ #T :=
      card_le_of_subset_face (L.indep hα) ((subset_convexHull ℝ _).trans hαT)
    have hβc : #β ≤ #τ :=
      card_le_of_subset_face (L.indep hβ) ((subset_convexHull ℝ _).trans hβτ)
    have hu := Finset.card_union_le α β
    rcases (P ⟨(α, β), hα, hβ, hc, hαT, hβτ⟩).eq_bot_or_nonempty with h | ⟨p, hp⟩
    · rw [h, AffineSubspace.direction_bot, finrank_bot]
      push_cast
      omega
    · have := finrank_inf_le_of_vertexGeneric hg (hV α hα) (hV β hβ) (by omega) hp
      exact this.trans (by omega)
  · rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
    obtain ⟨α, hα, hxα, hαT⟩ := hL.exists_carrier hT hx
    obtain ⟨β, hβ, hxβ, hβτ⟩ := hL.exists_carrier hτ hx'
    by_cases hc : #(α ∪ β) ≤ d + 1
    · have hxx : x = x' := eq_of_vertexGeneric hf hg hα hβ hc hxα hxβ hxx'.symm
      subst hxx
      obtain ⟨i, hiτ, hiT⟩ := Finset.not_subset.1 hτT
      refine Or.inl (mem_iUnion₂.2 ⟨i, hiτ, x, ?_, rfl⟩)
      have hx2 : x ∈ face (T ∩ τ) := (face_inter T τ).symm ▸ ⟨hx, hx'⟩
      refine face_subset_face_of_subset (fun j hj => ?_) hx2
      have hj' := Finset.mem_inter.1 hj
      exact Finset.mem_erase.2 ⟨fun h => hiT (h ▸ hj'.1), hj'.2⟩
    · refine Or.inr (mem_iUnion.2 ⟨⟨(α, β), hα, hβ, by dsimp only; omega, hαT, hβτ⟩, ?_⟩)
      exact ⟨mem_affineSpan_image_of_affOn hf hα hxα,
        hxx' ▸ mem_affineSpan_image_of_affOn hf hβ hxβ⟩

/-! ### Moves keep general position -/

section Move

variable {K : Cx N} {σ : Finset (Fin (N + 1))} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {Ψ : (Fin d → ℝ) → Fin d → ℝ} {W : Set (Fin d → ℝ)}

/-- **A move keeps general position on the pairs of faces not containing `σ`.** -/
theorem genPos_starMove_of_not (h : IsStarMove K σ f Ψ W) {T τ : Finset (Fin (N + 1))}
    (hT : T ∈ K.faces) (hτ : τ ∈ K.faces) (hσT : ¬ σ ⊆ T) (hστ : ¬ σ ⊆ τ) (hg : GenPos f T τ) :
    GenPos (starMove K σ Ψ f) T τ :=
  hg.congr (starMove_eqOn h hT hσT) (starMove_eqOn h hτ hστ)

/-- **A move keeps general position on `(σ, T)`** when the image of `T` meets the support `W`
only in `f(σ ∩ T)` (Lemma 5 d)): a moved point of `f(σ)` in `f(T)` is either unmoved or lies in
`W ∩ f(T) ⊆ f(σ ∩ T)`, which lies in the image of a facet of `T`. -/
theorem genPos_starMove_left (h : IsStarMove K σ f Ψ W) (hσK : σ ∈ K.faces)
    {T : Finset (Fin (N + 1))} (hT : T ∈ K.faces) (hσT : ¬ σ ⊆ T) (hTσ : ¬ T ⊆ σ)
    (hWT : W ∩ f '' face T ⊆ f '' face (σ ∩ T)) (hg : GenPos f σ T) :
    GenPos (starMove K σ Ψ f) σ T := by
  obtain ⟨Z, hZ, hsub⟩ := hg
  have heqT := starMove_eqOn h hT hσT
  have hσs : face σ ⊆ starSet K σ := face_subset_starSet hσK subset_rfl
  obtain ⟨i, hiT, hiσ⟩ := Finset.not_subset.1 hTσ
  have hfac : (⋃ j ∈ T, starMove K σ Ψ f '' face (T.erase j)) =
      ⋃ j ∈ T, f '' face (T.erase j) :=
    iUnion₂_congr fun j _ =>
      (heqT.mono (face_subset_face_of_subset (Finset.erase_subset j T))).image_eq
  refine ⟨Z, hZ, ?_⟩
  rw [heqT.image_eq, hfac]
  rintro y ⟨⟨x, hx, rfl⟩, hyT⟩
  rw [starMove_of_mem (hσs hx)] at hyT ⊢
  by_cases hxW : f x ∈ W
  · obtain ⟨z, hz, hzy⟩ := hWT ⟨h.maps _ ⟨x, hσs hx, rfl⟩ hxW, hyT⟩
    refine Or.inl (mem_iUnion₂.2 ⟨i, hiT, z, face_subset_face_of_subset (fun j hj => ?_) hz, hzy⟩)
    have hj' := Finset.mem_inter.1 hj
    exact Finset.mem_erase.2 ⟨fun he => hiσ (he ▸ hj'.1), hj'.2⟩
  · rw [h.out _ ⟨x, hσs hx, rfl⟩ hxW] at hyT ⊢
    exact hsub ⟨⟨x, hx, rfl⟩, hyT⟩

/-- **A move keeps general position on `(T, σ)`** when the image of `T` meets the support `W`
only in `f(σ ∩ T)` (Lemma 5 d)); the facets of `σ` are not moved. -/
theorem genPos_starMove_right (h : IsStarMove K σ f Ψ W) (hσK : σ ∈ K.faces)
    {T : Finset (Fin (N + 1))} (hT : T ∈ K.faces) (hσT : ¬ σ ⊆ T)
    (hWT : W ∩ f '' face T ⊆ f '' face (σ ∩ T)) (hg : GenPos f T σ) :
    GenPos (starMove K σ Ψ f) T σ := by
  obtain ⟨Z, hZ, hsub⟩ := hg
  have heqT := starMove_eqOn h hT hσT
  have hσs : face σ ⊆ starSet K σ := face_subset_starSet hσK subset_rfl
  obtain ⟨i, hiσ, hiT⟩ := Finset.not_subset.1 hσT
  have hfacEq : ∀ j ∈ σ, EqOn (starMove K σ Ψ f) f (face (σ.erase j)) := by
    intro j hj x hx
    rcases (σ.erase j).eq_empty_or_nonempty with he | hne
    · rw [he, face_empty_eq] at hx
      exact absurd hx (Set.notMem_empty x)
    · exact starMove_eqOn h (K.down_closed σ hσK _ (Finset.erase_subset j σ) hne)
        (fun hs => Finset.notMem_erase j σ (hs hj)) hx
  have hfac : (⋃ j ∈ σ, starMove K σ Ψ f '' face (σ.erase j)) =
      ⋃ j ∈ σ, f '' face (σ.erase j) :=
    iUnion₂_congr fun j hj => (hfacEq j hj).image_eq
  refine ⟨Z, hZ, ?_⟩
  rw [heqT.image_eq, hfac]
  rintro y ⟨hyT, ⟨x, hx, rfl⟩⟩
  rw [starMove_of_mem (hσs hx)] at hyT ⊢
  by_cases hxW : f x ∈ W
  · obtain ⟨z, hz, hzy⟩ := hWT ⟨h.maps _ ⟨x, hσs hx, rfl⟩ hxW, hyT⟩
    refine Or.inl (mem_iUnion₂.2 ⟨i, hiσ, z, face_subset_face_of_subset (fun j hj => ?_) hz, hzy⟩)
    have hj' := Finset.mem_inter.1 hj
    exact Finset.mem_erase.2 ⟨fun he => hiT (he ▸ hj'.2), hj'.1⟩
  · rw [h.out _ ⟨x, hσs hx, rfl⟩ hxW] at hyT ⊢
    exact hsub ⟨hyT, ⟨x, hx, rfl⟩⟩

end Move

end TopComb.HW
