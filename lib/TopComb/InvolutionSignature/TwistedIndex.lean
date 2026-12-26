module

public import TopComb.InvolutionSignature.CoverTube
public import TopComb.InvolutionSignature.TubeDuality

@[expose] public section

/-!
# The index near the critical points of a bundle that need not be orientable

Let `N` be the tube of `ν ⊕ ν` over a compact space `Y`, where `ν` has even rank `r ≥ 2`, with the
involution `(y, u, w) ↦ (y, w, u)` and a lower set. Let `p : Y' → Y` be a covering map with two
sheets and with involution `τ`, and let `Θ` be a class of `p^*ν` that is not zero on the fibres
with `τ^*Θ = -Θ`; for example, `Y'` is the space of the orientations of the fibres of `ν`. If `τ`
has cut data without fixed part, then the index of the form of `N` is the index of the form
`(x, x') ↦ ⟨π^*(x ⌣ x') ⌣ Ω, [N]⟩` of `Y`, where `Ω` is the class with pull-back `Θ_u ⌣ Θ_w`
(`TopComb.InvolutionSignature.quadIndex_form_doubleTube_of_cover`). The cover may be trivial over
some or all components of `Y`.

The proof shows that the index of `(x, x') ↦ λ'(x ⌣ τ^*x')` on `Y'` is zero, by the theorem on cut
data (`TopComb.InvolutionSignature.quadIndex_coverForm_eq_zero`). This theorem needs duality in the
open set `O` that detects the classes. There the cover is an embedding, and duality follows from
Poincaré duality in the part of `N` over `O`.
-/

noncomputable section

open Set Topology TauCeti Module Function TopologicalSpace
open TopComb.FramedManifolds TopComb.OrientationCovers

namespace TopComb.InvolutionSignature

/-- The charts of a space with an open embedding in a manifold. -/
@[implicit_reducible]
def chartedSpaceOfEmbedding {E X U : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace U] [ChartedSpace E X] [Nonempty U] {ι : C(U, X)} (hι : IsOpenEmbedding ι) :
    ChartedSpace E U where
  atlas := range fun x ↦ (hι.toOpenPartialHomeomorph ι).trans (chartAt E (ι x))
  chartAt x := (hι.toOpenPartialHomeomorph ι).trans (chartAt E (ι x))
  mem_chart_source x := by simp
  chart_mem_atlas x := mem_range_self x

theorem quadIndex_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℝ V] [Subsingleton V]
    (q : QuadraticForm ℝ V) : quadIndex q = 0 := by
  have h : -q = q := QuadraticMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, QuadraticMap.map_zero, QuadraticMap.map_zero]
  have h₁ := quadIndex_neg q
  rw [h] at h₁
  omega

/-- The relative cohomology of an empty space is zero. -/
theorem subsingleton_pairH_of_isEmpty {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]
    [IsEmpty X] (A : Set X) (n : ℕ) : Subsingleton (PairH k X A n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h (a : PairH k X A n) : a = 0 := by
    have h₁ : pairPull (ContinuousMap.id X) (mapsTo_id_of_subset subset_rfl) n a = a :=
      pairPull_id _ n a
    rw [pairPull_eq_zero _ fun x ↦ isEmptyElim x] at h₁
    exact h₁.symm
  rw [h a, h b]

variable {Y Y' V : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : C(Y, V →L[ℝ] V)} {ρ : ℝ} {n m : ℕ} {p : C(Y', Y)} {τ : C(Y', Y')}

/-- The tube of a pull-back along an open embedding is an open subset. -/
theorem isOpenEmbedding_tubeMap {O : Type} [TopologicalSpace O] {e : C(O, Y)}
    (he : IsOpenEmbedding e) : IsOpenEmbedding (tubeMap Q ρ e) := by
  refine ⟨IsEmbedding.of_comp (tubeMap Q ρ e).continuous continuous_subtype_val ?_, ?_⟩
  · exact (he.isEmbedding.prodMap (IsEmbedding.id (X := V × V))).comp .subtypeVal
  · have h : range (tubeMap Q ρ e) = tubeProj Q ρ ⁻¹' range e := by
      ext z
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.1.1, rfl⟩
      · rintro ⟨x, hx⟩
        have hx' : e x = z.1.1 := hx
        exact ⟨⟨(x, z.1.2), (congrArg (fun y ↦ Q y _) hx').trans z.2.1,
          (congrArg (fun y ↦ Q y _) hx').trans z.2.2.1, z.2.2.2⟩, Subtype.ext (Prod.ext hx' rfl)⟩
    rw [h]
    exact he.isOpen_range.preimage (tubeProj Q ρ).continuous

/-- The class `π^*d ⌣ W` of the tube, where `d` is a class of `Y` relative to an open set `S`. -/
def overClass {S : Set Y} (hS : IsOpen S) {s t : ℕ} (h : s + t = n) (d : PairH ℝ Y S s)
    (W : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) t) :
    PairH ℝ (doubleTube Q ρ) (tubeProj Q ρ ⁻¹' S ∪ tubeCompl Q ρ) n :=
  unionCup (hS.preimage (tubeProj Q ρ).continuous) isOpen_tubeCompl h
    (pairPull (tubeProj Q ρ) (mapsTo_preimage' _ S) s d) W

theorem mapsTo_tubeMap_over {S : Set Y} {S' : Set Y'} {g : C(Y', Y)} (hg : MapsTo g S' S) :
    MapsTo (tubeMap Q ρ g) (tubeProj (Q.comp g) ρ ⁻¹' S') (tubeProj Q ρ ⁻¹' S) :=
  fun _ hz ↦ hg hz

/-- The class `π^*d ⌣ W` is natural. -/
theorem pairPull_overClass {S : Set Y} (hS : IsOpen S) {S' : Set Y'} (hS' : IsOpen S')
    {g : C(Y', Y)} (hg : MapsTo g S' S) {s t : ℕ} (h : s + t = n) (d : PairH ℝ Y S s)
    (W : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) t) :
    pairPull (tubeMap Q ρ g) ((mapsTo_tubeMap_over hg).union_union (mapsTo_tubeMap g)) n
      (overClass hS h d W) = overClass hS' h (pairPull g hg s d)
        (pairPull (tubeMap Q ρ g) (mapsTo_tubeMap g) t W) := by
  have h₁ : (tubeProj Q ρ).comp (tubeMap Q ρ g) = g.comp (tubeProj (Q.comp g) ρ) := rfl
  have h₂ : pairPull (tubeMap Q ρ g) (mapsTo_tubeMap_over hg) s
      (pairPull (tubeProj Q ρ) (mapsTo_preimage' _ S) s d) =
        pairPull (tubeProj (Q.comp g) ρ) (mapsTo_preimage' _ S') s (pairPull g hg s d) :=
    pairPull_square h₁ _ _ _ _ s d
  refine (pairPull_unionCup (hS'.preimage (tubeProj (Q.comp g) ρ).continuous) isOpen_tubeCompl
    (hS.preimage (tubeProj Q ρ).continuous) isOpen_tubeCompl h (tubeMap Q ρ g)
      (mapsTo_tubeMap_over hg) (mapsTo_tubeMap g) _ W).trans ?_
  rw [h₂]
  rfl

/-- The restriction of `π^*d ⌣ W` to the pairs `(u, w) ≠ 0`. -/
theorem res_overClass {S : Set Y} (hS : IsOpen S) {s t : ℕ} (h : s + t = n) (d : PairH ℝ Y S s)
    (W : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) t) :
    res subset_union_right n (overClass hS h d W) =
      cupPull (tubeCompl Q ρ) (tubeProj Q ρ) h W (toAbs S s d) := by
  refine (res_unionCup (hS.preimage (tubeProj Q ρ).continuous) isOpen_tubeCompl h _ W).trans ?_
  rw [toAbs_pairPull, ← cupPull_comp]
  rfl

/-- The transfer of a class whose image under the involution is zero on a part of the cover. -/
theorem IsDoubleCover.pairPull_comp_descend {E B X : Type} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace X] {q : C(E, B)} {T : C(E, E)} (hq : IsDoubleCover q T)
    {A : Set B} (i : C(X, E)) (c : PairH ℝ E (q ⁻¹' A) (n + 1))
    (hc : pairPull (T.comp i) ((hq.mapsTo A).comp (mapsTo_preimage' i _)) (n + 1) c = 0) :
    pairPull (q.comp i) (mapsTo_preimage' (q.comp i) A) (n + 1) (hq.descend A n c) =
      (1 / 2 : ℝ) • pairPull i (mapsTo_preimage' i (q ⁻¹' A)) (n + 1) c := by
  refine (pairPull_pairPull i (mapsTo_preimage' i _) q (mapsTo_preimage' q A) _ _).symm.trans ?_
  rw [hq.pairPull_descend, map_smul, map_add, pairPull_pairPull, hc, add_zero]

section Vanishing

variable [CompactSpace Y] [T2Space Y'] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [T2Space (doubleTube Q ρ)] [ChartedSpace E (doubleTube Q ρ)]
  (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)
  (hp : IsDoubleCover p τ) {r s : ℕ}
  {Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) r}

/-- **The value of a class with support in a set on which the cover is an embedding.** Let `O` be an
open subset of `Y'` such that `p` is an open embedding on `O`, and `d` a class of `Y'` with compact
support in `O`. Then `λ'(d)` is half of the value of `π^*d ⌣ Θ_u ⌣ Θ_w` on the part of the tube over
`O`. -/
theorem coverFunctional_of_support (hρ : 0 < ρ) {O : Set Y'} {i : C(O, Y')} (hi : ∀ x, i x = x.1)
    (he : IsOpenEmbedding (p.comp i)) (hO : ∀ x ∈ O, τ x ∉ O)
    [T2Space (doubleTube (Q.comp (p.comp i)) ρ)]
    [ChartedSpace E (doubleTube (Q.comp (p.comp i)) ρ)] (h : s + (r + r) = n + 1)
    (K : Compacts O) {S : Set Y'} (hK : IsOpen S) (d : PairH ℝ Y' S s)
    (hiK : MapsTo i (K : Set O)ᶜ S) (hSK : ∀ y ∉ S, ∃ x ∈ K, i x = y) :
    coverFunctional hp o hn hρ (coverClass ρ Θ) h (toAbs S s d) =
      (1 / 2 : ℝ) * compactValue (o.comap (isOpenEmbedding_tubeMap he)) hn hρ K h
        (tubeClass ρ (pairPull (bundleMap (Q.comp p) i) (mapsTo_bundleMap i) r Θ))
          (pairPull i hiK s d) := by
  have hι := isOpenEmbedding_tubeMap (Q := Q) (ρ := ρ) he
  let q := tubeMap Q ρ p
  let i' : C(doubleTube (Q.comp (p.comp i)) ρ, doubleTube (Q.comp p) ρ) := tubeMap (Q.comp p) ρ i
  obtain ⟨b, hb⟩ : ∃ b, b = overClass hK h d (tubeClass ρ Θ) := ⟨_, rfl⟩
  -- the set of the tube over the image of `K`
  let L : Set Y := (p.comp i) '' K
  have hL : IsCompact L := K.isCompact.image (p.comp i).continuous
  let A := tubeOver Q ρ L
  have hA₁ : q ⁻¹' A ⊆ tubeProj (Q.comp p) ρ ⁻¹' S ∪ tubeCompl (Q.comp p) ρ := by
    rintro z (hz | hz)
    · refine .inl (by_contra fun h' ↦ ?_)
      obtain ⟨x, hx, hxz⟩ := hSK _ h'
      exact hz ⟨x, hx, congrArg p hxz⟩
    · exact .inr hz
  have hA₂ : tubeCompl Q ρ ⊆ A := subset_union_right
  let c := res hA₁ (n + 1) b
  have h₁ : cupPull (q ⁻¹' tubeCompl Q ρ) (tubeProj (Q.comp p) ρ) h (coverClass ρ Θ)
      (toAbs S s d) = res (preimage_mono hA₂) (n + 1) c := by
    refine (res_overClass hK h d (tubeClass ρ Θ)).symm.trans ?_
    rw [← hb]
    exact (res_res (preimage_mono hA₂) hA₁ (n + 1) b).symm
  have hF : IsCompact Aᶜ := isCompact_compl_tubeOver hL hρ
  have hAι : tubeMap Q ρ (p.comp i) ⁻¹' A = tubeOver (Q.comp (p.comp i)) ρ K := by
    ext z
    refine or_congr (not_congr ⟨?_, fun hz ↦ ⟨_, hz, rfl⟩⟩) Iff.rfl
    rintro ⟨x, hx, hxz⟩
    have h₂ : x = z.1.1 := he.injective hxz
    rwa [h₂] at hx
  have hF' := isCompact_compl_tubeOver (Q := Q.comp (p.comp i)) K.isCompact hρ
  have hF₁ : IsCompact (tubeMap Q ρ (p.comp i) ⁻¹' A)ᶜ := by
    rw [hAι]
    exact hF'
  have hAr : Aᶜ ⊆ range (tubeMap Q ρ (p.comp i)) := by
    intro z hz
    obtain ⟨x, -, hx⟩ : z.1.1 ∈ L := by_contra fun h ↦ hz (.inl h)
    have hx' : p (i x) = z.1.1 := hx
    exact ⟨⟨(x, z.1.2), (congrArg (fun y ↦ Q y _) hx').trans z.2.1,
      (congrArg (fun y ↦ Q y _) hx').trans z.2.2.1, z.2.2.2⟩, Subtype.ext (Prod.ext hx' rfl)⟩
  -- the pull-back of the transfer to the part over `O`
  let X : PairH ℝ (doubleTube (Q.comp (p.comp i)) ρ) (tubeOver (Q.comp (p.comp i)) ρ K) (n + 1) :=
    overClass K.isCompact.isClosed.isOpen_compl h (pairPull i hiK s d)
      (tubeClass ρ (pairPull (bundleMap (Q.comp p) i) (mapsTo_bundleMap i) r Θ))
  have hX : pairPull i' ((mapsTo_tubeMap_over hiK).union_union (mapsTo_tubeMap i)) (n + 1) b =
      X := by
    rw [hb, pairPull_overClass hK K.isCompact.isClosed.isOpen_compl hiK, pairPull_tubeClass]
  have h₅ : pairPull i' (mapsTo_preimage' i' (q ⁻¹' A)) (n + 1) c = res hAι.subset (n + 1) X := by
    rw [← hX]
    exact (pairPull_res i' _ hA₁ (n + 1) b).trans (res_pairPull i' _ hAι.subset (n + 1) b).symm
  have h₆ : pairPull ((tubeDeck Q ρ hp.apply_eq).comp i')
      (((hp.tube Q ρ).mapsTo A).comp (mapsTo_preimage' i' _)) (n + 1) c = 0 := by
    rw [pairPull_res, pairPull_eq_zero]
    · rfl
    · refine fun z ↦ .inl (by_contra fun h' ↦ ?_)
      obtain ⟨x, -, hxz⟩ := hSK _ h'
      refine hO _ z.1.1.2 ?_
      have h₇ : i x = τ (i z.1.1) := hxz
      rw [hi, hi] at h₇
      exact h₇ ▸ x.2
  have h₃ : pairPull (tubeMap Q ρ (p.comp i)) (mapsTo_preimage' _ A) (n + 1)
      ((hp.tube Q ρ).descend A n c) = (1 / 2 : ℝ) • res hAι.subset (n + 1) X :=
    ((hp.tube Q ρ).pairPull_comp_descend i' c h₆).trans (congrArg _ h₅)
  rw [coverFunctional_apply]
  refine (congrArg (fun x ↦ endFunctional o hn (isCompact_compl_tubeCompl hρ)
    ((hp.tube Q ρ).descend (tubeCompl Q ρ) n x)) h₁).trans ?_
  rw [← (hp.tube Q ρ).res_descend hA₂, endFunctional_res_of_subset o hn _ hF,
    ← endFunctional_comap o hn hι hF hAr hF₁, h₃, map_smul]
  exact congrArg ((1 / 2 : ℝ) • ·) (endFunctional_res_of_subset (o.comap hι) hn hF₁ hF' _ X)

omit [CompactSpace Y] [T2Space Y'] in
theorem IsDoubleCover.eq_or_eq_of_apply_eq (hp : IsDoubleCover p τ) {x y : Y'} (h : p x = p y) :
    y = x ∨ y = τ x := by
  let t (z : Y') : TopComb.SimplexCochains.Sing (TopCat.of Y') 0 :=
    mkSimplex (ContinuousMap.const _ z)
  have ht (z : Y') (v) : simplexMap (t z) v = z :=
    DFunLike.congr_fun (simplexMap_mkSimplex (ContinuousMap.const _ z)) v
  let v : Convexity.StdSimplex ℝ (Fin 1) := Classical.arbitrary _
  refine (hp.eq_or_eq 0 (t x) (t y) (simplexMap_injective fun v ↦ ?_)).imp (fun h ↦ ?_) fun h ↦ ?_
  · rw [simplexMap_push, simplexMap_push, ht, ht, h]
  · rw [← ht y v, h, ht]
  · rw [← ht y v, h, simplexMap_push, ht]

omit [CompactSpace Y] [T2Space Y'] in
/-- A double cover is an open embedding on the open sets that are disjoint from their images. -/
theorem IsDoubleCover.isOpenEmbedding (hp : IsDoubleCover p τ) (hl : IsLocalHomeomorph p)
    {O : Set Y'} (hO : IsOpen O) (hO' : ∀ x ∈ O, τ x ∉ O) :
    IsOpenEmbedding (p.comp (inclMap O)) := by
  refine (hl.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
    fun x y hxy ↦ ?_
  rcases hp.eq_or_eq_of_apply_eq hxy with h | h
  · exact Subtype.ext h.symm
  · exact absurd (h ▸ y.2) (hO' x x.2)

theorem bijective_toAbs_of_eq_empty {k : Type} [CommRing k] {X : Type} [TopologicalSpace X]
    {A : Set X} (h : A = ∅) (n : ℕ) : Bijective (toAbs (k := k) A n) := by
  subst h
  exact bijective_toAbs_empty n

variable [FiniteDimensional ℝ V] (hQ : ∀ y, IsIdempotentElem (Q y)) {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : 2 ≤ finrank ℝ F)
  (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
  {Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F)}
  (hΘ : IsNonzeroOnFibres F Θ) {j : ℕ}

include hQ hF hr hΘ in
/-- **Duality in an open set on which the cover is an embedding.** -/
theorem eq_zero_of_forall_cover (hρ : 0 < ρ) (hl : IsLocalHomeomorph p) {O : Set Y'}
    (hO : IsOpen O) (hO' : ∀ x ∈ O, τ x ∉ O) (h : (j + 1) + (j + 1) = s)
    (h₂ : s + (finrank ℝ F + finrank ℝ F) = n + 1) (κ : AbsH ℝ O (j + 1))
    (hκ : ∀ (L : Compacts Y') (_ : (L : Set Y') ⊆ O) (a : PairH ℝ Y' (L : Set Y')ᶜ (j + 1)),
      ∃ d : PairH ℝ Y' (L : Set Y')ᶜ s, toOpen O (L : Set Y')ᶜ s d =
          cupPull _ (ContinuousMap.id _) h (toOpen O _ _ a) κ ∧
        coverFunctional hp o hn hρ (coverClass ρ Θ) h₂ (toAbs _ s d) = 0) : κ = 0 := by
  rcases isEmpty_or_nonempty O with hempty | ⟨⟨x₀⟩⟩
  · have := subsingleton_pairH_of_isEmpty (k := ℝ) (∅ : Set O) (j + 1)
    obtain ⟨a, rfl⟩ := (bijective_toAbs_empty (k := ℝ) (j + 1)).2 κ
    rw [Subsingleton.elim a 0, map_zero]
  have he := hp.isOpenEmbedding hl hO hO'
  have hι := isOpenEmbedding_tubeMap (Q := Q) (ρ := ρ) he
  have : Nonempty (doubleTube (Q.comp (p.comp (inclMap O))) ρ) :=
    ⟨⟨(x₀, 0, 0), map_zero _, map_zero _, by simpa using pow_pos hρ 2⟩⟩
  let := chartedSpaceOfEmbedding (E := E) hι
  have : T2Space (doubleTube (Q.comp (p.comp (inclMap O))) ρ) := hι.isEmbedding.t2Space
  refine eq_zero_of_forall_tube (Q := Q.comp (p.comp (inclMap O))) (o.comap hι) hn hρ
    (fun y ↦ hQ _) hF (fun y ↦ hr _) (hΘ.bundleMap (inclMap O)) h h₂ κ fun K a ↦ ?_
  obtain ⟨L, hL⟩ : ∃ L : Compacts Y', (L : Set Y') = inclMap O '' K :=
    ⟨⟨_, K.isCompact.image (inclMap O).continuous⟩, rfl⟩
  have hLO : (L : Set Y') ⊆ O := by
    rw [hL]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hKL : (K : Set O) = inclMap O ⁻¹' L := by
    rw [hL]
    exact (Subtype.val_injective.preimage_image _).symm
  have hi : MapsTo (inclMap O) (K : Set O)ᶜ (L : Set Y')ᶜ := fun x hx ↦ by
    rwa [hKL] at hx
  have hi' : ∀ x, inclMap O x ∉ (L : Set Y') → x ∈ (K : Set O)ᶜ := fun x hx ↦ by
    rwa [hKL]
  obtain ⟨a, rfl⟩ := (bijective_pairPull_of_isOpenEmbedding (k := ℝ) hO.isOpenEmbedding_subtypeVal
    L.isCompact.isClosed (fun x hx ↦ ⟨⟨x, hLO hx⟩, rfl⟩) hi hi' (j + 1)).2 a
  obtain ⟨d, hd, hd'⟩ := hκ L hLO a
  have hd₁ : pairPull (inclMap O) hi s d = cupPull (K : Set O)ᶜ (ContinuousMap.id O) h
      (pairPull (inclMap O) hi (j + 1) a) κ := by
    have hsub : (K : Set O)ᶜ ⊆ trace O (L : Set Y')ᶜ := hi
    have h₁ := congrArg (res hsub s) hd
    rw [res_cupPull] at h₁
    refine (res_pairPull (inclMap O) (mapsTo_inclMap O _) hsub s d).symm.trans (h₁.trans ?_)
    exact congrArg (fun b ↦ cupPull _ _ h b κ)
      (res_pairPull (inclMap O) (mapsTo_inclMap O _) hsub (j + 1) a)
  rw [coverFunctional_of_support o hn hp hρ (fun _ ↦ rfl) he hO' h₂ K
    L.isCompact.isClosed.isOpen_compl d hi fun y hy ↦ by
      have hy' : y ∈ (L : Set Y') := not_not.1 hy
      rwa [hL] at hy', hd₁] at hd'
  exact (mul_eq_zero.1 hd').resolve_left (by norm_num)

include hQ hF hr hΘ in
/-- **The index of the form `(x, x') ↦ λ'(x ⌣ τ^*x')` is zero** if the involution of the double
cover has cut data without fixed part. -/
theorem quadIndex_coverForm_eq_zero (hρ : 0 < ρ) (hl : IsLocalHomeomorph p)
    (hτ : pairPull (bundleDeck Q hp.apply_eq) (mapsTo_bundleDeck hp.apply_eq) _ Θ = -Θ)
    (he : Even (j + 1)) (h₂ : (j + 1 + (j + 1)) + (finrank ℝ F + finrank ℝ F) = n + 1)
    [FiniteDimensional ℝ (AbsH ℝ Y' (j + 1))] (c : Cut Y') (hcT : c.T = τ) (hc : c.part = ∅)
    (hD : c.Detects ℝ (j + 1)) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap ((Piece.baseForm (coverFunctional hp o hn hρ
      (coverClass ρ Θ) h₂)).compl₂ (absPull τ (j + 1)))) = 0 := by
  subst hcT
  have hfin : c.fin = ∅ := eq_empty_of_subset_empty (c.fin_subset.trans hc.subset)
  let l := coverFunctional hp o hn hρ (coverClass ρ Θ) h₂
  let e := LinearEquiv.ofBijective _ (bijective_toAbs_of_eq_empty (k := ℝ) hfin (j + 1))
  have : FiniteDimensional ℝ (PairH ℝ Y' c.fin (j + 1)) := Module.Finite.equiv e.symm
  have : IsEmpty c.part := isEmpty_coe_sort.2 hc
  have := subsingleton_pairH_of_isEmpty (k := ℝ) (trace c.part c.lowFin) (j + 1)
  have hdeck : pairPull (tubeDeck Q ρ hp.apply_eq) ((hp.tube Q ρ).mapsTo (tubeCompl Q ρ)) _
      (coverClass ρ Θ) = coverClass ρ Θ := pairPull_tubeDeck_tubeClass hp hτ _
  have hcore : ∀ x ∈ c.core, c.T x ∉ c.core := fun x hx h ↦ by
    rcases c.core_subset_side h with h' | h'
    · exact c.core_disj_up x hx h'
    · exact (hc ▸ h' : c.T x ∈ (∅ : Set Y'))
  have key := c.quadIndex_totalForm_eq rfl he (l ∘ₗ toAbs c.fin _) (fun a ↦ ?_) hD fun κ hκ ↦ ?_
  · rw [quadIndex_of_subsingleton (LinearMap.BilinMap.toQuadraticMap
      (c.partForm rfl (l ∘ₗ toAbs c.fin _)))] at key
    refine (quadIndex_eq_of_linearEquiv e fun x ↦ ?_).symm.trans key
    change l (cohomologyCup rfl (toAbs c.fin _ x) (absPull c.T _ (toAbs c.fin _ x))) =
      l (toAbs c.fin _ (pairCup c.fin rfl x (pairPull c.T c.mapsTo_fin (j + 1) x)))
    rw [toAbs_pairCup, toAbs_pairPull]
  · change l (toAbs c.fin _ (pairPull c.T c.mapsTo_fin _ a)) = l (toAbs c.fin _ a)
    rw [toAbs_pairPull]
    exact coverFunctional_deck hp o hn hρ hdeck h₂ _
  · refine eq_zero_of_forall_cover o hn hp hQ hF hr hΘ hρ hl c.isOpen_core hcore rfl h₂ κ
      fun L hL a ↦ ?_
    obtain ⟨d, hd⟩ := (bijective_toOpen (k := ℝ) c.isOpen_core L.isCompact.isClosed.isOpen_compl
      ((compl_compl _).subset.trans hL) (j + 1 + (j + 1))).2
        (cupPull _ (ContinuousMap.id _) rfl (toOpen c.core _ _ a) κ)
    refine ⟨d, hd, ?_⟩
    have h₁ := hκ L hL a
    rw [← hd, localValue_toOpen] at h₁
    change l (toAbs c.fin _ (res _ _ d)) = 0 at h₁
    rwa [toAbs_res] at h₁

include hQ hF hr hΘ in
/-- **The index of the form near the critical points of a bundle that need not be orientable.**
Let `p : Y' → Y` be a covering map with two sheets and involution `τ`, and let `Θ` be a class of the
pulled-back bundle that is not zero on the fibres, with `τ^*Θ = -Θ`. Let `Ω` be the class of the
tube `N` of `ν ⊕ ν` with pull-back `Θ_u ⌣ Θ_w`. If `τ` has cut data without fixed part, then the
index of the form of a piece on `N` with the involution `(y, u, w) ↦ (y, w, u)` and a lower set is
the index of the form `(x, x') ↦ ⟨π^*(x ⌣ x') ⌣ Ω, [N]⟩` on `Hʲ⁺¹(Y; ℝ)`. -/
theorem quadIndex_form_doubleTube_of_cover (hρ : 0 < ρ) (hl : IsLocalHomeomorph p)
    (he : Even (finrank ℝ F)) (he' : Even (j + 1))
    (hτ : pairPull (bundleDeck Q hp.apply_eq) (mapsTo_bundleDeck hp.apply_eq) _ Θ = -Θ)
    {Ω : PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (finrank ℝ F + finrank ℝ F)}
    (hΩ : pairPull (tubeMap Q ρ p) (mapsTo_tubeMap p) _ Ω = tubeClass ρ Θ)
    (c : Cut Y') (hcT : c.T = τ) (hc : c.part = ∅) (hD : c.Detects ℝ (j + 1))
    [FiniteDimensional ℝ (AbsH ℝ Y' (j + 1))] (P : Piece (doubleTube Q ρ))
    (hT : P.T = tubeSwap Q ρ) (hU : IsLowerSet P.low) (h : j + 1 + finrank ℝ F = m)
    (hm : m + m = n + 1)
    (h₂ : (j + 1 + (j + 1)) + (finrank ℝ F + finrank ℝ F) = n + 1) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
        (Piece.baseForm (orientedFunctional o hn hρ Ω h₂))) := by
  have h₁ := quadIndex_coverForm hp hT hU o hn hρ hQ hF hr he hΘ hτ hΩ h hm h₂
  rw [quadIndex_coverForm_eq_zero o hn hp hQ hF hr hΘ hρ hl hτ he' h₂ c hcT hc hD] at h₁
  exact (sub_eq_zero.1 h₁.symm).symm

end Vanishing

end TopComb.InvolutionSignature
