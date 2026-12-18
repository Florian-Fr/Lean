module

public import TopComb.Dimension.PolyhedronExtension
public import TopComb.Dimension.RetractExtension
public import Mathlib.Order.Zorn
public import Mathlib.Topology.ShrinkingLemma

/-!
# Extending cross sections of bundles with connected polyhedral fiber

`TopComb.exists_section_extension_of_locallyFinite`: let `p : X → B` and let `C` be a locally
finite closed cover of `B` such that, on each `C i`, a continuous cross section over a closed
subset of `C i` extends to `C i`. Then a continuous cross section over a closed `A ⊆ B` extends to
`B`. The proof is Zorn's lemma on cross sections over `A ∪ ⋃_{i ∈ S} C i`, which are closed by
local finiteness.

`TopComb.exists_section_extension_of_hasCoveringDimLE`: if `p : X → B` is locally trivial with
fiber `F` homeomorphic to an `(n - 1)`-connected compact polyhedron, and `B` is paracompact
Hausdorff with `dim B ≤ n`, every cross section over a closed `A ⊆ B` extends to a global cross
section. This is Lemma II.9.2 of G. E. Bredon, *Introduction to Compact Transformation Groups*
(p. 105), where it is proved from Lemma II.9.1 (`TopComb.exists_extension_of_hasCoveringDimLE`)
by a transfinite induction over a well-ordered locally finite closed cover. The proof uses of the
fiber only Lemma II.9.1, so the lemma holds for a compact `(n - 1)`-connected Euclidean
neighborhood retract `F`
(`TopComb.exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`, through
`TopComb.exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract`); the polyhedral
form is the case of a compact polyhedron
(`TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph_realization`).
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb

variable {X B : Type*}

section Zorn

variable {p : X → B} {ι : Type*} {C : ι → Set B} {A : Set B}

/-- The domain `A ∪ ⋃_{i ∈ S} C i` of a partial cross section in
`TopComb.exists_section_extension_of_locallyFinite`. -/
def sectionDomain (C : ι → Set B) (A : Set B) (S : Set ι) : Set B :=
  A ∪ ⋃ i ∈ S, C i

theorem sectionDomain_eq_iUnion (S : Set ι) :
    sectionDomain C A S = ⋃ o : Option ι, o.elim A fun i => ⋃ (_ : i ∈ S), C i := by
  ext x
  simp only [sectionDomain, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro (hx | ⟨i, hi, hx⟩)
    · exact ⟨none, hx⟩
    · exact ⟨some i, by simpa [hi] using hx⟩
  · rintro ⟨o, hx⟩
    cases o with
    | none => exact Or.inl hx
    | some i =>
      by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, by simpa [hi] using hx⟩
      · simp [hi] at hx

variable [TopologicalSpace B]

theorem locallyFinite_sectionDomain_pieces (hCl : LocallyFinite C) (S : Set ι) :
    LocallyFinite fun o : Option ι => o.elim A fun i => ⋃ (_ : i ∈ S), C i :=
  locallyFinite_option.2 <| hCl.subset fun i => by
    by_cases hi : i ∈ S <;> simp [hi]

theorem isClosed_sectionDomain (hCc : ∀ i, IsClosed (C i)) (hCl : LocallyFinite C)
    (hA : IsClosed A) (S : Set ι) : IsClosed (sectionDomain C A S) := by
  rw [sectionDomain_eq_iUnion]
  refine (locallyFinite_sectionDomain_pieces hCl S).isClosed_iUnion fun o => ?_
  cases o with
  | none => exact hA
  | some i =>
    by_cases hi : i ∈ S
    · simpa [hi] using hCc i
    · simp [hi]

omit [TopologicalSpace B] in
theorem subset_sectionDomain {S : Set ι} {i : ι} (hi : i ∈ S) : C i ⊆ sectionDomain C A S :=
  fun _ hx => Or.inr (mem_biUnion hi hx)

omit [TopologicalSpace B] in
theorem sectionDomain_mono {S T : Set ι} (h : S ⊆ T) :
    sectionDomain C A S ⊆ sectionDomain C A T :=
  union_subset_union_right A (biUnion_subset_biUnion_left h)

omit [TopologicalSpace B] in
theorem sectionDomain_insert (S : Set ι) (i : ι) :
    sectionDomain C A (insert i S) = sectionDomain C A S ∪ C i := by
  simp only [sectionDomain, biUnion_insert]
  ext x
  simp only [mem_union]
  tauto

/-- **Extension along a locally finite closed cover.** Let `π : P → B` be continuous, let `C` be a
locally finite cover of `B` by closed sets, and let `R b τ` be a condition on functions
`τ : P → Y` that depends only on the values of `τ` on the fiber `π⁻¹(b)`. Suppose that for every
`i`, a function continuous on `π⁻¹(K)` and satisfying `R` over a closed `K ⊆ C i` agrees on `π⁻¹(K)`
with a function continuous on `π⁻¹(C i)` and satisfying `R` over `C i`. Then a function `τ₀`
continuous on `π⁻¹(A)` and satisfying `R` over a closed `A ⊆ B` agrees on `π⁻¹(A)` with a
continuous function satisfying `R` everywhere. -/
theorem exists_extension_of_locallyFinite {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {π : P → B} (hπ : Continuous π) (hCc : ∀ i, IsClosed (C i)) (hCl : LocallyFinite C)
    (hCu : ⋃ i, C i = univ) (R : B → (P → Y) → Prop)
    (hR : ∀ b τ τ', EqOn τ τ' (π ⁻¹' {b}) → R b τ → R b τ')
    (hext : ∀ i (K : Set B), IsClosed K → K ⊆ C i → ∀ τ : P → Y, ContinuousOn τ (π ⁻¹' K) →
      (∀ b ∈ K, R b τ) →
      ∃ t : P → Y, ContinuousOn t (π ⁻¹' C i) ∧ (∀ b ∈ C i, R b t) ∧ EqOn t τ (π ⁻¹' K))
    (hA : IsClosed A) (τ₀ : P → Y) (hτ₀c : ContinuousOn τ₀ (π ⁻¹' A)) (hτ₀R : ∀ b ∈ A, R b τ₀) :
    ∃ t : C(P, Y), (∀ b, R b t) ∧ EqOn t τ₀ (π ⁻¹' A) := by
  classical
  let D : Set ι → Set B := sectionDomain C A
  have hfib : ∀ {S : Set ι} {b : B}, b ∈ D S → π ⁻¹' {b} ⊆ π ⁻¹' D S := fun hb x hx => by
    rw [mem_preimage, mem_singleton_iff.1 hx]
    exact hb
  -- partial extensions over `π⁻¹(D S)`
  let α := {q : Set ι × (P → Y) // ContinuousOn q.2 (π ⁻¹' D q.1) ∧ (∀ b ∈ D q.1, R b q.2) ∧
    EqOn q.2 τ₀ (π ⁻¹' A)}
  let inst : Preorder α :=
    { le := fun a b => a.1.1 ⊆ b.1.1 ∧ EqOn a.1.2 b.1.2 (π ⁻¹' D a.1.1)
      le_refl := fun a => ⟨subset_rfl, fun _ _ => rfl⟩
      le_trans := fun a b c hab hbc =>
        ⟨hab.1.trans hbc.1, fun x hx => (hab.2 hx).trans
          (hbc.2 (preimage_mono (sectionDomain_mono hab.1) hx))⟩ }
  have hle : ∀ a b : α, a ≤ b ↔ a.1.1 ⊆ b.1.1 ∧ EqOn a.1.2 b.1.2 (π ⁻¹' D a.1.1) :=
    fun _ _ => Iff.rfl
  have hDA : ∀ S, A ⊆ D S := fun _ => subset_union_left
  have hD0 : D ∅ = A := by simp [D, sectionDomain]
  let q₀ : α := ⟨(∅, τ₀), by
    refine ⟨?_, ?_, fun _ _ => rfl⟩
    · simpa only [hD0] using hτ₀c
    · simpa only [hD0] using hτ₀R⟩
  have : Nonempty α := ⟨q₀⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := α) fun c hc ⟨q₁, hq₁⟩ => by
    -- the union of a nonempty chain
    let S : Set ι := ⋃ q ∈ c, q.1.1
    let τ : P → Y := fun x => if h : ∃ q ∈ c, π x ∈ D q.1.1 then h.choose.1.2 x else τ₀ x
    have hτ : ∀ q ∈ c, ∀ x, π x ∈ D q.1.1 → τ x = q.1.2 x := by
      intro q hq x hx
      have h : ∃ q ∈ c, π x ∈ D q.1.1 := ⟨q, hq, hx⟩
      simp only [τ, h, ↓reduceDIte]
      obtain ⟨hq', hx'⟩ := h.choose_spec
      rcases eq_or_ne h.choose q with he | hne
      · rw [he]
      rcases hc hq' hq hne with hl | hl
      · exact hl.2 hx'
      · exact (hl.2 hx).symm
    have hDS : ∀ b ∈ D S, ∃ q ∈ c, b ∈ D q.1.1 := by
      rintro b (hb | hb)
      · exact ⟨q₁, hq₁, hDA _ hb⟩
      · simp only [S, mem_iUnion, exists_prop] at hb
        obtain ⟨i, ⟨q, hq, hi⟩, hb⟩ := hb
        exact ⟨q, hq, subset_sectionDomain hi hb⟩
    have hcont : ContinuousOn τ (π ⁻¹' D S) := by
      simp only [D]
      rw [sectionDomain_eq_iUnion, preimage_iUnion]
      refine ((locallyFinite_sectionDomain_pieces hCl S).preimage_continuous hπ).continuousOn_iUnion
        (fun o => ?_) fun o => ?_
      · refine IsClosed.preimage hπ ?_
        cases o with
        | none => exact hA
        | some i =>
          by_cases hi : i ∈ S
          · simpa [hi] using hCc i
          · simp [hi]
      · cases o with
        | none =>
          exact (q₁.2.1.mono (preimage_mono (hDA _))).congr fun x hx =>
            hτ q₁ hq₁ x (hDA _ hx)
        | some i =>
          by_cases hi : i ∈ S
          · simp only [S, mem_iUnion, exists_prop] at hi
            obtain ⟨q, hq, hiq⟩ := hi
            have hi' : i ∈ S := mem_biUnion hq hiq
            simp only [Option.elim, hi', iUnion_true]
            exact (q.2.1.mono (preimage_mono (subset_sectionDomain hiq))).congr fun x hx =>
              hτ q hq x (subset_sectionDomain hiq hx)
          · simp only [Option.elim, hi, iUnion_false, preimage_empty]
            exact continuousOn_empty _
    let ub : α := ⟨(S, τ), hcont, fun b hb => by
        obtain ⟨q, hq, hbq⟩ := hDS b hb
        exact hR b q.1.2 τ (fun x hx => (hτ q hq x (hfib hbq hx)).symm) (q.2.2.1 b hbq),
      fun x hx => by
        show τ x = τ₀ x
        rw [hτ q₁ hq₁ x (hDA _ hx)]
        exact q₁.2.2.2 hx⟩
    exact ⟨ub, fun q hq => (hle q ub).2
      ⟨subset_biUnion_of_mem (u := fun q : α => q.1.1) hq, fun x hx => (hτ q hq x hx).symm⟩⟩
  -- the maximal partial extension is defined on `P`
  have hall : ∀ i, i ∈ m.1.1 := by
    intro i
    by_contra hi
    obtain ⟨t, htc, htR, hts⟩ := hext i (C i ∩ D m.1.1)
      ((hCc i).inter (isClosed_sectionDomain hCc hCl hA _)) inter_subset_left m.1.2
      (m.2.1.mono (preimage_mono inter_subset_right)) fun b hb => m.2.2.1 b hb.2
    let τ' : P → Y := fun x => if π x ∈ D m.1.1 then m.1.2 x else t x
    have hD' : D (insert i m.1.1) = D m.1.1 ∪ C i := sectionDomain_insert _ _
    have hcont : ContinuousOn τ' (π ⁻¹' D (insert i m.1.1)) := by
      rw [hD', preimage_union]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((isClosed_sectionDomain hCc hCl hA _).preimage hπ) ((hCc i).preimage hπ)
      · exact m.2.1.congr fun x hx => by simp only [τ', mem_preimage.1 hx, ↓reduceIte]
      · refine htc.congr fun x hx => ?_
        by_cases h : π x ∈ D m.1.1
        · simp only [τ', h, ↓reduceIte]
          exact (hts ⟨hx, h⟩).symm
        · simp only [τ', h, ↓reduceIte]
    let m' : α := ⟨(insert i m.1.1, τ'), hcont, fun b hb => by
        rw [hD'] at hb
        by_cases h : b ∈ D m.1.1
        · refine hR b m.1.2 τ' (fun x hx => ?_) (m.2.2.1 b h)
          have : π x ∈ D m.1.1 := by rw [mem_singleton_iff.1 hx]; exact h
          simp only [τ', this, ↓reduceIte]
        · refine hR b t τ' (fun x hx => ?_) (htR b (hb.resolve_left h))
          have : π x ∉ D m.1.1 := by rw [mem_singleton_iff.1 hx]; exact h
          simp only [τ', this, ↓reduceIte],
      fun x hx => by
        have : π x ∈ D m.1.1 := hDA _ hx
        simp only [τ', this, ↓reduceIte]
        exact m.2.2.2 hx⟩
    have hmm' : m ≤ m' := (hle m m').2 ⟨subset_insert _ _, fun x hx => by
      have : π x ∈ D m.1.1 := hx
      simp only [m', τ', this, ↓reduceIte]⟩
    exact hi (((hle m' m).1 (hm hmm')).1 (mem_insert i _))
  have hDu : D m.1.1 = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCu ▸ mem_univ x : x ∈ ⋃ i, C i)
    exact subset_sectionDomain (hall i) hi
  have hPu : π ⁻¹' D m.1.1 = univ := by rw [hDu, preimage_univ]
  refine ⟨⟨m.1.2, continuousOn_univ.1 (hPu ▸ m.2.1)⟩, fun b => m.2.2.1 b (hDu ▸ mem_univ b),
    m.2.2.2⟩

variable [TopologicalSpace X]

/-- **Extension of cross sections along a locally finite closed cover.** Let `p : X → B`, let `C`
be a locally finite cover of `B` by closed sets such that every continuous cross section of `p`
over a closed subset of some `C i` extends to a continuous cross section over `C i`. Then every
continuous cross section `s₀` of `p` over a closed set `A ⊆ B` (a function continuous on `A`
with `p (s₀ x) = x` on `A`) extends to a global continuous cross section. -/
theorem exists_section_extension_of_locallyFinite (hCc : ∀ i, IsClosed (C i))
    (hCl : LocallyFinite C) (hCu : ⋃ i, C i = univ)
    (hext : ∀ i (K : Set B), IsClosed K → K ⊆ C i → ∀ s : B → X, ContinuousOn s K →
      (∀ x ∈ K, p (s x) = x) →
      ∃ t : B → X, ContinuousOn t (C i) ∧ (∀ x ∈ C i, p (t x) = x) ∧ EqOn t s K)
    (hA : IsClosed A) (s₀ : B → X) (hs₀c : ContinuousOn s₀ A) (hs₀p : ∀ x ∈ A, p (s₀ x) = x) :
    ∃ t : C(B, X), (∀ x, p (t x) = x) ∧ EqOn t s₀ A :=
  exists_extension_of_locallyFinite (π := id) continuous_id hCc hCl hCu
    (fun b τ => p (τ b) = b) (fun b τ τ' h hτ => by rwa [← h (mem_singleton b)]) hext hA s₀ hs₀c
    hs₀p

end Zorn

variable [TopologicalSpace X] [TopologicalSpace B] {n : ℕ}

/-- **Locally finite closed shrinkings.** On a paracompact Hausdorff space, an open cover
`U : B → Set B` with `b ∈ U b` has a locally finite closed cover `C` with `C b ⊆ U b`. -/
theorem exists_locallyFinite_isClosed_cover [ParacompactSpace B] [T2Space B] (U : B → Set B)
    (hUo : ∀ b, IsOpen (U b)) (hbU : ∀ b, b ∈ U b) :
    ∃ C : B → Set B, (∀ b, IsClosed (C b)) ∧ LocallyFinite C ∧ ⋃ b, C b = univ ∧
      ∀ b, C b ⊆ U b := by
  obtain ⟨v, hvo, hvc, hvl, hvU⟩ := precise_refinement U hUo
    (eq_univ_of_forall fun b => mem_iUnion.2 ⟨b, hbU b⟩)
  obtain ⟨w, hwc, -, hwv⟩ := exists_iUnion_eq_closure_subset hvo hvl.point_finite hvc
  exact ⟨fun b => closure (w b), fun _ => isClosed_closure, hvl.subset hwv,
    eq_univ_of_univ_subset (hwc ▸ iUnion_mono fun _ => subset_closure),
    fun b => (hwv b).trans (hvU b)⟩

/-- **Lemma II.9.2 for locally trivial maps with Euclidean neighborhood retract fiber.** Let `B`
be paracompact Hausdorff with `dim B ≤ n` and let `p : X → B` be locally trivial with fiber `F`:
every point of `B` has an open neighborhood `U` with a homeomorphism `F × U ≃ₜ p⁻¹(U)` over `U`.
If `F` is a compact, `(n - 1)`-connected Euclidean neighborhood retract, every continuous cross
section of `p` over a closed `A ⊆ B` extends to a global continuous cross section. -/
theorem exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract
    [ParacompactSpace B] [T2Space B] (hdim : HasCoveringDimLE B n) {F : Type*}
    [TopologicalSpace F] [CompactSpace F] (hFr : IsEuclideanNeighborhoodRetract F)
    (hF : TopologicalSpace.IsConnBelow n F) {p : X → B}
    (htriv : ∀ b : B, ∃ (U : Set B) (_ : IsOpen U) (_ : b ∈ U) (φ : F × U ≃ₜ p ⁻¹' U),
      ∀ z, p (φ z) = z.2)
    {A : Set B} (hA : IsClosed A) (σ : C(A, X)) (hσ : ∀ a, p (σ a) = a) :
    ∃ τ : C(B, X), (∀ b, p (τ b) = b) ∧ ∀ a : A, τ a = σ a := by
  classical
  choose U hUo hbU φ hφ using htriv
  -- a locally finite closed cover by trivializing sets
  obtain ⟨C, hCc, hCl, hCu, hCU⟩ := exists_locallyFinite_isClosed_cover U hUo hbU
  obtain ⟨f₀⟩ := hF.1
  -- the inverse of a chart
  have hinv : ∀ i (x : X) (hx : p x ∈ U i), φ i ((φ i).symm ⟨x, hx⟩) = x := fun i x hx => by
    rw [Homeomorph.apply_symm_apply]
  have hinv₂ : ∀ i (x : X) (hx : p x ∈ U i), (((φ i).symm ⟨x, hx⟩).2 : B) = p x := fun i x hx => by
    have := hφ i ((φ i).symm ⟨x, hx⟩)
    rw [hinv i x hx] at this
    exact this.symm
  refine (fun H => ?_) (exists_section_extension_of_locallyFinite (p := p) (C := C)
    hCc hCl hCu ?_ hA
    (fun b => if h : b ∈ A then σ ⟨b, h⟩ else (φ b (f₀, ⟨b, hbU b⟩) : X)) ?_ ?_)
  · obtain ⟨τ, hτp, hτA⟩ := H
    exact ⟨τ, hτp, fun a => (hτA a.2).trans (by simp only [a.2, ↓reduceDIte])⟩
  · -- extension over one closed set of the cover, by Lemma II.9.1 in the fiber
    intro i K hK hKC s hsc hsp
    have hCc : IsClosed (C i) := hCc i
    have : ParacompactSpace (C i) := hCc.isClosedEmbedding_subtypeVal.paracompactSpace
    have hdimC : HasCoveringDimLE (C i) n := hCc.hasCoveringDimLE hdim
    let K' : Set (C i) := Subtype.val ⁻¹' K
    have hK' : IsClosed K' := hK.preimage continuous_subtype_val
    have hsU : ∀ y : K', p (s y.1.1) ∈ U i := fun y => by
      rw [hsp _ y.2]
      exact hCU i y.1.2
    let f : C(K', F) := ⟨fun y => ((φ i).symm ⟨s y.1.1, hsU y⟩).1, by
      refine continuous_fst.comp ((φ i).symm.continuous.comp ?_)
      refine Continuous.subtype_mk ?_ _
      exact hsc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun y => y.2⟩
    obtain ⟨g, hg⟩ :=
      exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hdimC hFr hF hK' f
    refine ⟨fun x => if h : x ∈ C i then (φ i (g ⟨x, h⟩, ⟨x, hCU i h⟩) : X) else s x, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (C i).domRestrict
          (fun x => if h : x ∈ C i then (φ i (g ⟨x, h⟩, ⟨x, hCU i h⟩) : X) else s x)
          = fun y : C i => (φ i (g y, ⟨y.1, hCU i y.2⟩) : X) := by
        funext y
        simp only [domRestrict_apply, y.2, ↓reduceDIte]
      rw [this]
      refine continuous_subtype_val.comp ((φ i).continuous.comp ?_)
      exact g.continuous.prodMk (continuous_subtype_val.subtype_mk _)
    · intro x hx
      simp only [hx, ↓reduceDIte]
      exact hφ i _
    · intro x hx
      have hxC : x ∈ C i := hKC hx
      simp only [hxC, ↓reduceDIte]
      have hgx := hg ⟨⟨x, hxC⟩, hx⟩
      simp only [f, ContinuousMap.coe_mk] at hgx
      have hsx : p (s x) ∈ U i := by
        rw [hsp x hx]
        exact hCU i hxC
      have h2 : ((φ i).symm ⟨s x, hsx⟩).2 = ⟨x, hCU i hxC⟩ := Subtype.ext <| by
        rw [hinv₂ i _ hsx, hsp x hx]
      calc (φ i (g ⟨x, hxC⟩, ⟨x, hCU i hxC⟩) : X)
          = (φ i ((φ i).symm ⟨s x, hsx⟩) : X) := by
            rw [hgx, ← h2]
        _ = s x := by rw [Homeomorph.apply_symm_apply]
  · -- the cross section over `A`
    rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict
        (fun b => if h : b ∈ A then σ ⟨b, h⟩ else (φ b (f₀, ⟨b, hbU b⟩) : X)) = σ := by
      funext a
      simp only [domRestrict_apply, a.2, ↓reduceDIte]
    rw [this]
    exact σ.continuous
  · intro x hx
    simp only [hx, ↓reduceDIte]
    exact hσ ⟨x, hx⟩

/-- **Lemma II.9.2 for locally trivial maps.** Let `B` be paracompact Hausdorff with
`dim B ≤ n` and let `p : X → B` be locally trivial with fiber `F`: every point of `B` has an open
neighborhood `U` with a homeomorphism `F × U ≃ₜ p⁻¹(U)` over `U`. If `F` is homeomorphic to the
realization of a simplicial complex on a finite vertex type and is `(n - 1)`-connected, every
continuous cross section of `p` over a closed `A ⊆ B` extends to a global continuous cross
section. -/
theorem exists_section_extension_of_hasCoveringDimLE [ParacompactSpace B] [T2Space B]
    (hdim : HasCoveringDimLE B n) {F : Type*} [TopologicalSpace F] {V : Type*} [Finite V]
    (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ F)
    (hF : TopologicalSpace.IsConnBelow n F) {p : X → B}
    (htriv : ∀ b : B, ∃ (U : Set B) (_ : IsOpen U) (_ : b ∈ U) (φ : F × U ≃ₜ p ⁻¹' U),
      ∀ z, p (φ z) = z.2)
    {A : Set B} (hA : IsClosed A) (σ : C(A, X)) (hσ : ∀ a, p (σ a) = a) :
    ∃ τ : C(B, X), (∀ b, p (τ b) = b) ∧ ∀ a : A, τ a = σ a := by
  have : CompactSpace F := e.compactSpace
  have : Nonempty F := hF.1
  exact exists_section_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hdim
    (IsEuclideanNeighborhoodRetract.of_homeomorph_realization L e) hF htriv hA σ hσ

end TopComb
