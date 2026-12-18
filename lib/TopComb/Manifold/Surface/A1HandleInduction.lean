module

public import TopComb.Manifold.Surface.Model
public import TauCeti.Geometry.Manifold.Morse.Cell.HandlePushout
public import TauCeti.Geometry.Manifold.Morse.Deformation
public import TauCeti.Geometry.Manifold.Morse.Generic.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Induction over the handles of a Morse function

Half A1 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
A property `P X B` of compact spaces `X` with a distinguished closed subset `B` (the sublevel
`{f ≤ a}` of a Morse function and its top level `f⁻¹(a)`) which holds for empty spaces, is
invariant under homeomorphisms, and is preserved by attaching finitely many handles
`𝔻 k × 𝔻 (n - k)` along `B` in the pushout form of Milnor's handle attachment theorem
(`HandleClosed n P`), holds for every compact Hausdorff smooth boundaryless manifold of dimension
`n` with `B = ∅` (`HandleClosed.holds`).

The proof takes a Morse function `f` (TauCeti `exists_isMorse`) and proves `P {f ≤ a} {f = a}` for
every regular value `a`, by induction on the number of critical values below `a`
(`HandleClosed.sublevel`): below the minimum the sublevel is empty; across a band without
critical values the sublevels are homeomorphic, levels onto levels
(`TauCeti.exists_sublevelHomeomorph`); across a critical value `c` the sublevel `{f ≤ c + ε}` is the
pushout of `{f ≤ c - ε}` and the handles at the critical points on `f⁻¹(c)`
(`TauCeti.IsMorse.exists_isPushout_sublevel_handles`). Above the maximum the sublevel is `M`.

## Interface for halves A2 and A3

`HandleModelStatement` asks for one such property `P` for `n = 2` which, on a compact connected
Hausdorff space with `B = ∅`, yields a homeomorphism onto a polygon model `Polygon w`; the
intended `P X B` is "`X` is homeomorphic to a polygon model with free edges, `B` going onto the
free boundary". By `surfaceNormalFormStatement_of_handleModelStatement` it implies
`SurfaceNormalFormStatement`.

## Main results

* `TopComb.Surface.HandleClosed`: the closure properties.
* `TopComb.Surface.HandleClosed.sublevel`: `P {f ≤ a} {f = a}` for every regular value `a` of a
  Morse function on a compact manifold.
* `TopComb.Surface.HandleClosed.holds`: `P M ∅`.
* `TopComb.Surface.surfaceNormalFormStatement_of_handleModelStatement`.
-/

@[expose] public section

open Set Function Topology CategoryTheory Limits TauCeti
open scoped Manifold ContDiff

noncomputable section

universe u

namespace TopComb.Surface

/-- The closure properties of a property `P X B` of spaces `X` with a distinguished subset `B`
used for the induction over the handles of a Morse function on a manifold of dimension `n`: it
holds for empty spaces, it is invariant under homeomorphisms, and it passes from `(X, B)` to
`(Y, B')` when `Y` is obtained from the compact Hausdorff space `X` by attaching finitely many
handles `𝔻 (k i) × 𝔻 (n - k i)` along closed embeddings `α i` of `∂𝔻 (k i) × 𝔻 (n - k i)` with
disjoint images in `B`, as a pushout in `TopCat`, where `B'` consists of the tops
`𝔻 (k i) × ∂𝔻 (n - k i)` of the handles and of the points of `B` off the attaching regions. These
are the hypotheses that Milnor's handle attachment theorem in TauCeti's pushout form
(`TauCeti.IsMorse.exists_isPushout_sublevel_handles`) provides. -/
structure HandleClosed (n : ℕ) (P : ∀ (X : Type u) [TopologicalSpace X], Set X → Prop) :
    Prop where
  of_isEmpty : ∀ (X : Type u) [TopologicalSpace X] [IsEmpty X] (B : Set X), P X B
  of_homeomorph : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (B : Set X), P X B → P Y (e '' B)
  of_isPushout : ∀ (X Y ι : Type u) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [CompactSpace X] [T2Space Y] [CompactSpace Y] [Finite ι] (k : ι → ℕ), (∀ i, k i ≤ n) →
    ∀ (B : Set X) (B' : Set Y)
      (α : ∀ i, TopCat.of (TopCat.diskBoundary.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶
        TopCat.of X)
      (χ : ∀ i, TopCat.of (TopCat.disk.{u} (k i) × TopCat.disk.{u} (n - k i)) ⟶ TopCat.of Y)
      (j : TopCat.of X ⟶ TopCat.of Y),
      IsPushout (Sigma.desc α) (Limits.Sigma.map fun i ↦ TopCat.ofHom
          ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap (ContinuousMap.id _)))
        j (Sigma.desc χ) →
      (∀ i, IsClosedEmbedding (α i)) → Pairwise (Disjoint on fun i ↦ range (α i)) →
      (∀ i s, α i s ∈ B) →
      (∀ i w, χ i w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion (n - k i))) →
      (∀ x, (∀ i, x ∉ range (α i)) → (j x ∈ B' ↔ x ∈ B)) → IsClosed B →
      P X B → P Y B'

/-- **Interface for halves A2 and A3**: a property closed under handle attachments in dimension
`2` that identifies compact connected Hausdorff spaces with empty distinguished set with polygon
models. -/
def HandleModelStatement : Prop :=
  ∃ P : ∀ (X : Type u) [TopologicalSpace X], Set X → Prop, HandleClosed 2 P ∧
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X],
      P X ∅ → ∃ (n : ℕ) (w : EdgePairing n), Nonempty (X ≃ₜ Polygon w)

namespace HandleClosed

theorem isClosed_sublevel {X : Type*} [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g)
    (a : ℝ) : IsClosed {x | g x ≤ a} :=
  isClosed_le hg continuous_const

theorem compactSpace_sublevel {X : Type*} [TopologicalSpace X] [CompactSpace X] {g : X → ℝ}
    (hg : Continuous g) (a : ℝ) : CompactSpace {x | g x ≤ a} :=
  isCompact_iff_compactSpace.mp (isClosed_sublevel hg a).isCompact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ}
  {P : ∀ (X : Type u) [TopologicalSpace X], Set X → Prop}

/-- The top level `f⁻¹(a)` as a subset of the sublevel `{f ≤ a}`. -/
abbrev topLevel (f : M → ℝ) (a : ℝ) : Set {x | f x ≤ a} := {x | f x = a}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The critical values of a Morse function on a compact manifold are finitely many. -/
theorem finite_criticalValues (hf : IsMorse I f) : (f '' criticalPoints I f).Finite := by
  have := hf.finite_criticalPoints_inter (K := univ) isCompact_univ
  rw [inter_univ] at this
  exact this.image f

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Below every critical value the sublevel is empty: the minimum of `f` is a critical point. -/
theorem isEmpty_sublevel (hf : IsMorse I f) {a : ℝ}
    (ha : ∀ c ∈ f '' criticalPoints I f, a < c) : IsEmpty {x | f x ≤ a} := by
  refine ⟨fun x => ?_⟩
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn ⟨(x : M), mem_univ _⟩
    hf.contMDiff.continuous.continuousOn
  have hcrit : m ∈ criticalPoints I f := hm.mem_criticalPoints
  have h1 := ha _ ⟨m, hcrit, rfl⟩
  have hx : f x ≤ a := x.2
  have h2 : f m ≤ f x := hm (mem_univ (x : M))
  linarith

/-- Across a band without critical values. -/
theorem of_band (hP : HandleClosed (Module.finrank ℝ E) P) (hf : IsMorse I f) {a b : ℝ}
    (hab : a ≤ b) (hreg : ∀ c ∈ f '' criticalPoints I f, c ∉ Icc a b)
    (h : P {x | f x ≤ a} (topLevel f a)) : P {x | f x ≤ b} (topLevel f b) := by
  have hcomp : IsCompact (f ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  obtain ⟨e, he⟩ := exists_sublevelHomeomorph hf.contMDiff hab hcomp fun x hax hxb hx =>
    hreg (f x) ⟨x, mem_criticalPoints_iff_mfderiv_eq_zero.mpr hx, rfl⟩ ⟨hax, hxb⟩
  have h' := hP.of_homeomorph _ _ e.symm _ h
  have hset : e.symm '' topLevel f a = topLevel f b := by
    rw [e.image_symm]; ext y; exact he y
  rwa [hset] at h'

/-- Across a critical value `c`: from `{f ≤ c - ε}` to `{f ≤ c + ε}`. -/
theorem exists_of_critical (hP : HandleClosed (Module.finrank ℝ E) P) (hf : IsMorse I f)
    {c δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      (P {x | f x ≤ c - ε} (topLevel f (c - ε)) → P {x | f x ≤ c + ε} (topLevel f (c + ε))) := by
  have hcomp : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)) :=
    (isClosed_Icc.preimage hf.contMDiff.continuous).isCompact
  obtain ⟨ε, hε, hεδ, α, χ, j, hpush, hemb, hdisj, hα, hχ, hj⟩ :=
    hf.exists_isPushout_sublevel_handles hδ hcomp
  refine ⟨ε, hε, hεδ, fun h => ?_⟩
  have : Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    ((hf.finite_criticalPoints_inter (K := univ) isCompact_univ).subset
      (inter_subset_inter_right _ (subset_univ _))).to_subtype
  have := compactSpace_sublevel hf.contMDiff.continuous (c - ε)
  have := compactSpace_sublevel hf.contMDiff.continuous (c + ε)
  exact hP.of_isPushout _ _ _ _ (fun _ => manifoldMorseIndex_le_finrank) _ _ α χ j hpush hemb
    hdisj (fun i s => hα i s) (fun i w => hχ i w) (fun x hx => hj x hx)
    (isClosed_eq (hf.contMDiff.continuous.comp continuous_subtype_val) continuous_const) h

/-- **Induction over the critical values**: `P {f ≤ a} f⁻¹(a)` for every regular value `a`. -/
theorem sublevel (hP : HandleClosed (Module.finrank ℝ E) P) (hf : IsMorse I f) (a : ℝ)
    (ha : a ∉ f '' criticalPoints I f) : P {x | f x ≤ a} (topLevel f a) := by
  classical
  set S := (finite_criticalValues hf).toFinset with hS
  have hmemS : ∀ t, t ∈ S ↔ t ∈ f '' criticalPoints I f := fun t => Set.Finite.mem_toFinset _
  suffices key : ∀ N : ℕ, ∀ a : ℝ, a ∉ f '' criticalPoints I f →
      (S.filter (· ≤ a)).card = N → P {x | f x ≤ a} (topLevel f a) from key _ a ha rfl
  intro N
  induction N with
  | zero =>
    intro a ha hN
    have : IsEmpty {x | f x ≤ a} := isEmpty_sublevel hf fun c hc => by
      by_contra hle
      have : c ∈ S.filter (· ≤ a) := Finset.mem_filter.mpr ⟨(hmemS c).mpr hc, not_lt.mp hle⟩
      rw [Finset.card_eq_zero] at hN
      simp [hN] at this
    exact hP.of_isEmpty _ _
  | succ N ih =>
    intro a ha hN
    have hne : (S.filter (· ≤ a)).Nonempty := Finset.card_pos.mp (by omega)
    set c := (S.filter (· ≤ a)).max' hne with hc
    have hcmem := Finset.mem_filter.mp ((S.filter (· ≤ a)).max'_mem hne)
    rw [← hc] at hcmem
    have hcrit : c ∈ f '' criticalPoints I f := (hmemS c).mp hcmem.1
    have hca : c < a := lt_of_le_of_ne hcmem.2 fun h => ha (h ▸ hcrit)
    have hmax : ∀ t ∈ S, t ≤ a → t ≤ c := fun t ht hta =>
      (S.filter (· ≤ a)).le_max' t (Finset.mem_filter.mpr ⟨ht, hta⟩)
    -- a ball around `c` without other critical values
    have hopen : IsOpen ((((S.erase c : Finset ℝ) : Set ℝ))ᶜ) :=
      (S.erase c).finite_toSet.isClosed.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c (by simp)
    have hiso : ∀ t ∈ S, t ≠ c → r ≤ |t - c| := fun t ht htc => by
      by_contra hlt
      have : t ∈ Metric.ball c r := by rw [Metric.mem_ball, Real.dist_eq]; linarith
      exact hball this (by simp [htc, ht])
    obtain ⟨ε, hε, hεδ, hstep⟩ := exists_of_critical hP hf (c := c)
      (δ := min (r / 2) ((a - c) / 2)) (lt_min (by linarith) (by linarith))
    have hεr : ε < r := by linarith [min_le_left (r / 2) ((a - c) / 2)]
    have hεa : c + ε ≤ a := by linarith [min_le_right (r / 2) ((a - c) / 2)]
    have hfilter : S.filter (· ≤ c - ε) = (S.filter (· ≤ a)).erase c := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨ht, htle⟩
        exact ⟨by intro h; subst h; linarith, ht, by linarith⟩
      · rintro ⟨htc, ht, hta⟩
        refine ⟨ht, ?_⟩
        have h1 := hmax t ht hta
        have h2 := hiso t ht htc
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h2
        linarith
    have hlow : c - ε ∉ f '' criticalPoints I f := fun h => by
      have h2 := hiso _ ((hmemS _).mpr h) (by linarith)
      rw [show c - ε - c = -ε by ring, abs_neg, abs_of_pos hε] at h2
      linarith
    have hcard : (S.filter (· ≤ c - ε)).card = N := by
      rw [hfilter, Finset.card_erase_of_mem (Finset.mem_filter.mpr hcmem)]
      omega
    have hPlow := ih (c - ε) hlow hcard
    refine of_band hP hf hεa (fun t ht hmem => ?_) (hstep hPlow)
    have := hmax t ((hmemS t).mpr ht) hmem.2
    linarith [hmem.1]

include I in
/-- **`P` holds for the manifold itself**, with the empty distinguished set. -/
theorem holds (hP : HandleClosed (Module.finrank ℝ E) P) : P M ∅ := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := I) (M := M)
  obtain ⟨b, hb⟩ := (isCompact_range hf.contMDiff.continuous).bddAbove
  have hfb : ∀ x, f x ≤ b := fun x => hb ⟨x, rfl⟩
  have ha : b + 1 ∉ f '' criticalPoints I f := by
    rintro ⟨x, -, hx⟩; linarith [hfb x]
  have h := sublevel hP hf (b + 1) ha
  have huniv : {x | f x ≤ b + 1} = univ := eq_univ_of_forall fun x => by
    show f x ≤ b + 1; linarith [hfb x]
  let e : {x | f x ≤ b + 1} ≃ₜ M := (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ M)
  have h' := hP.of_homeomorph _ _ e _ h
  have hempty : e '' topLevel f (b + 1) = ∅ := by
    rw [image_eq_empty]
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    linarith [hfb x]
  rwa [hempty] at h'

end HandleClosed

/-- **Assembly of half A**: a property closed under handle attachments that identifies the closed
connected ones with polygon models gives the normal form of closed surfaces. -/
theorem surfaceNormalFormStatement_of_handleModelStatement (h : HandleModelStatement.{u}) :
    SurfaceNormalFormStatement.{u} := by
  intro M _ _ _ _ _ _
  obtain ⟨P, hP, hmodel⟩ := h
  have hP' : HandleClosed (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) P := by
    rwa [finrank_euclideanSpace_fin]
  exact hmodel M (hP'.holds (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))))

end TopComb.Surface
