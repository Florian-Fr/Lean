module

public import TopComb.InducedSubcomplexes.DoubleCone

/-!
# Replacing the vertices of a complex by colored copies

For a simplicial complex `K` on `V` and a set `κ` of colors let `colorInflation K κ` be the complex
on `V × κ` whose faces are the sets of vertices with distinct colors that project to a face of `K`.
If `K` is connected and there are at least two colors, this is a complex whose subcomplex for any
two colors is connected; for three colors, it is a balanced two-dimensional complex with the
fundamental group of `K`.

* `TopComb.InducedSubcomplexes.colorJoin U J`: the complex of the sets in `U × J` with distinct
  colors, a join of `|J|` copies of the discrete set `U`.
* `TopComb.InducedSubcomplexes.isConnBelow_colorJoin`: it is `(|J| - 2)`-connected.
* `TopComb.InducedSubcomplexes.isNConnected_inflationProjection`: the projection from the subcomplex
  of `colorInflation K κ` for `n + 1` colors to `K` is an `n`-connected map.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Nerve
  TopologicalSpace TopComb.ConnectedMaps

namespace TopComb.InducedSubcomplexes

variable {V κ : Type*}

/-! ### Joins of copies of a discrete set -/

/-- The complex on `V × κ` whose faces are the nonempty finite subsets of `U × J` whose elements
have distinct second components. -/
def colorJoin (U : Set V) (J : Set κ) : PreAbstractSimplicialComplex (V × κ) where
  faces := {σ | σ.Nonempty ∧ Set.InjOn Prod.snd (σ : Set (V × κ)) ∧ ∀ p ∈ σ, p.1 ∈ U ∧ p.2 ∈ J}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ hτ hne =>
    ⟨hne, h.2.1.mono (coe_subset.2 hτ), fun p hp => h.2.2 p (hτ hp)⟩⟩

theorem mem_colorJoin {U : Set V} {J : Set κ} {σ : Finset (V × κ)} : σ ∈ colorJoin U J ↔
    σ.Nonempty ∧ Set.InjOn Prod.snd (σ : Set (V × κ)) ∧ ∀ p ∈ σ, p.1 ∈ U ∧ p.2 ∈ J := Iff.rfl

theorem fullSub_colorJoin {U : Set V} {J : Set κ} (I : Set κ) (hI : I ⊆ J) :
    fullSub (colorJoin U J) (Prod.snd ⁻¹' I) = colorJoin U I :=
  le_antisymm (fun _ h => ⟨h.1.1, h.1.2.1, fun p hp => ⟨(h.1.2.2 p hp).1, h.2 hp⟩⟩)
    fun _ h => ⟨⟨h.1, h.2.1, fun p hp => ⟨(h.2.2 p hp).1, hI (h.2.2 p hp).2⟩⟩,
      fun p hp => (h.2.2 p hp).2⟩

variable [DecidableEq V] [DecidableEq κ]

theorem link_colorJoin {U : Set V} {J : Set κ} {u : V} {c : κ} (hu : u ∈ U) (hc : c ∉ J) :
    link (colorJoin U (insert c J)) {(u, c)} = colorJoin U J := by
  refine SetLike.ext fun σ => ?_
  rw [mem_link_nonempty, disjoint_singleton_right, mem_colorJoin, mem_colorJoin]
  constructor
  · rintro ⟨hne, huσ, -, hinj, hσ⟩
    refine ⟨hne, hinj.mono (coe_subset.2 subset_union_left), fun p hp => ?_⟩
    have h := hσ p (mem_union_left _ hp)
    refine ⟨h.1, h.2.resolve_left fun hpc => huσ ?_⟩
    have : p = (u, c) := hinj (mem_coe.2 (mem_union_left _ hp)) (mem_coe.2 (mem_union_right _
      (mem_singleton_self (u, c)))) hpc
    exact this ▸ hp
  · rintro ⟨hne, hinj, hσ⟩
    refine ⟨hne, fun h => hc (hσ _ h).2, hne.mono subset_union_left, ?_, fun p hp => ?_⟩
    · rw [coe_union, coe_singleton, Set.union_singleton, Set.injOn_insert fun h => hc (hσ _ h).2]
      refine ⟨hinj, ?_⟩
      rintro ⟨p, hp, hpc⟩
      have h := (hσ p hp).2
      rw [show p.2 = c from hpc] at h
      exact hc h
    · rcases mem_union.1 hp with hp | hp
      · exact ⟨(hσ p hp).1, .inr (hσ p hp).2⟩
      · rw [mem_singleton.1 hp]
        exact ⟨hu, .inl rfl⟩

/-- **The join of `n + 1` copies of a nonempty discrete set is `(n - 1)`-connected.** -/
theorem isConnBelow_colorJoin {U : Set V} (hU : U.Nonempty) {J : Finset κ} {n : ℕ}
    (hJ : J.card = n + 1) : IsConnBelow n (Poly (colorJoin U (J : Set κ))) := by
  obtain ⟨u, hu⟩ := hU
  induction n generalizing J with
  | zero =>
    obtain ⟨c, rfl⟩ := card_eq_one.1 hJ
    refine (isConnBelow_zero _).2 (NerveConn.nonempty_poly_of_mem (σ := {(u, c)})
      ⟨singleton_nonempty _, by simp, fun p hp => ?_⟩)
    rw [mem_singleton.1 hp]
    exact ⟨hu, by simp⟩
  | succ n ih =>
    obtain ⟨c, J, hc, rfl, hJ'⟩ := card_eq_succ.1 hJ
    rw [coe_insert]
    have hc' : c ∉ (J : Set κ) := hc
    refine isConnBelow_of_color (W := {p | p.2 = c}) (w₀ := (u, c)) rfl
      ⟨singleton_nonempty _, by simp, fun p hp => ?_⟩ ?_ ?_ ?_
    · rw [mem_singleton.1 hp]
      exact ⟨hu, .inl rfl⟩
    · exact fun σ hσ v hv w hw h₁ h₂ => hσ.2.1 hv hw (Eq.trans h₁ (Eq.symm h₂))
    · intro σ hσ hσc
      have h : σ ∈ colorJoin U (J : Set κ) :=
        ⟨hσ.1, hσ.2.1, fun p hp => ⟨(hσ.2.2 p hp).1, (hσ.2.2 p hp).2.resolve_left (hσc p hp)⟩⟩
      rw [← link_colorJoin hu hc'] at h
      have := (mem_link_nonempty.1 h).2.2
      rwa [union_comm, singleton_union] at this
    · rintro ⟨w, c'⟩ hw - hwK
      obtain rfl : c' = c := hw
      rw [link_colorJoin (hwK.2.2 _ (mem_singleton_self _)).1 hc']
      exact ih hJ'

/-- If there are finitely many colors, `colorJoin U univ` is balanced. -/
theorem isColorBalanced_colorJoin [Fintype κ] {U : Set V} (hU : U.Nonempty) :
    IsColorBalanced (colorJoin U (Set.univ : Set κ)) Prod.snd univ := by
  obtain ⟨u, hu⟩ := hU
  refine ⟨fun σ hσ => hσ.2.1, fun σ hσ => ?_⟩
  let τ := σ ∪ (univ \ σ.image Prod.snd).image (Prod.mk u)
  have hτ : ∀ p ∈ τ, p ∈ σ ∨ p.1 = u ∧ ∀ q ∈ σ, q.2 ≠ p.2 := fun p hp => by
    rcases mem_union.1 hp with hp | hp
    · exact .inl hp
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
      exact .inr ⟨rfl, fun q hq h => (mem_sdiff.1 hc).2 (mem_image.2 ⟨q, hq, h⟩)⟩
  refine ⟨τ, ⟨hσ.1.mono subset_union_left, fun p hp q hq hpq => ?_, fun p hp => ?_⟩,
    subset_union_left, eq_univ_of_forall fun c => ?_⟩
  · rcases hτ p hp with hp | ⟨hp, hp'⟩ <;> rcases hτ q hq with hq | ⟨hq, hq'⟩
    · exact hσ.2.1 hp hq hpq
    · exact absurd hpq (hq' p hp)
    · exact absurd hpq.symm (hp' q hq)
    · exact Prod.ext (hp.trans hq.symm) hpq
  · refine ⟨?_, Set.mem_univ _⟩
    rcases hτ p hp with hp | ⟨hp, -⟩
    · exact (hσ.2.2 p hp).1
    · exact hp ▸ hu
  · by_cases hc : c ∈ σ.image Prod.snd
    · exact image_mono _ subset_union_left hc
    · exact mem_image.2 ⟨(u, c), mem_union_right _ (mem_image_of_mem _
        (mem_sdiff.2 ⟨mem_univ _, hc⟩)), rfl⟩

/-! ### The inflation of a complex -/

variable (K : AbstractSimplicialComplex V) (κ)

/-- The complex on `V × κ` whose faces are the finite sets that project to a face of `K` and whose
elements have distinct colors. -/
def colorInflation : AbstractSimplicialComplex (V × κ) where
  faces := {σ | σ.image Prod.fst ∈ K ∧ Set.InjOn Prod.snd (σ : Set (V × κ))}
  isRelLowerSet_faces := fun σ h => ⟨image_nonempty.1 (K.isRelLowerSet_faces h.1).1,
    fun _ hτ hne => ⟨(K.isRelLowerSet_faces h.1).2 (image_mono _ hτ) (hne.image _),
      h.2.mono (coe_subset.2 hτ)⟩⟩
  singleton_mem := fun p => ⟨by rw [image_singleton]; exact K.singleton_mem _, by simp⟩

variable {κ K}

omit [DecidableEq κ] in
theorem mem_colorInflation {σ : Finset (V × κ)} : σ ∈ colorInflation κ K ↔
    σ.image Prod.fst ∈ K ∧ Set.InjOn Prod.snd (σ : Set (V × κ)) := Iff.rfl

omit [DecidableEq κ] in
theorem colorInflation_le : (colorInflation κ K).toPreAbstractSimplicialComplex ≤
    colorJoin Set.univ Set.univ := fun _ h =>
  ⟨image_nonempty.1 (K.isRelLowerSet_faces h.1).1, h.2, fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩

omit [DecidableEq κ] in
/-- The part of the inflation over a face `τ` of `K` is the join of copies of `τ`. -/
theorem fullSub_colorInflation {τ : Finset V} (hτ : τ ∈ K) (J : Set κ) :
    fullSub (fullSub (colorInflation κ K).toPreAbstractSimplicialComplex (Prod.snd ⁻¹' J))
      (Prod.fst ⁻¹' (τ : Set V)) = colorJoin (τ : Set V) J := by
  refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨image_nonempty.1 (K.isRelLowerSet_faces h.1.1.1).1, h.1.1.2, fun p hp =>
      ⟨h.2 hp, h.1.2 hp⟩⟩
  · refine ⟨⟨⟨(K.isRelLowerSet_faces hτ).2 (image_subset_iff.2 fun p hp => (h.2.2 p hp).1)
      (h.1.image _), h.2.1⟩, fun p hp => (h.2.2 p hp).2⟩, fun p hp => (h.2.2 p hp).1⟩

variable (K) in
/-- The projection from the subcomplex of the inflation for the colors in `J` to `K`. -/
def inflationProjection (J : Set κ) : SimplicialMap
    ((colorInflation κ K).restrict (Prod.snd ⁻¹' J)).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun p := p.1.1
  map_face' {σ} hσ := by
    classical
    rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_restrict_iff] at hσ
    have := hσ.1
    rwa [image_image] at this

theorem coe_inflationProjection (J : Set κ) :
    ⇑(inflationProjection K J) = fun p => p.1.1 := rfl

/-- **The projection from the inflation with `n + 1` colors to `K` is an `n`-connected map.** -/
theorem isNConnected_inflationProjection {J : Finset κ} {n : ℕ} (hJ : J.card = n + 1) :
    (inflationProjection K (J : Set κ)).realizationMap.IsNConnected n := by
  refine isNConnected_realizationMap_of_isConnBelow_preimage _ fun τ hτ => ?_
  have h := isConnBelow_colorJoin (κ := κ) (U := (τ : Set V)) (K.isRelLowerSet_faces hτ).1 hJ
  rw [← fullSub_colorInflation hτ] at h
  rw [← isConnBelow_poly_map_iff Subtype.val_injective]
  have e : (fullSub ((colorInflation κ K).restrict
      (Prod.snd ⁻¹' (J : Set κ))).toPreAbstractSimplicialComplex
        (inflationProjection K (J : Set κ) ⁻¹' (τ : Set V))).map Subtype.val =
      fullSub (fullSub (colorInflation κ K).toPreAbstractSimplicialComplex
        (Prod.snd ⁻¹' (J : Set κ))) (Prod.fst ⁻¹' (τ : Set V)) := by
    rw [fullSub_eq_map_restrict _ (Prod.snd ⁻¹' (J : Set κ)),
      ← AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex]
    refine SetLike.ext fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩
    · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.1 hσ
      refine ⟨mem_map_iff.2 ⟨ρ, hρ.1, rfl⟩, fun p hp => ?_⟩
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      exact hρ.2 hq
    · obtain ⟨ρ, hρ, rfl⟩ := mem_map_iff.1 hσ.1
      exact mem_map_iff.2 ⟨ρ, ⟨hρ, fun p hp => hσ.2 (mem_image_of_mem _ (mem_coe.1 hp))⟩, rfl⟩
  rwa [e]

end TopComb.InducedSubcomplexes
