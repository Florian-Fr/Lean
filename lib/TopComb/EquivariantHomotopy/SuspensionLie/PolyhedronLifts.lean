module

public import TopComb.EquivariantRetracts.StrataExtension.PolyhedronBundles
public import TopComb.EquivariantHomotopy.SuspensionLie.StrictDiskLifting

/-!
# Equivariant lifts over a polyhedron of orbits

Let `G` be a compact Lie group, `W` a `G`-space with one orbit type `G/K`, `r : T → W/G` a map from
a finite polyhedron `T`, and `p : E → Z` a `G`-map. The pull-back of `W` along `r` is
`TopComb.orbitsOver`.

* `TopComb.exists_extension_orbitsOver_insert`: an equivariant map which is given over a subcomplex
  extends over one more simplex `σ`, with prescribed values, fixed by `K`, on a section over `σ`.
* `TopComb.exists_lift_orbitsOver`: if `dim T ≤ n` and `p^K : E^K → Z^K` has the strict disk lifting
  property in dimensions `≤ n`, then an equivariant map from the pull-back to `Z`, with an
  equivariant lift to `E` over a subcomplex, has an equivariant lift which extends the given one.

For `Z` a point the second statement is `TopComb.exists_extension_orbitsOver`.
-/

@[expose] public section

open Set Topology Metric MulAction

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {W : Type v} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  {ι : Type*} {K : Subgroup G}

/-- **Extension over one simplex.** Let an equivariant map `Φ` to `Y` be given on the part of the
pull-back of `W` over a subcomplex `S` which contains all proper faces of the simplex `σ`, but not
`σ`. Let `s` be a section over `σ` with values in the points with isotropy group `K`, and
`φ : σ → Y^K` a map which agrees with `Φ ∘ s` on the boundary of `σ`. Then `Φ` extends over `σ` with
the values `φ` on `s`. -/
theorem exists_extension_orbitsOver_insert [Finite ι] {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {S : Set (Finset ι)} {σ : Finset ι}
    (hne : σ.Nonempty) (hSf : ∀ ρ ∈ S, ∀ τ ⊆ ρ, τ.Nonempty → τ ∈ S)
    (hσS : σ ∉ S) (hσf : ∀ τ ⊂ σ, τ.Nonempty → τ ∈ S) {r : (ι → ℝ) → orbitRel.Quotient G W}
    (hr : ContinuousOn r (simplexUnion (insert σ S))) {s : (ι → ℝ) → W}
    (hs : ContinuousOn s (simplexFace σ))
    (hsr : ∀ t ∈ simplexFace σ, Quotient.mk (orbitRel G W) (s t) = r t ∧ stabilizer G (s t) = K)
    {Φ : (ι → ℝ) × W → Y} (hΦ : ContinuousOn Φ (orbitsOver r S))
    (hΦG : ∀ (g : G) t w, (t, w) ∈ orbitsOver r S → Φ (t, g • w) = g • Φ (t, w))
    {φ : (ι → ℝ) → fixedPoints K Y} (hφ : ContinuousOn φ (simplexFace σ))
    (hφΦ : ∀ t ∈ simplexFace σ, (∃ i ∈ σ, t i = 0) → (φ t : Y) = Φ (t, s t)) :
    ∃ Ψ : (ι → ℝ) × W → Y, ContinuousOn Ψ (orbitsOver r (insert σ S)) ∧
      (∀ (g : G) t w, (t, w) ∈ orbitsOver r (insert σ S) → Ψ (t, g • w) = g • Ψ (t, w)) ∧
      EqOn Ψ Φ (orbitsOver r S) ∧ ∀ t ∈ simplexFace σ, Ψ (t, s t) = φ t := by
  classical
  -- the boundary of the simplex
  let B : Set (ι → ℝ) := {t ∈ simplexFace σ | ∃ i ∈ σ, t i = 0}
  have hBS : ∀ t ∈ B, t ∈ simplexUnion S := by
    rintro t ⟨ht, i, hi, hti⟩
    have h1 := mem_simplexFace_erase ht hti
    exact mem_simplexUnion.2 ⟨_, hσf _ (Finset.erase_ssubset hi) (simplexFace_nonempty_of_mem h1),
      h1⟩
  have hSB : ∀ t ∈ simplexFace σ, t ∈ simplexUnion S → t ∈ B := fun t ht htS ↦ by
    refine ⟨ht, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨ρ, hρ, htρ⟩ := mem_simplexUnion.1 htS
    exact hσS (hSf ρ hρ σ (subset_of_mem_simplexFace htρ h) hne)
  have hsB : ∀ t ∈ B, (t, s t) ∈ orbitsOver r S := fun t ht ↦ ⟨hBS t ht, (hsr t ht.1).1⟩
  -- the map over the simplex
  have hex : ∀ t ∈ simplexFace σ, ∀ w, Quotient.mk (orbitRel G W) w = r t →
      ∃ g : G, g • s t = w := fun t ht w hw ↦
    Quotient.exact (hw.trans (hsr t ht).1.symm)
  let F : (ι → ℝ) × W → Y := fun p ↦
    if h : ∃ g : G, g • s p.1 = p.2 then h.choose • (φ p.1 : Y) else φ p.1
  have hF : ∀ t ∈ simplexFace σ, ∀ g : G, F (t, g • s t) = g • (φ t : Y) := fun t ht g ↦ by
    have h : ∃ g' : G, g' • s t = g • s t := ⟨g, rfl⟩
    have h1 : F (t, g • s t) = h.choose • (φ t : Y) := dite_eq_left h
    have h2 : g⁻¹ * h.choose ∈ K := by
      rw [← (hsr t ht).2, mem_stabilizer_iff, mul_smul, h.choose_spec, inv_smul_smul]
    have h3 : (g⁻¹ * h.choose) • (φ t : Y) = φ t := (φ t).2 ⟨_, h2⟩
    rw [h1]
    conv_rhs => rw [← h3, ← mul_smul, mul_inv_cancel_left]
  have hFG : ∀ t ∈ simplexFace σ, ∀ (g : G) w, Quotient.mk (orbitRel G W) w = r t →
      F (t, g • w) = g • F (t, w) := fun t ht g w hw ↦ by
    obtain ⟨a, rfl⟩ := hex t ht w hw
    rw [smul_smul, hF t ht, hF t ht, mul_smul]
  have hFΦ : ∀ t ∈ B, ∀ w, Quotient.mk (orbitRel G W) w = r t → F (t, w) = Φ (t, w) := by
    intro t ht w hw
    obtain ⟨a, rfl⟩ := hex t ht.1 w hw
    rw [hF t ht.1, hΦG _ _ _ (hsB t ht), hφΦ t ht.1 ht.2]
  let P : Set ((ι → ℝ) × W) := {p | p.1 ∈ simplexFace σ ∧ Quotient.mk (orbitRel G W) p.2 = r p.1}
  have : CompactSpace (simplexFace σ) := isCompact_iff_compactSpace.1 (isCompact_simplexFace σ)
  have hs' : Continuous fun t : simplexFace σ ↦ s t := hs.domRestrict
  let Q : G × simplexFace σ → P := fun p ↦ ⟨(p.2, p.1 • s p.2), p.2.2,
    (quotient_mk_orbitRel_smul _ _).trans (hsr p.2 p.2.2).1⟩
  have hQ : Continuous Q := Continuous.subtype_mk ((continuous_subtype_val.comp
    continuous_snd).prodMk (continuous_fst.smul (hs'.comp continuous_snd))) _
  have hQs : Function.Surjective Q := by
    rintro ⟨⟨t, w⟩, ht, hw⟩
    obtain ⟨a, ha⟩ := hex t ht w hw
    exact ⟨(a, ⟨t, ht⟩), Subtype.ext (Prod.ext rfl ha)⟩
  have hFc : ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict, (hQ.isClosedMap.isQuotientMap hQ
      hQs).continuous_iff]
    have : (P.domRestrict F) ∘ Q = fun p : G × simplexFace σ ↦ p.1 • (φ p.2 : Y) :=
      funext fun p ↦ hF p.2 p.2.2 p.1
    rw [this]
    exact continuous_fst.smul ((continuous_subtype_val.comp hφ.domRestrict).comp continuous_snd)
  have hPeq : orbitsOver r (insert σ S) = P ∪ orbitsOver r S := by
    ext p
    have : p.1 ∈ simplexUnion (insert σ S) ↔ p.1 ∈ simplexFace σ ∨ p.1 ∈ simplexUnion S := by
      rw [simplexUnion, biUnion_insert]
      rfl
    change _ ∧ _ ↔ (_ ∧ _) ∨ (_ ∧ _)
    rw [this, or_and_right]
  have hPc : IsClosed P := by
    have : P = orbitsOver r {σ} := by
      ext p
      simp [orbitsOver, P, simplexUnion]
    rw [this]
    exact isClosed_orbitsOver (hr.mono (simplexUnion_mono (by simp)))
  have hSc : IsClosed (orbitsOver r S) :=
    isClosed_orbitsOver (hr.mono (simplexUnion_mono (subset_insert _ _)))
  let Ψ : (ι → ℝ) × W → Y := fun p ↦ if p.1 ∈ simplexFace σ then F p else Φ p
  have hΨP : EqOn Ψ F P := fun p hp ↦ ite_eq_left hp.1
  have hΨS : EqOn Ψ Φ (orbitsOver r S) := fun p hp ↦ by
    by_cases h : p.1 ∈ simplexFace σ
    · exact (ite_eq_left h).trans (hFΦ p.1 (hSB _ h hp.1) p.2 hp.2)
    · exact ite_eq_right h
  refine ⟨Ψ, ?_, fun g t w htw ↦ ?_, hΨS, fun t ht ↦ ?_⟩
  · rw [hPeq]
    exact (hFc.congr hΨP).union_of_isClosed (hΦ.congr hΨS) hPc hSc
  · rw [hPeq] at htw
    rcases htw with h | h
    · have h' : (t, g • w) ∈ P := ⟨h.1, (quotient_mk_orbitRel_smul g w).trans h.2⟩
      rw [hΨP h, hΨP h']
      exact hFG t h.1 g w h.2
    · rw [hΨS h, hΨS (smul_mem_orbitsOver h g)]
      exact hΦG g t w h
  · refine (hΨP (x := (t, s t)) ⟨ht, (hsr t ht).1⟩).trans ?_
    have := hF t ht 1
    rwa [one_smul, one_smul] at this

variable {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z] [MulAction G E] [MulAction G Z]
  [ContinuousSMul G E]

/-- **Lifts over a polyhedron of orbits.** Let `G` be a compact Lie group, `W` a `G`-space all of
whose orbits have type `G/K`, `S` a finite complex of dimension at most `n`, `S₀` a subcomplex and
`r` a map from the polyhedron of `S` to `W/G`. Let `p : E → Z` be a `G`-map such that
`p^K : E^K → Z^K` has the strict disk lifting property in dimensions at most `n`. Let `β` be an
equivariant map to `Z` on the pull-back of `W`, and `Φ` an equivariant lift of `β` to `E` over `S₀`.
Then `β` has an equivariant lift which extends `Φ`. -/
theorem exists_lift_orbitsOver [Finite ι] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hW : ∀ w : W, orbitTypeOf G w = OrbitType.mk K) {n : ℕ} (p : C(E, Z))
    (hp : ∀ (g : G) e, p (g • e) = g • p e)
    (hpK : ∀ q ≤ n, HasStrictDiskLifting (fixedSetMap p hp K) q) {S S₀ : Set (Finset ι)}
    (hS : ∀ σ ∈ S, σ.Nonempty ∧ σ.card ≤ n + 1) (hSf : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S)
    (hS₀ : S₀ ⊆ S) (hS₀f : ∀ σ ∈ S₀, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S₀)
    {r : (ι → ℝ) → orbitRel.Quotient G W} (hr : ContinuousOn r (simplexUnion S))
    {β : (ι → ℝ) × W → Z} (hβ : ContinuousOn β (orbitsOver r S))
    (hβG : ∀ (g : G) t w, (t, w) ∈ orbitsOver r S → β (t, g • w) = g • β (t, w))
    {Φ : (ι → ℝ) × W → E} (hΦ : ContinuousOn Φ (orbitsOver r S₀))
    (hΦG : ∀ (g : G) t w, (t, w) ∈ orbitsOver r S₀ → Φ (t, g • w) = g • Φ (t, w))
    (hΦβ : ∀ q ∈ orbitsOver r S₀, p (Φ q) = β q) :
    ∃ Ψ : (ι → ℝ) × W → E, ContinuousOn Ψ (orbitsOver r S) ∧
      (∀ (g : G) t w, (t, w) ∈ orbitsOver r S → Ψ (t, g • w) = g • Ψ (t, w)) ∧
      EqOn Ψ Φ (orbitsOver r S₀) ∧ ∀ q ∈ orbitsOver r S, p (Ψ q) = β q := by
  classical
  induction hN : (S \ S₀).ncard using Nat.strong_induction_on generalizing S with
  | _ N ih =>
  rcases (S \ S₀).eq_empty_or_nonempty with h | h
  · rw [Subset.antisymm (sdiff_eq_empty.1 h) hS₀]
    exact ⟨Φ, hΦ, hΦG, fun _ _ ↦ rfl, hΦβ⟩
  -- a simplex of the largest dimension
  obtain ⟨σ, ⟨hσS, hσS₀⟩, hmax⟩ := (S \ S₀).toFinite.exists_maximalFor Finset.card _ h
  let S' := S \ {σ}
  have hS'S : S' ⊆ S := sdiff_subset
  have hins : insert σ S' = S := insert_sdiff_self_of_mem hσS
  have hS₀' : S₀ ⊆ S' := fun ρ hρ ↦ ⟨hS₀ hρ, fun h ↦ hσS₀ (h ▸ hρ)⟩
  have hS'f : ∀ ρ ∈ S', ∀ τ ⊆ ρ, τ.Nonempty → τ ∈ S' := fun ρ hρ τ hτ hne ↦ by
    refine ⟨hSf ρ hρ.1 τ hτ hne, fun h ↦ ?_⟩
    obtain rfl : τ = σ := h
    have hρ₀ : ρ ∉ S₀ := fun h ↦ hσS₀ (hS₀f ρ h τ hτ hne)
    have h1 := hmax ⟨hρ.1, hρ₀⟩ (Finset.card_le_card hτ)
    exact hρ.2 (Finset.eq_of_subset_of_card_le hτ h1).symm
  have hlt : (S' \ S₀).ncard < N := by
    rw [← hN]
    refine ncard_lt_ncard ⟨sdiff_subset_sdiff_left hS'S, fun h ↦ ?_⟩ (toFinite _)
    exact (h ⟨hσS, hσS₀⟩).1.2 rfl
  have hmono : orbitsOver r S' ⊆ orbitsOver r S := orbitsOver_mono r hS'S
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := ih _ hlt (S := S') (fun ρ hρ ↦ hS ρ hρ.1) hS'f
    hS₀' (hr.mono (simplexUnion_mono hS'S)) (hβ.mono hmono) (fun g t w h ↦ hβG g t w (hmono h)) rfl
  obtain ⟨hne, hcard⟩ := hS σ hσS
  have hσf : ∀ τ ⊂ σ, τ.Nonempty → τ ∈ S' := fun τ hτ hne ↦
    ⟨hSf σ hσS τ hτ.1 hne, fun h ↦ hτ.ne h⟩
  have hσ' : simplexFace σ ⊆ simplexUnion S := simplexFace_subset_simplexUnion hσS
  have hne' : (simplexFace σ).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨Pi.single i 1, fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · exact Pi.single_eq_of_ne (fun h : j = i ↦ hj (h ▸ hi)) _
    · rw [Finset.sum_pi_single']
      exact ite_eq_left hi
  obtain ⟨s, hs, hsr⟩ := exists_section_simplexFace hG hW hne' (hr.mono hσ')
  have hsS : ∀ t ∈ simplexFace σ, (t, s t) ∈ orbitsOver r S := fun t ht ↦ ⟨hσ' ht, (hsr t ht).1⟩
  have hsB : ∀ t ∈ {t ∈ simplexFace σ | ∃ i ∈ σ, t i = 0}, (t, s t) ∈ orbitsOver r S' := by
    rintro t ⟨ht, i, hi, hti⟩
    have h1 := mem_simplexFace_erase ht hti
    exact ⟨mem_simplexUnion.2 ⟨_, hσf _ (Finset.erase_ssubset hi) (simplexFace_nonempty_of_mem h1),
      h1⟩, (hsr t ht).1⟩
  have hsK : ∀ t ∈ simplexFace σ, ∀ k : K, (k : G) • s t = s t := fun t ht k ↦ by
    have : (k : G) ∈ stabilizer G (s t) := (hsr t ht).2 ▸ k.2
    exact this
  -- the maps on the section, with values in the fixed point sets
  obtain ⟨t₁, ht₁⟩ := hne'
  have hbf : ∀ t ∈ simplexFace σ, β (t, s t) ∈ fixedPoints K Z := fun t ht k ↦ by
    change (k : G) • β (t, s t) = _
    rw [← hβG _ _ _ (hsS t ht), hsK t ht]
  let b : (ι → ℝ) → fixedPoints K Z := fun t ↦
    if ht : β (t, s t) ∈ fixedPoints K Z then ⟨_, ht⟩ else ⟨_, hbf t₁ ht₁⟩
  have hb : ∀ t ∈ simplexFace σ, (b t : Z) = β (t, s t) := fun t ht ↦
    congrArg Subtype.val (dite_eq_left (hbf t ht))
  have hbc : ContinuousOn b (simplexFace σ) := by
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    exact (hβ.comp (continuousOn_id.prodMk hs) hsS).congr hb
  obtain ⟨k, hk⟩ : ∃ k, σ.card = k + 1 := ⟨σ.card - 1, by have := hne.card_pos; omega⟩
  have hpk := hpK k (by omega)
  obtain ⟨φ, hφ, hφb, hφB⟩ : ∃ φ : (ι → ℝ) → fixedPoints K E, ContinuousOn φ (simplexFace σ) ∧
      (∀ t ∈ simplexFace σ, fixedSetMap p hp K (φ t) = b t) ∧
      ∀ t ∈ simplexFace σ, (∃ i ∈ σ, t i = 0) → (φ t : E) = Ψ (t, s t) := by
    have hfix : ∀ t ∈ {t ∈ simplexFace σ | ∃ i ∈ σ, t i = 0}, Ψ (t, s t) ∈ fixedPoints K E :=
      fun t ht k ↦ by
        change (k : G) • Ψ (t, s t) = _
        rw [← h2 _ _ _ (hsB t ht), hsK t ht.1]
    obtain ⟨a', h5, h6⟩ := hpk.exists_lift_pair (isDiskPair_simplexFace hk)
      ⟨fun w ↦ ⟨Ψ (w.1, s w.1), hfix _ ⟨w.1.2, w.2⟩⟩, Continuous.subtype_mk (h1.comp_continuous
        ((by fun_prop : Continuous fun w : {w : simplexFace σ | ∃ i ∈ σ, (w : ι → ℝ) i = 0} ↦
          (w.1 : ι → ℝ)).prodMk (hs.comp_continuous (by fun_prop) fun w ↦ w.1.2))
          fun w ↦ hsB _ ⟨w.1.2, w.2⟩) _⟩
      ⟨fun w ↦ b w, hbc.domRestrict⟩ fun w ↦ Subtype.ext ((hb _ w.1.2).trans
        (h4 _ (hsB _ ⟨w.1.2, w.2⟩)).symm)
    let φ : (ι → ℝ) → fixedPoints K E := fun w ↦
      if hw : w ∈ simplexFace σ then a' ⟨w, hw⟩ else a' ⟨t₁, ht₁⟩
    have hφ : ∀ w (hw : w ∈ simplexFace σ), φ w = a' ⟨w, hw⟩ := fun w hw ↦ dite_eq_left hw
    refine ⟨φ, ?_, fun t ht ↦ (congrArg _ (hφ t ht)).trans (h6 ⟨t, ht⟩), fun t ht h ↦
      congrArg Subtype.val ((hφ t ht).trans (h5 ⟨⟨t, ht⟩, h⟩))⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact a'.continuous.congr fun w ↦ (hφ w w.2).symm
  obtain ⟨Ψ', h1', h2', h3', h4'⟩ := exists_extension_orbitsOver_insert hne hS'f
    (fun h ↦ h.2 rfl) hσf (hins ▸ hr) hs hsr h1 h2 hφ hφB
  rw [hins] at h1' h2'
  refine ⟨Ψ', h1', h2', fun q hq ↦ (h3' (orbitsOver_mono r hS₀' hq)).trans (h3 hq), ?_⟩
  rintro ⟨t, w⟩ hq
  by_cases ht : t ∈ simplexFace σ
  · obtain ⟨g, rfl⟩ : ∃ g : G, g • s t = w := Quotient.exact (hq.2.trans (hsr t ht).1.symm)
    rw [h2' g t _ (hsS t ht), hp, h4' t ht, hβG g t _ (hsS t ht), ← hb t ht, ← hφb t ht]
    rfl
  · have hq' : (t, w) ∈ orbitsOver r S' := by
      obtain ⟨ρ, hρ, htρ⟩ := mem_simplexUnion.1 hq.1
      exact ⟨mem_simplexUnion.2 ⟨ρ, ⟨hρ, fun h ↦ ht (h ▸ htρ)⟩, htρ⟩, hq.2⟩
    rw [h3' hq', h4 _ hq']

end TopComb
