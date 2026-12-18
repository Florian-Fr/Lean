module

public import TopComb.Volovikov.CharacterCover
public import TopComb.Cech.Finitistic
import TopComb.Cech.FinitisticCover
import TopComb.Cech.FinitisticOrbit
import TopComb.TransformationGroups.OrbitSpace
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.LocallyFinite.Basic

public section

/-!
# Finite character covers of finitistic spaces

On the orbit space, Ostrand's refinement gives finitely many closed sets
in open sets assembled from disjoint families. The local character functions
glue on those disjoint families, one coordinate per nontrivial character.
Cutoff functions on the orbit space extend the resulting coordinates to the
whole space while preserving equivariance.
-/

noncomputable section

open Set Topology MulAction Multiplicative

namespace TopComb.Volovikov

/-- A finite family of continuous functions transforming by nontrivial characters, real for
`p = 2`, whose nonvanishing loci cover the space. -/
abbrev HasFiniteCharacterCover (G : Type) [Group G] (p : ℕ) (Y : Type)
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∃ (m : ℕ) (χ : Fin m → (G →* Multiplicative (ZMod p))) (φ : Fin m → Y → ℂ),
    (∀ j, χ j ≠ 1) ∧ (∀ j, Continuous (φ j)) ∧
    (∀ j (g : G) y, φ j (g • y) = ζ p ^ (toAdd (χ j g)).val * φ j y) ∧
    (p = 2 → ∀ j y, (φ j y).im = 0) ∧ (∀ y, ∃ j, φ j y ≠ 0)

variable {p : ℕ} [Fact p.Prime] {G Y : Type} [Group G]
  [TopologicalSpace Y] [MulAction G Y]

local notation "π" => (Quotient.mk (orbitRel G Y))

omit [TopologicalSpace Y] in
private theorem orbitMk_smul (g : G) (y : Y) : π (g • y) = π y :=
  Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩)

private abbrev NontrivialCharacter (G : Type) [Group G] (p : ℕ) :=
  {χ : G →* Multiplicative (ZMod p) // χ ≠ 1}

private structure LocalCharacterFamily (p : ℕ) (W : Set (orbitRel.Quotient G Y)) where
  coefficient : NontrivialCharacter G p → Y → ℂ
  continuousOn_coefficient : ∀ a, ContinuousOn (coefficient a) (π ⁻¹' W)
  equivariant : ∀ a (g : G) y, π y ∈ W →
    coefficient a (g • y) = ζ p ^ (toAdd (a.val g)).val * coefficient a y
  real : p = 2 → ∀ a y, π y ∈ W → (coefficient a y).im = 0
  covers : ∀ y, π y ∈ W → ∃ a, coefficient a y ≠ 0

private def LocalCharacterFamily.restrict {W V : Set (orbitRel.Quotient G Y)}
    (f : LocalCharacterFamily p W) (h : V ⊆ W) : LocalCharacterFamily p V :=
  ⟨f.coefficient, fun a => (f.continuousOn_coefficient a).mono (preimage_mono h),
    fun a g y hy => f.equivariant a g y (h hy),
    fun hp a y hy => f.real hp a y (h hy), fun y hy => f.covers y (h hy)⟩

private theorem localCharacterFamily_of_moved [Finite G] [ContinuousConstSMul G Y]
    [T1Space Y] [NormalSpace Y] (hcomm : ∀ g h : G, g * h = h * g)
    (hexp : ∀ g : G, g ^ p = 1) {y : Y} {g : G} (hg : g • y ≠ y) :
    ∃ W : Set (orbitRel.Quotient G Y), IsOpen W ∧ π y ∈ W ∧
      Nonempty (LocalCharacterFamily p W) := by
  classical
  obtain ⟨χ, f, hχ, hf, heq, hreal, hy⟩ :=
    exists_nonzero_character_function_at hcomm hexp hg
  let U : Set Y := {x | f x ≠ 0}
  let W := π '' U
  let F (a : NontrivialCharacter G p) : Y → ℂ := if a.val = χ then f else fun _ => 0
  refine ⟨W, isOpenMap_quotient_mk'_mul _ (isOpen_ne_fun hf continuous_const),
    mem_image_of_mem π hy, ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro a
    by_cases ha : a.val = χ
    · simpa only [F, ite_eq_left ha] using hf.continuousOn (s := π ⁻¹' W)
    · simpa only [F, ite_eq_right ha] using
        continuousOn_const (c := (0 : ℂ)) (s := π ⁻¹' W)
  · intro a g x _
    by_cases ha : a.val = χ
    · simpa only [F, ite_eq_left ha, ha] using heq g x
    · simp [F, ha]
  · intro hp a x _
    by_cases ha : a.val = χ
    · simpa only [F, ite_eq_left ha] using hreal hp x
    · simp [F, ha]
  · rintro x ⟨z, hz, he⟩
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact he)
    refine ⟨⟨χ, hχ⟩, ?_⟩
    simp only [F, ite_eq_left rfl]
    intro hx
    exact hz (by rw [← hg, heq, hx, mul_zero])

omit [Fact (Nat.Prime p)] in
private theorem localCharacterFamily_sUnion
    (𝒲 : Set (Set (orbitRel.Quotient G Y)))
    (h𝒲 : ∀ W ∈ 𝒲, IsOpen W ∧ Nonempty (LocalCharacterFamily p W))
    (hd : 𝒲.PairwiseDisjoint id) : Nonempty (LocalCharacterFamily p (⋃₀ 𝒲)) := by
  classical
  let localFamily (W : 𝒲) := Classical.choice (h𝒲 W W.property).2
  have hchoose (q : ↑(⋃₀ 𝒲)) : ∃ W : 𝒲, q.val ∈ W.val := by
    obtain ⟨W, hW, hq⟩ := mem_sUnion.mp q.property
    exact ⟨⟨W, hW⟩, hq⟩
  choose pick hpick using hchoose
  let f (a : NontrivialCharacter G p) (y : Y) : ℂ :=
    if hy : π y ∈ ⋃₀ 𝒲 then (localFamily (pick ⟨π y, hy⟩)).coefficient a y else 0
  have hvalue (a : NontrivialCharacter G p) (W : 𝒲) {y : Y} (hy : π y ∈ W.val) :
      f a y = (localFamily W).coefficient a y := by
    have hU : π y ∈ ⋃₀ 𝒲 := mem_sUnion.mpr ⟨W, W.property, hy⟩
    have he : pick ⟨π y, hU⟩ = W := by
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (hd (pick ⟨π y, hU⟩).property W.property hne)
        (hpick ⟨π y, hU⟩) hy
    change (if hy : π y ∈ ⋃₀ 𝒲
      then (localFamily (pick ⟨π y, hy⟩)).coefficient a y else 0) = _
    rw [dite_eq_left hU]
    exact congrArg (fun K : 𝒲 => (localFamily K).coefficient a y) he
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · intro a y hy
    let W := pick ⟨π y, hy⟩
    have hyW : π y ∈ W.val := hpick ⟨π y, hy⟩
    have hW : IsOpen (π ⁻¹' W.val) := (h𝒲 W W.property).1.preimage continuous_quot_mk
    exact (((localFamily W).continuousOn_coefficient a).congr
      (fun _ hz => hvalue a W hz)).continuousAt (hW.mem_nhds hyW) |>.continuousWithinAt
  · intro a g y hy
    let W := pick ⟨π y, hy⟩
    have hyW : π y ∈ W.val := hpick ⟨π y, hy⟩
    have hgyW : π (g • y) ∈ W.val := by rwa [orbitMk_smul]
    rw [hvalue a W hgyW, hvalue a W hyW]
    exact (localFamily W).equivariant a g y hyW
  · intro hp a y hy
    let W := pick ⟨π y, hy⟩
    have hyW : π y ∈ W.val := hpick ⟨π y, hy⟩
    rw [hvalue a W hyW]
    exact (localFamily W).real hp a y hyW
  · intro y hy
    let W := pick ⟨π y, hy⟩
    have hyW : π y ∈ W.val := hpick ⟨π y, hy⟩
    obtain ⟨a, ha⟩ := (localFamily W).covers y hyW
    exact ⟨a, (hvalue a W hyW).trans_ne ha⟩

omit [Fact (Nat.Prime p)] in
private theorem exists_globalCoefficients [NormalSpace (orbitRel.Quotient G Y)]
    {F W : Set (orbitRel.Quotient G Y)} (hF : IsClosed F) (hW : IsOpen W) (hFW : F ⊆ W)
    (A : LocalCharacterFamily p W) :
    ∃ f : NontrivialCharacter G p → Y → ℂ, (∀ a, Continuous (f a)) ∧
      (∀ a (g : G) y, f a (g • y) = ζ p ^ (toAdd (a.val g)).val * f a y) ∧
      (p = 2 → ∀ a y, (f a y).im = 0) ∧ (∀ y, π y ∈ F → ∃ a, f a y ≠ 0) := by
  obtain ⟨V, hV, hFV, hVW⟩ := normal_exists_closure_subset hF hW hFW
  have hd : Disjoint Vᶜ F := disjoint_left.mpr fun _ hv hf => hv (hFV hf)
  obtain ⟨β, hβ₀, hβ₁, -⟩ :=
    exists_continuous_zero_one_of_isClosed hV.isClosed_compl hF hd
  let f (a : NontrivialCharacter G p) (y : Y) : ℂ := (β (π y) : ℂ) * A.coefficient a y
  have hzero {y : Y} (hy : π y ∉ closure V) : β (π y) = 0 :=
    hβ₀ (fun hv => hy (subset_closure hv))
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : π y ∈ W
    · exact ((Complex.continuous_ofReal.comp (β.continuous.comp continuous_quot_mk)).continuousOn.mul
        (A.continuousOn_coefficient a)).continuousAt
        ((hW.preimage continuous_quot_mk).mem_nhds hy)
    · have hz : ContinuousOn (f a) (π ⁻¹' (closure V)ᶜ) := by
        refine (continuousOn_const (c := (0 : ℂ))).congr (fun z hz => ?_)
        simp [f, hzero hz]
      exact hz.continuousAt
        ((isClosed_closure.isOpen_compl.preimage continuous_quot_mk).mem_nhds
          (fun hv => hy (hVW hv)))
  · intro a g y
    change (β (π (g • y)) : ℂ) * A.coefficient a (g • y) =
      ζ p ^ (toAdd (a.val g)).val * ((β (π y) : ℂ) * A.coefficient a y)
    rw [orbitMk_smul]
    by_cases hy : π y ∈ W
    · rw [A.equivariant a g y hy]
      ring
    · simp [hzero (fun hv => hy (hVW hv))]
  · intro hp a y
    by_cases hy : π y ∈ W
    · simp [f, Complex.mul_im, A.real hp a y hy]
    · simp [f, hzero (fun hv => hy (hVW hv))]
  · intro y hy
    obtain ⟨a, ha⟩ := A.covers y (hFW hy)
    have hβ : β (π y) = 1 := hβ₁ hy
    exact ⟨a, by simpa [f, hβ] using ha⟩

variable [Finite G] [ContinuousConstSMul G Y] [T2Space Y] [ParacompactSpace Y]

private theorem orbitSpace_separation :
    T2Space (orbitRel.Quotient G Y) ∧ ParacompactSpace (orbitRel.Quotient G Y) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  refine ⟨t2Space_orbitRel_quotient, ⟨fun ι U hU hcover => ?_⟩⟩
  obtain ⟨V, hVo, hVc, hVlf, hVU⟩ := precise_refinement (fun i => π ⁻¹' U i)
    (fun i => (hU i).preimage continuous_quot_mk)
    (by rw [← preimage_iUnion, hcover, preimage_univ])
  have hproper : IsProperMap π := isProperMap_orbitRel_mk
  refine ⟨ι, fun i => π '' V i, fun i => isOpenMap_quotient_mk'_mul _ (hVo i),
    ?_, hVlf.image_of_isClosedMap hproper.isClosedMap
      (fun _ => hproper.isCompact_preimage isCompact_singleton),
    fun i => ⟨i, (image_mono (hVU i)).trans (image_preimage_subset _ _)⟩⟩
  rw [← image_iUnion, hVc, image_univ_of_surjective Quotient.mk_surjective]

/-- A finite elementary abelian group action on a paracompact Hausdorff space with a
finitistic orbit space and without global fixed points admits a finite character cover. -/
theorem exists_character_cover_of_finitistic_orbits
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y) (hB : Cech.Finitistic (orbitRel.Quotient G Y)) :
    HasFiniteCharacterCover G p Y := by
  classical
  have hsep := orbitSpace_separation (G := G) (Y := Y)
  have := hsep.1
  have := hsep.2
  let P (W : Set (orbitRel.Quotient G Y)) := Nonempty (LocalCharacterFamily p W)
  have hl (q : orbitRel.Quotient G Y) : ∃ W, IsOpen W ∧ q ∈ W ∧ P W := by
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g, hg⟩ := hfree y
    exact localCharacterFamily_of_moved hcomm hexp hg
  obtain ⟨n, F, hFc, hFU, hF⟩ := hB.exists_closed_cover P hl
    (fun _ _ _ h ⟨A⟩ => ⟨A.restrict h⟩) (fun 𝒲 h𝒲 hd => localCharacterFamily_sUnion 𝒲 h𝒲 hd)
  choose W hWo hFW hWp using hF
  choose f hfc hfe hfr hfn using fun k =>
    exists_globalCoefficients (hFc k) (hWo k) (hFW k) (Classical.choice (hWp k))
  let : Fintype (NontrivialCharacter G p) := Fintype.ofFinite _
  let J := Fin n × NontrivialCharacter G p
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => (e j).2.val, fun j => f (e j).1 (e j).2,
    fun j => (e j).2.property, fun j => hfc _ _, fun j => hfe _ _, fun hp j => hfr _ hp _, ?_⟩
  intro y
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hFU.symm ▸ mem_univ (π y) : π y ∈ ⋃ k, F k)
  obtain ⟨a, ha⟩ := hfn k y hk
  refine ⟨e.symm (k, a), ?_⟩
  change f (e (e.symm (k, a))).1 (e (e.symm (k, a))).2 y ≠ 0
  rwa [Equiv.apply_symm_apply]

/-- A finite character cover exists on a finitistic paracompact Hausdorff space
with an elementary abelian group action without global fixed points. -/
theorem exists_character_cover_of_finitistic
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y) (hY : Cech.Finitistic Y) :
    HasFiniteCharacterCover G p Y :=
  exists_character_cover_of_finitistic_orbits hcomm hexp hfree (Cech.finitistic_orbitRel_quotient hY)

/-- A finite covering-dimension bound on the original space suffices for a finite
character cover. -/
theorem exists_character_cover_of_coveringDimLE
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y) {n : ℕ} (hY : CoveringDimLE Y n) :
    HasFiniteCharacterCover G p Y :=
  exists_character_cover_of_finitistic hcomm hexp hfree (Cech.finitistic_of_coveringDimLE hY)

/-- A finite covering-dimension bound on the orbit space suffices for a finite
character cover. -/
theorem exists_character_cover_of_coveringDimLE_orbits
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y) {n : ℕ}
    (hB : CoveringDimLE (orbitRel.Quotient G Y) n) : HasFiniteCharacterCover G p Y := by
  have hsep := orbitSpace_separation (G := G) (Y := Y)
  have := hsep.1
  have := hsep.2
  exact exists_character_cover_of_finitistic_orbits hcomm hexp hfree
    (Cech.finitistic_of_coveringDimLE hB)

end TopComb.Volovikov
