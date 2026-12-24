module

public import TopComb.AdditiveInvariant.Over.FiberOrbit
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris

/-!
# Additivity of `χ(Z(f, α)/Aut(α))`

T. tom Dieck, *Transformation Groups*, IV(1.15)(ii): for a pushout along a `G`-cofibration the
Euler characteristics of the spaces `Z(f, α)/Aut(α)` add up.

* `TopComb.FiberOrbit.eulerChar_isPushout`: for a pushout `P` of a `G`-cofibration `k : Z₀ → Z₁`
  and `l : Z₀ → Z₂`, and a `G`-map `f : P → X`, `χ(P(f, α)/Aut(α)) + χ(Z₀(f₀, α)/Aut(α)) =
  χ(Z₁(f₁, α)/Aut(α)) + χ(Z₂(f₂, α)/Aut(α))`, whenever the four spaces have finite CW type.

The proof replaces `P` by the double mapping cylinder and applies additivity for the open cover by
its two parts.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction TauCeti

namespace TopComb

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

namespace FiberOrbit

variable {α : OrbitComponent G X} {Z W : GSpaceCat.{u} G} {f : Z ⟶ X} {g : W ⟶ X}

/-- Equal maps to `X` have homeomorphic, hence homotopy equivalent, orbit spaces. -/
theorem nonempty_homotopyEquiv_of_eq (α : OrbitComponent G X) {σ : Z ⟶ W}
    (hσ : GSpaceCat.IsGHomotopyEquiv σ) (h : σ ≫ g = f) :
    Nonempty (ContinuousMap.HomotopyEquiv (FiberOrbit α f) (FiberOrbit α g)) :=
  nonempty_homotopyEquiv α hσ (h ▸ GSpaceCat.gHomotopic_refl _)

/-- The Euler characteristics agree for a `G`-homotopy equivalence `σ` with `g σ ≃_G f`
(tom Dieck IV(1.15)(i)). -/
theorem eulerChar_eq_of_isGHomotopyEquiv (α : OrbitComponent G X) {σ : Z ⟶ W}
    (hσ : GSpaceCat.IsGHomotopyEquiv σ) (h : GSpaceCat.GHomotopic (σ ≫ g) f)
    [FiniteCWType (FiberOrbit α f)] [FiniteCWType (FiberOrbit α g)] :
    eulerChar (FiberOrbit α f) = eulerChar (FiberOrbit α g) :=
  (nonempty_homotopyEquiv α hσ h).some.eulerChar_eq

/-- **Additivity** (tom Dieck IV(1.15)(ii)): the Euler characteristics of the spaces
`Z(f, α)/Aut(α)` for a pushout along a `G`-cofibration. -/
theorem eulerChar_isPushout [LocallyCompactSpace G] (α : OrbitComponent G X)
    {Z₀ Z₁ Z₂ P : GSpaceCat.{u} G} {k : Z₀ ⟶ Z₁} {l : Z₀ ⟶ Z₂} {j₁ : Z₁ ⟶ P} {j₂ : Z₂ ⟶ P}
    (hk : GSpaceCat.IsGCofibration k) (hP : IsPushout k l j₁ j₂) (f : P ⟶ X)
    [FiniteCWType (FiberOrbit α f)] [FiniteCWType (FiberOrbit α (k ≫ j₁ ≫ f))]
    [FiniteCWType (FiberOrbit α (j₁ ≫ f))] [FiniteCWType (FiberOrbit α (j₂ ≫ f))] :
    eulerChar (FiberOrbit α f) + eulerChar (FiberOrbit α (k ≫ j₁ ≫ f)) =
      eulerChar (FiberOrbit α (j₁ ≫ f)) + eulerChar (FiberOrbit α (j₂ ≫ f)) := by
  obtain ⟨q, hq, hq₁, hq₂, hq₀⟩ := GSpaceCat.exists_isGHomotopyEquiv_doubleCylinder hk hP
  let M := GSpaceCat.doubleCylinder k l
  let h : M ⟶ X := q ≫ f
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_eq (f := h) (g := f) α hq rfl
  -- the two open parts of the double mapping cylinder
  let part : Set ℝ → Set (FiberOrbit α h) := fun S ↦
    {p | ∃ w : α.fiber h, GSpaceCat.cylLevel k l w ∈ S ∧ mk w = p}
  have hmem : ∀ (S : Set ℝ) (w : α.fiber h), mk w ∈ part S ↔ GSpaceCat.cylLevel k l w ∈ S := by
    intro S w
    refine ⟨?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
    rintro ⟨w', hw', h1⟩
    obtain ⟨n, -, hn⟩ := mk_eq_mk_iff.1 h1
    have h2 := GSpaceCat.cylLevel_smul k l n (w : M)
    change GSpaceCat.cylLevel k l (n • (w : M)) = _ at h2
    rw [hn] at h2
    rwa [← h2]
  have hU : ∀ S : Set ℝ, IsOpen S → ∃ E : FiberOrbit α (GSpaceCat.subIncl
      (GSpaceCat.cylPart k l S) ≫ h) ≃ₜ part S, IsOpen (part S) := by
    intro S hS
    have h1 : IsOpenEmbedding (GSpaceCat.subIncl (GSpaceCat.cylPart k l S)).toFun :=
      (hS.preimage (GSpaceCat.continuous_cylLevel k l)).isOpenEmbedding_subtypeVal
    obtain ⟨σ, hσ, hr⟩ := exists_isOpenEmbedding (g := h) α h1 rfl
    have h2 : range σ = part S := by
      rw [hr]
      ext p
      refine exists_congr fun w ↦ and_congr_left fun _ ↦ ?_
      exact ⟨by rintro ⟨m, hm⟩; rw [← hm]; exact m.2, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
    exact ⟨hσ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h2), h2 ▸ hσ.isOpen_range⟩
  obtain ⟨E₁, hU₁⟩ := hU _ (isOpen_Iio (a := (2 / 3 : ℝ)))
  obtain ⟨E₂, hU₂⟩ := hU _ (isOpen_Ioi (a := (1 / 3 : ℝ)))
  obtain ⟨σ₀, hσ₀, hr₀⟩ := exists_isOpenEmbedding (g := h) α
    (GSpaceCat.isOpenEmbedding_cylMiddle k l) rfl
  have h₀ : range σ₀ = part (Iio (2 / 3)) ∩ part (Ioi (1 / 3)) := by
    rw [hr₀]
    ext p
    obtain ⟨w, rfl⟩ := mk_surjective p
    rw [mem_inter_iff, hmem, hmem, ← mem_inter_iff, ← hmem]
    refine exists_congr fun w ↦ and_congr_left fun _ ↦ ?_
    rw [GSpaceCat.range_cylMiddle]
    rfl
  let E₀ := hσ₀.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h₀)
  have hcov : part (Iio (2 / 3)) ∪ part (Ioi (1 / 3)) = univ := by
    refine eq_univ_of_forall fun p ↦ ?_
    obtain ⟨w, rfl⟩ := mk_surjective p
    rw [mem_union, hmem, hmem, mem_Iio, mem_Ioi]
    rcases lt_or_ge (GSpaceCat.cylLevel k l w) (2 / 3) with h1 | h1
    · exact .inl h1
    · exact .inr (by linarith)
  -- the parts are equivalent to the given spaces
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_of_eq (f := j₁ ≫ f) α
    (GSpaceCat.isGHomotopyEquiv_cylLower k l)
    (g := GSpaceCat.subIncl (GSpaceCat.cylPart k l (Iio (2 / 3))) ≫ h)
    (GSpaceCat.hom_ext_apply fun z ↦ congrArg f.toFun (hq₁ z))
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_of_eq (f := j₂ ≫ f) α
    (GSpaceCat.isGHomotopyEquiv_cylUpper k l)
    (g := GSpaceCat.subIncl (GSpaceCat.cylPart k l (Ioi (1 / 3))) ≫ h)
    (GSpaceCat.hom_ext_apply fun z ↦ congrArg f.toFun (hq₂ z))
  obtain ⟨e₀⟩ := nonempty_homotopyEquiv_of_eq (f := k ≫ j₁ ≫ f) α
    (GSpaceCat.isGHomotopyEquiv_middleSection (Z₀ := Z₀)) (g := GSpaceCat.cylMiddle k l ≫ h)
    (GSpaceCat.hom_ext_apply fun z ↦ congrArg f.toFun (hq₀ _ z))
  have := e.finiteCWType
  let E₁' := (E₁.symm.toHomotopyEquiv).trans e₁.symm
  let E₂' := (E₂.symm.toHomotopyEquiv).trans e₂.symm
  let E₀' := (E₀.symm.toHomotopyEquiv).trans e₀.symm
  have := E₁'.finiteCWType
  have := E₂'.finiteCWType
  have := E₀'.finiteCWType
  have key := eulerChar_add_eulerChar_inter_of_union_eq_univ hU₁ hU₂ hcov
  rwa [e.eulerChar_eq, E₁'.eulerChar_eq, E₂'.eulerChar_eq, E₀'.eulerChar_eq] at key

end FiberOrbit

end TopComb
