module

public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumAdditivity
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.TheoriesOver

/-!
# Additivity of the homology theory of a spectrum over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, `E` a spectrum and `K` a compact
pointed `G`-space. The homology theory `Y ↦ χ_nᴳ(K; Y)` of `E` over `𝒜` takes arbitrary wedges to
direct sums (`TopComb.HomotopySpectrum.isAdditive_homology_over`; T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 146). This contains the case of the continuous representations of a
compact Lie group.

The proof uses only that a map of a compact space `K` to `B ∧ ⋁ X_j` is homotopic to a map into the
subspace `B ∧ ⋁_F X_j` of a finite subwedge (`TopComb.PointedGSpace.HoMap.exists_retract_comp_eq`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe v u u₁ u₂ w

namespace TopComb

open PointedGSpace ComplexRep AdmissibleReps

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

/-- **Maps of a compact space to `B ∧ ⋁ X_j`**: the class of such a map is fixed by the retraction
onto a finite subwedge. -/
theorem PointedGSpace.HoMap.exists_retract_comp_eq (B : PointedGSpace.{u} G)
    (K : PointedGSpace.{u₁} G) [CompactSpace K] {J : Type*} {X : J → PointedGSpace.{u₂} G}
    {Y : PointedGSpace.{u₂} G} {i : ∀ j, X j ⟶ Y}
    (h : IsWedgeTopology (fun j ↦ (map (i j)).1) Y.pt) (R : Finset J → (Y ⟶ Y))
    (hR : ∀ F, ∀ j ∈ F, i j ≫ R F = i j) (hR' : ∀ F, ∀ j ∉ F, i j ≫ R F = constHom _ _)
    (c : HoMap K (B.smash Y)) : ∃ F : Finset J, hoRight B (of (map (R F))) ⊚ c = c := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  have happ : ∀ {F j}, j ∈ F → ∀ x, (map (R F)).1 ((map (i j)).1 x) = (map (i j)).1 x :=
    fun {F j} hj x ↦ congrArg (fun k ↦ (map k).1 x) (hR F j hj)
  have happ' : ∀ {F j}, j ∉ F → ∀ x, (map (R F)).1 ((map (i j)).1 x) = Y.pt :=
    fun {F j} hj x ↦ congrArg (fun k ↦ (map k).1 x) (hR' F j hj)
  obtain ⟨F, hF⟩ := h.exists_finite_smash (fun j ↦ (map (R {j})).1)
    (fun j x ↦ happ (Finset.mem_singleton_self j) x)
    (fun j k x hk ↦ happ' (fun h ↦ hk (Finset.mem_singleton.1 h)) x)
    (fun j ↦ (map (R {j})).2)
    (hb₀ := B.smul_pt) (hy₀ := Y.smul_pt) (f := f.1) f.1.continuous
  have hs : ∀ y, f.1 y ⤳ ((mapRight B (map (R F))).comp f).1 y := fun y ↦ by
    change f.1 y ⤳ (mapRight B (map (R F))).1 (f.1 y)
    obtain ⟨⟨b, x⟩, hbx⟩ : ∃ p : B × Y, smk p.1 p.2 = f.1 y := by
      generalize f.1 y = z
      induction z using Smash.mk_induction with
      | h b x => exact ⟨(b, x), rfl⟩
    rw [← hbx, mapRight_smk]
    rcases h.exists_eq x with rfl | ⟨j, x, rfl⟩
    · rw [(map (R F)).2]
    · by_cases hj : j ∈ F
      · rw [happ hj]
      · rw [happ' hj]
        have h1 := hF j hj y b x hbx
        rw [← hbx] at h1
        exact h1.trans (specializes_of_eq (Smash.mk_right b).symm)
  exact ⟨F, (Quotient.sound (PointedEquivariantHomotopic.of_specializes hs)).symm⟩

namespace StableBifunctor

variable (F : StableBifunctor.{v, u₁, u₂, w} G)

/-- The property of a stable bifunctor `F` that for each compact space `K` each element of
`F(K; ⋁ X_j)` is fixed by the retraction onto a finite subwedge. -/
def IsFinitelySupported : Prop :=
  ∀ (K : PointedGSpace.{u₁} G) [CompactSpace K] {J : Type u₂} {X : J → PointedGSpace.{u₂} G}
    {Y : PointedGSpace.{u₂} G} {i : ∀ j, X j ⟶ Y}, IsWedgeTopology
    (fun j ↦ (PointedGSpace.map (i j)).1) Y.pt → ∀ R : Finset J → (Y ⟶ Y),
      (∀ F, ∀ j ∈ F, i j ≫ R F = i j) → (∀ F, ∀ j ∉ F, i j ≫ R F = constHom _ _) →
        ∀ z : F.obj K Y, ∃ S : Finset J,
          F.map (HoMap.id K) (of (PointedGSpace.map (R S))) z = z

variable {F}

theorem IsFinitelySupported.exists_gradedMap_eq (hF : F.IsFinitelySupported)
    (K : PointedGSpace.{u₁} G) [CompactSpace K] {J : Type u₂} (X : J → PointedGSpace.{u₂} G)
    (n : ℤ) (z : F.Graded K (wedge X) n) : ∃ S : Finset J,
      F.gradedMap (HoMap.id K) (of (PointedGSpace.map (finiteRetract X S))) n z = z :=
  match n with
  | .ofNat 0 => hF K isWedgeTopology_wedge (finiteRetract X)
      (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_mem)
      (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_notMem) z
  | .ofNat (n + 1) => by
    have : CompactSpace (susp (TrivialRep G (n + 1)) K) :=
      compactSpace_repSuspension (TrivialRep G (n + 1)) K.smul_pt
    obtain ⟨S, hS⟩ := hF (susp (TrivialRep G (n + 1)) K) isWedgeTopology_wedge
      (finiteRetract X) (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_mem)
      (fun _ _ ↦ wedgeIncl_comp_finiteRetract_of_notMem) z
    exact ⟨S, (congrArg (fun α ↦ F.map α _ z) hoRight_id).trans hS⟩
  | .negSucc n => by
    let S := suspension (G := G) (TrivialRep G (n + 1))
    refine hF (i := fun j ↦ S.map (wedgeIncl X j)) K
      (isWedgeTopology_suspension isWedgeTopology_wedge (TrivialRep G (n + 1)))
      (fun F ↦ S.map (finiteRetract X F)) (fun F j hj ↦ ?_) (fun F j hj ↦ ?_) z
    · rw [← S.map_comp, wedgeIncl_comp_finiteRetract_of_mem hj]
    · rw [← S.map_comp, wedgeIncl_comp_finiteRetract_of_notMem hj]
      refine hom_ext_apply fun y ↦ ?_
      induction y using Smash.mk_induction with
      | h s x => exact Smash.mk_right s

/-- **Additivity**: for a finitely supported stable bifunctor and a compact pointed `G`-space `K`
the homology theory `Y ↦ F_n(K; Y)` takes arbitrary wedges to direct sums. -/
theorem IsFinitelySupported.isAdditive_homology (hF : F.IsFinitelySupported)
    (C : ObjectProperty (PointedGSpace.{u₂} G)) (K : PointedGSpace.{u₁} G) [CompactSpace K] :
    (F.homology C K).IsAdditive := by
  have h1 : (F.homology ⊤ K).IsAdditive :=
    UnstableHomologyTheory.isAdditive_of_finiteRetract _ (fun _ _ ↦ trivial)
      (fun _ _ _ ↦ trivial) fun n J X _ z ↦ hF.exists_gradedMap_eq K (fun j ↦ (X j).obj) n z
  exact fun n J X _ ↦ h1 n J (fun j ↦ ⟨(X j).obj, trivial⟩) trivial

end StableBifunctor

namespace HomotopySpectrum

variable (E : HomotopySpectrum.{v, u} G) (𝒜 : AdmissibleReps G)

theorem isFinitelySupported_bifunctorOver :
    (E.bifunctorOver 𝒜 : StableBifunctor.{v, u₁, u₂, _} G).IsFinitelySupported := by
  intro K _ J X Y i h R hR hR' (z : E.ClassesOver 𝒜 K Y)
  induction z using repOver_induction with | _ V hV c
  have hK : CompactSpace (susp V K) := compactSpace_repSuspension V K.smul_pt
  obtain ⟨S, hS⟩ := exists_retract_comp_eq (E.space V) (susp V K) h R hR hR' c
  refine ⟨S, (mapHomOver_repOver _ _ hV c).trans (congrArg (repOver hV) ?_)⟩
  rw [hoRight_id, comp_id, hS]

/-- **The homology theory of a spectrum over a class of representations is additive** (T. tom Dieck,
*Transformation Groups*, p. 146): for a compact pointed `G`-space `K` the theory `Y ↦ χ_nᴳ(K; Y)`
takes arbitrary wedges of pointed `G`-spaces to direct sums. -/
theorem isAdditive_homology_over (C : ObjectProperty (PointedGSpace.{u₂} G))
    (K : PointedGSpace.{u₁} G) [CompactSpace K] :
    ((E.bifunctorOver 𝒜).homology C K).IsAdditive :=
  (E.isFinitelySupported_bifunctorOver 𝒜).isAdditive_homology C K

end HomotopySpectrum

end TopComb
