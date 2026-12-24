module

public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyTheory
public import TopComb.EquivariantHomotopy.StableTheories.WedgeSupport

/-!
# Stable equivariant homotopy is additive

Let `G` be a finite group and `K` a compact pointed `G`-space. The stable homology theory
`ω_aᴳ(K; X)`, `a ∈ R(G) × ℤ`, takes arbitrary wedges of pointed `G`-spaces `X_j` to direct sums
(`TopComb.isAdditive_stableHomotopyTheory`), so it is an additive theory in the sense of
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 146. The case `K = S⁰` is stable
equivariant homotopy (`TopComb.stableHomotopy`).

The proof uses that a map from the compact space `S^M ∧ S^U ∧ K` to `S^M ∧ S^V ∧ ⋁ X_j` is
homotopic to a map into the subspace of a finite subwedge.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint CategoryTheory TauCeti

universe u

namespace TopComb

open PointedGSpace DegreePair

section Compact

variable {G : Type*} [Group G]

/-- Suspensions of compact spaces are compact. -/
theorem compactSpace_repSuspension (V : Type*) [NormedAddCommGroup V]
    [DistribMulAction G V] {X : Type*} [TopologicalSpace X] [MulAction G X]
    {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) [CompactSpace X] :
    CompactSpace (RepSuspension G V hx₀) := by
  have h1 : Function.Surjective (Collapse.mk (wedgeSubMulAction
      (onePoint_smul_infty (G := G) (X := V)) hx₀)) := fun z ↦ by
    rcases Collapse.mk_or_pt z with ⟨p, rfl⟩ | rfl
    · exact ⟨p, rfl⟩
    · exact ⟨(∞, x₀), Smash.mk_right _⟩
  exact h1.compactSpace Collapse.continuous_mk

end Compact

variable {G : Type u} [Group G]

/-- **Finite support in wedges**: each element of `ω₀ᴳ(S^U ∧ K; S^V ∧ ⋁ X_j)` for a compact space
`K` is fixed by the retraction onto a finite subwedge. -/
theorem exists_finiteRetract_eq (K : PointedGSpace.{u} G) [CompactSpace K] {J : Type u}
    (X : J → PointedGSpace.{u} G) (P : DegreePair G) (z : Classes K (wedge X) P) :
    ∃ F : Finset J, classesMap P (finiteRetract X F) z = z := by
  classical
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  have hK := compactSpace_repSuspension P.1.Space K.smul_pt
  have hK' := compactSpace_repSuspension M.Space (suspBase P.1.Space K.smul_pt)
  -- The endomorphism of `S^M ∧ S^V ∧ Y` which is induced by a map of `Y`.
  let T : ∀ {Y Z : PointedGSpace.{u} G} (g : Y ⟶ Z), (suspension M.Space).obj
      ((suspension P.2.Space).obj Y) ⟶ (suspension M.Space).obj ((suspension P.2.Space).obj Z) :=
    fun {Y Z} g ↦ (suspension M.Space).map ((suspension P.2.Space).map g)
  have hTc : ∀ {Y Z W : PointedGSpace.{u} G} (g : Y ⟶ Z) (g' : Z ⟶ W) y,
      (map (T g')).1 ((map (T g)).1 y) = (map (T (g ≫ g'))).1 y := fun {Y Z W} g g' y ↦ by
    induction y using smash₂_induction with
    | h m v x => rfl
  have hT₀ : ∀ {Y Z : PointedGSpace.{u} G} y, (map (T (constHom Y Z))).1 y = Smash.base := by
    intro Y Z y
    induction y using smash₂_induction with
    | h m v x =>
      exact (congrArg (Smash.mk m) (Smash.mk_right v)).trans (Smash.mk_right m)
  have hw := isWedgeTopology_suspension (isWedgeTopology_suspension
    (isWedgeTopology_wedge (X := X)) P.2.Space) M.Space
  obtain ⟨F, hF⟩ := hw.exists_finite (fun j ↦ (map (T (finiteRetract X {j}))).1)
    (fun j x ↦ (hTc _ _ x).trans (by
      rw [wedgeIncl_comp_finiteRetract_of_mem (Finset.mem_singleton_self j)]))
    (fun j k x hk ↦ (hTc _ _ x).trans (by
      rw [wedgeIncl_comp_finiteRetract_of_notMem fun h ↦ hk (Finset.mem_singleton.1 h)]
      exact hT₀ x))
    (fun j ↦ (map (T (finiteRetract X {j}))).1.continuous)
    (fun j ↦ (map (T (finiteRetract X {j}))).2)
    f.1.continuous
  have hs : ∀ y, f.1 y ⤳ ((map (T (finiteRetract X F))).comp f).1 y := fun y ↦ by
    change f.1 y ⤳ (map (T (finiteRetract X F))).1 (f.1 y)
    rcases hw.exists_eq (f.1 y) with hy | ⟨j, x, hy⟩
    · rw [hy, (map (T (finiteRetract X F))).2]
      exact specializes_rfl
    · by_cases hj : j ∈ F
      · rw [← hy, hTc, wedgeIncl_comp_finiteRetract_of_mem hj]
        exact specializes_rfl
      · have h1 : (map (T (finiteRetract X F))).1 (f.1 y) = Smash.base := by
          rw [← hy, hTc, wedgeIncl_comp_finiteRetract_of_notMem hj]
          exact hT₀ x
        rw [h1]
        exact hF j hj y x hy
  refine ⟨F, (StableClasses.map_stableClass _ _ _).trans (congrArg stableClass ?_)⟩
  refine Eq.trans (congrArg PointedEquivariantHomotopyClasses.mk ?_)
    (Quotient.sound (PointedEquivariantHomotopic.of_specializes hs)).symm
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  exact congrArg (fun k ↦ (map (T (finiteRetract X F))).1 (f.1 (k.1 y)))
    (repSmashMap_id (hx₀ := suspBase P.1.Space K.smul_pt) (V := M.Space))

variable [Finite G]

/-- **Stable equivariant homotopy is an additive stable homology theory**: for a compact pointed
`G`-space `K` the theory `ω_aᴳ(K; -)`, `a ∈ R(G) × ℤ`, takes arbitrary wedges of pointed `G`-spaces
to direct sums. -/
theorem isAdditive_stableHomotopyTheory (C : ObjectProperty (PointedGSpace.{u} G))
    (K : PointedGSpace.{u} G) [CompactSpace K] : (stableHomotopyTheory C K).IsAdditive := by
  have h1 : (stableHomotopyTheory ⊤ K).IsAdditive :=
    StableHomologyTheory.isAdditive_of_finiteRetract _ (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      fun a J X _ z ↦ exists_finiteRetract_eq K (fun j ↦ (X j).obj) (pairOf a) z
  exact fun a J X _ ↦ h1 a J (fun j ↦ ⟨(X j).obj, trivial⟩) trivial

/-! ### The theory `ω_aᴳ(X)` -/

variable (G) in
/-- The pointed `G`-space `S⁰`. -/
def pointedZeroSphere : PointedGSpace.{u} G := addBasepoint PUnit.{u + 1}

instance : CompactSpace (pointedZeroSphere G) := inferInstanceAs (CompactSpace (PUnit ⊕ Unit))

/-- **Stable equivariant homotopy** `X ↦ ω_aᴳ(X) = ω_aᴳ(S⁰; X)`, `a ∈ R(G) × ℤ`, as a stable
homology theory. -/
def stableHomotopy (C : ObjectProperty (PointedGSpace.{u} G)) :
    StableHomologyTheory.{u, u, u} C (repRing ℂ G × ℤ) :=
  stableHomotopyTheory C (pointedZeroSphere G)

theorem isAdditive_stableHomotopy (C : ObjectProperty (PointedGSpace.{u} G)) :
    (stableHomotopy C).IsAdditive := isAdditive_stableHomotopyTheory C _

end TopComb
