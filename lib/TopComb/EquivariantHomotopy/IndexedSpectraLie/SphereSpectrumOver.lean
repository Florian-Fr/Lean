module

public import TopComb.EquivariantHomotopy.AdmissibleStable.GradedGroups
public import TopComb.EquivariantHomotopy.IndexedSpectra.SphereSpectrum
public import TopComb.EquivariantHomotopy.IndexedSpectraLie.TheoriesOver

/-!
# The spectrum of spheres over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the continuous
representations of a compact Lie group. The spheres `S^V`, `V ∈ 𝒜`, form a spectrum indexed by `𝒜`
(`TopComb.sphereSpectrumOver`; T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 141). Its
groups `χ_nᴳ(X; Y)` are the stable homotopy groups `ω_nᴳ(X; Y)` over the class `𝒜`
(`TopComb.sphereOverEquiv`, `TopComb.sphereGradedOverEquiv`). The isomorphisms are compatible with
the maps induced by maps of `X` and `Y`, with the suspension homomorphisms `σ_A` and with the
suspension isomorphisms (6.5) and (6.6). They form an isomorphism of homology theories
(`TopComb.sphereHomologyOver`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe v u u₁ u₂

namespace TopComb

open ComplexRep AdmissibleReps PointedGSpace HomotopySpectrum StableClassesOver

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

/-- **The spectrum of spheres over a class of representations** (T. tom Dieck, *Transformation
Groups*, p. 141): the spaces are `E(V) = S^V`, `V ∈ 𝒜`. -/
abbrev sphereSpectrumOver (𝒜 : AdmissibleReps G) : IndexedSpectrumOver.{v, 0} 𝒜 :=
  (sphereSpectrum G).over 𝒜

/-! ### The groups `χ₀ᴳ(X; Y)` -/

section Comparison

variable {𝒜 : AdmissibleReps G} {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}
  {V : ComplexRep G}

variable (X Y) in
/-- The direct system `[S^V ∧ X, S^V ∧ Y]⁰_G` of the spectrum of spheres is the system of the stable
homotopy groups. -/
def sphereSystemHom : AdditiveSystem.Hom (((sphereHomotopySpectrum G).smash Y).system X)
    (stableMapSystem X.smul_pt Y.smul_pt) where
  app V (c : HoMap (susp V X) (susp V Y)) := c
  app_map {_ V _} e (c : HoMap (susp V X) (susp V Y)) :=
    (str_comp_stabHo (E := sphereHomotopySpectrum G) e c).trans (sphere_bond_eq e c)
  app_add _ _ _ := rfl

variable (𝒜 X Y) in
/-- The group of the spectrum of all spheres over the class `𝒜` is the stable homotopy group
`ω₀ᴳ(X; Y)` over `𝒜`. -/
def sphereClassesOverEquiv : (sphereHomotopySpectrum G).ClassesOver 𝒜 X Y ≃+
    StableClassesOver 𝒜 X.smul_pt Y.smul_pt :=
  AddEquiv.ofBijective ((sphereSystemHom X Y).lim 𝒜)
    ((sphereSystemHom X Y).bijective_lim fun _ _ ↦ Function.bijective_id)

@[simp]
theorem sphereClassesOverEquiv_repOver (hV : V ∈ 𝒜) (c : HoMap (susp V X) (susp V Y)) :
    sphereClassesOverEquiv 𝒜 X Y (repOver (E := sphereHomotopySpectrum G) hV c) =
      stableClassOver hV c :=
  AdditiveSystem.Hom.lim_clsOver (sphereSystemHom X Y) hV c

/-- The comparison is natural. -/
theorem sphereClassesOverEquiv_mapHomOver (α : PointedEquivariantMap G X' X X'.pt X.pt)
    (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt) (z) :
    sphereClassesOverEquiv 𝒜 X' Y' (mapHomOver (of α) (of β) z) =
      StableClassesOver.mapHom α β (sphereClassesOverEquiv 𝒜 X Y z) := by
  induction z using repOver_induction with | _ V hV c
  refine (congrArg (sphereClassesOverEquiv 𝒜 X' Y') (mapHomOver_repOver _ _ hV c)).trans
    ((sphereClassesOverEquiv_repOver hV _).trans ?_)
  refine Eq.trans ?_ (congrArg (StableClassesOver.mapHom α β)
    (sphereClassesOverEquiv_repOver hV c)).symm
  refine Eq.trans ?_ (mapHom_stableClassOver α β hV c).symm
  induction c using Quotient.inductionOn with
  | h f => rfl

/-- The suspension maps `σ_A` of the spectrum of spheres on representatives. -/
theorem sphere_suspendRep (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] (c : HoMap (susp V X) (susp V Y)) :
    HomotopySpectrum.suspendRep (E := sphereHomotopySpectrum G) A c =
      TopComb.suspendRep (V := V) (hx₀ := X.smul_pt) (hy₀ := Y.smul_pt) A c := by
  induction c using Quotient.inductionOn with
  | h f =>
    have ht : ∀ (Z : PointedGSpace.{u₂} G) (w : susp A (susp V Z)),
        (twistMap Z.smul_pt A V).1 w = (exchange (repSphere G A) (repSphere G V) Z).1 w :=
      fun Z w ↦ congrArg (fun r : PointedEquivariantMap G (susp A (susp V Z)) _ _ _ ↦ r.1 w)
        (hom_ext₂ (S := repSphere G A) (A := repSphere G V) (B := Z) (T := susp V (susp A Z))
          (f₀ := twistMap Z.smul_pt A V)
          (f₁ := exchange (repSphere G A) (repSphere G V) Z)
          fun a v x ↦ twistMap_mk Z.smul_pt a v x)
    refine of_eq_of₂ (f₀ := (exchange (repSphere G A) (repSphere G V) Y).comp
      ((mapRight (repSphere G A) f).comp (exchange (repSphere G V) (repSphere G A) X)))
      (f₁ := suspendMap A f) fun v a x ↦ ?_
    refine Eq.trans ?_ (congrArg (suspendMap A f).1 (twistMap_mk X.smul_pt a v x))
    exact ((suspendMap_twistMap f a _).trans (ht Y _)).symm

/-- The comparison commutes with the suspension homomorphisms `σ_A`. -/
theorem sphereClassesOverEquiv_suspendOver (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] (z) :
    sphereClassesOverEquiv 𝒜 (susp A X) (susp A Y) (suspendOver A z) =
      suspendHom A (sphereClassesOverEquiv 𝒜 X Y z) := by
  induction z using repOver_induction with | _ V hV c
  refine (congrArg (sphereClassesOverEquiv 𝒜 (susp A X) (susp A Y))
    (suspendOver_repOver A hV c)).trans ((sphereClassesOverEquiv_repOver hV _).trans ?_)
  refine Eq.trans ?_ (congrArg (suspendHom A) (sphereClassesOverEquiv_repOver hV c)).symm
  exact (congrArg (stableClassOver hV) (sphere_suspendRep A c)).trans
    (suspendHom_stableClassOver A hV c).symm

/-! ### The graded groups -/

variable (𝒜 X Y) in
/-- The graded groups of the spectrum of all spheres over the class `𝒜` are the stable homotopy
groups `ω_nᴳ(X; Y)` over `𝒜`. -/
def sphereGradedClassesOverEquiv : ∀ n : ℤ,
    ((sphereHomotopySpectrum G).bifunctorOver 𝒜).Graded X Y n ≃+
      GradedStableClassesOver 𝒜 X.smul_pt Y.smul_pt n
  | .ofNat 0 => sphereClassesOverEquiv 𝒜 X Y
  | .ofNat (n + 1) => sphereClassesOverEquiv 𝒜 (susp (TrivialRep G (n + 1)) X) Y
  | .negSucc n => sphereClassesOverEquiv 𝒜 X (susp (TrivialRep G (n + 1)) Y)

theorem sphereGradedClassesOverEquiv_gradedMap (α : PointedEquivariantMap G X' X X'.pt X.pt)
    (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt) (n : ℤ) (z) :
    sphereGradedClassesOverEquiv 𝒜 X' Y' n
        (((sphereHomotopySpectrum G).bifunctorOver 𝒜).gradedMap (of α) (of β) n z) =
      GradedStableClassesOver.mapHom α β n (sphereGradedClassesOverEquiv 𝒜 X Y n z) :=
  match n with
  | .ofNat 0 => sphereClassesOverEquiv_mapHomOver α β z
  | .ofNat (n + 1) =>
    sphereClassesOverEquiv_mapHomOver (mapRight (repSphere G (TrivialRep G (n + 1))) α) β z
  | .negSucc n =>
    sphereClassesOverEquiv_mapHomOver α (mapRight (repSphere G (TrivialRep G (n + 1))) β) z

theorem sphereGradedClassesOverEquiv_suspendRight (n : ℤ) (z) :
    sphereGradedClassesOverEquiv 𝒜 X (susp (TrivialRep G 1) Y) (n + 1)
        (((sphereHomotopySpectrum G).bifunctorOver 𝒜).suspendRight X Y n z) =
      GradedStableClassesOver.suspendRight 𝒜 X.smul_pt Y.smul_pt n
        (sphereGradedClassesOverEquiv 𝒜 X Y n z) :=
  match n with
  | .ofNat 0 => sphereClassesOverEquiv_suspendOver (TrivialRep G 1) z
  | .ofNat (n + 1) => (sphereClassesOverEquiv_mapHomOver
      (sumInv (trivialSum' G (n + 1)) (fun _ _ ↦ rfl) X) (.id G _) _).trans
        (congrArg (StableClassesOver.mapHom _ _)
          (sphereClassesOverEquiv_suspendOver (TrivialRep G 1) z))
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => sphereClassesOverEquiv_mapHomOver (.id G _)
      (sumInv (trivialSum G (n + 1) 1) (fun _ _ ↦ rfl) Y) z

theorem sphereGradedClassesOverEquiv_suspendLeft (n : ℤ) (z) :
    sphereGradedClassesOverEquiv 𝒜 (susp (TrivialRep G 1) X) Y n
        (((sphereHomotopySpectrum G).bifunctorOver 𝒜).suspendLeft X Y n z) =
      GradedStableClassesOver.suspendLeft 𝒜 X.smul_pt Y.smul_pt n
        (sphereGradedClassesOverEquiv 𝒜 X Y (n + 1) z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => sphereClassesOverEquiv_mapHomOver
      (sumMap (trivialSum G (n + 1) 1) (fun _ _ ↦ rfl) X) (.id G _) z
  | .negSucc 0 => sphereClassesOverEquiv_suspendOver (TrivialRep G 1) z
  | .negSucc (n + 1) => (sphereClassesOverEquiv_mapHomOver (.id G _)
      (sumMap (trivialSum' G (n + 1)) (fun _ _ ↦ rfl) Y) _).trans
        (congrArg (StableClassesOver.mapHom _ _)
          (sphereClassesOverEquiv_suspendOver (TrivialRep G 1) z))

/-! ### The spectrum of the spheres `S^V`, `V ∈ 𝒜` -/

variable (𝒜 X Y) in
/-- **The groups of the spectrum of spheres**: the group `χ₀ᴳ(X; Y)` of the spectrum of the spheres
`S^V`, `V ∈ 𝒜`, is the stable homotopy group `ω₀ᴳ(X; Y)` over `𝒜`. -/
def sphereOverEquiv :
    (sphereSpectrumOver 𝒜).Classes X Y ≃+ StableClassesOver 𝒜 X.smul_pt Y.smul_pt :=
  ((sphereSpectrum G).overEquiv 𝒜 X Y).symm.trans (sphereClassesOverEquiv 𝒜 X Y)

@[simp]
theorem sphereOverEquiv_rep (hV : V ∈ 𝒜) (c : HoMap (susp V X) (susp V Y)) :
    sphereOverEquiv 𝒜 X Y ((sphereSpectrumOver 𝒜).rep hV c) = stableClassOver hV c := by
  refine Eq.trans (congrArg (sphereClassesOverEquiv 𝒜 X Y) ?_) (sphereClassesOverEquiv_repOver hV c)
  exact (AddEquiv.symm_apply_eq _).2 ((sphereSpectrum G).overEquiv_repOver hV c).symm

variable (𝒜 X Y) in
/-- The isomorphism of the graded groups of the spectrum of all spheres over `𝒜` with those of the
spectrum of the spheres `S^V`, `V ∈ 𝒜`. -/
def sphereRestrictEquiv (n : ℤ) : ((sphereHomotopySpectrum G).bifunctorOver 𝒜).Graded X Y n ≃+
    (sphereSpectrumOver 𝒜).bifunctor.Graded X Y n :=
  AddEquiv.ofBijective (((sphereSpectrum G).overBifunctor 𝒜).graded X Y n)
    (((sphereSpectrum G).overBifunctor 𝒜).bijective_graded
      ((sphereSpectrum G).bijective_overBifunctor 𝒜) n)

variable (𝒜 X Y) in
/-- **The graded groups of the spectrum of spheres**: `χ_nᴳ(X; Y) ≅ ω_nᴳ(X; Y)`, for the spectrum of
the spheres `S^V`, `V ∈ 𝒜`, and the stable homotopy groups over `𝒜`. -/
def sphereGradedOverEquiv (n : ℤ) : (sphereSpectrumOver 𝒜).bifunctor.Graded X Y n ≃+
    GradedStableClassesOver 𝒜 X.smul_pt Y.smul_pt n :=
  (sphereRestrictEquiv 𝒜 X Y n).symm.trans (sphereGradedClassesOverEquiv 𝒜 X Y n)

theorem sphereGradedOverEquiv_sphereRestrictEquiv (n : ℤ) (z) :
    sphereGradedOverEquiv 𝒜 X Y n (sphereRestrictEquiv 𝒜 X Y n z) =
      sphereGradedClassesOverEquiv 𝒜 X Y n z :=
  congrArg (sphereGradedClassesOverEquiv 𝒜 X Y n) (AddEquiv.symm_apply_apply _ z)

/-- The comparison is natural. -/
theorem sphereGradedOverEquiv_gradedMap (α : PointedEquivariantMap G X' X X'.pt X.pt)
    (β : PointedEquivariantMap G Y Y' Y.pt Y'.pt) (n : ℤ) (z) :
    sphereGradedOverEquiv 𝒜 X' Y' n
        ((sphereSpectrumOver 𝒜).bifunctor.gradedMap (of α) (of β) n z) =
      GradedStableClassesOver.mapHom α β n (sphereGradedOverEquiv 𝒜 X Y n z) := by
  obtain ⟨z, rfl⟩ := (sphereRestrictEquiv 𝒜 X Y n).surjective z
  rw [sphereGradedOverEquiv_sphereRestrictEquiv, ← sphereGradedClassesOverEquiv_gradedMap,
    ← sphereGradedOverEquiv_sphereRestrictEquiv]
  exact congrArg _ (((sphereSpectrum G).overBifunctor 𝒜).graded_gradedMap _ _ n z).symm

/-- The comparison commutes with the suspension isomorphisms (6.5). -/
theorem sphereGradedOverEquiv_suspendRight (n : ℤ) (z) :
    sphereGradedOverEquiv 𝒜 X (susp (TrivialRep G 1) Y) (n + 1)
        ((sphereSpectrumOver 𝒜).bifunctor.suspendRight X Y n z) =
      GradedStableClassesOver.suspendRight 𝒜 X.smul_pt Y.smul_pt n
        (sphereGradedOverEquiv 𝒜 X Y n z) := by
  obtain ⟨z, rfl⟩ := (sphereRestrictEquiv 𝒜 X Y n).surjective z
  rw [sphereGradedOverEquiv_sphereRestrictEquiv, ← sphereGradedClassesOverEquiv_suspendRight,
    ← sphereGradedOverEquiv_sphereRestrictEquiv]
  exact congrArg _ (((sphereSpectrum G).overBifunctor 𝒜).graded_suspendRight n z).symm

/-- The comparison commutes with the suspension isomorphisms (6.6). -/
theorem sphereGradedOverEquiv_suspendLeft (n : ℤ) (z) :
    sphereGradedOverEquiv 𝒜 (susp (TrivialRep G 1) X) Y n
        ((sphereSpectrumOver 𝒜).bifunctor.suspendLeft X Y n z) =
      GradedStableClassesOver.suspendLeft 𝒜 X.smul_pt Y.smul_pt n
        (sphereGradedOverEquiv 𝒜 X Y (n + 1) z) := by
  obtain ⟨z, rfl⟩ := (sphereRestrictEquiv 𝒜 X Y (n + 1)).surjective z
  rw [sphereGradedOverEquiv_sphereRestrictEquiv, ← sphereGradedClassesOverEquiv_suspendLeft,
    ← sphereGradedOverEquiv_sphereRestrictEquiv]
  exact congrArg _ (((sphereSpectrum G).overBifunctor 𝒜).graded_suspendLeft n z).symm

/-- **The homology theory of the spectrum of spheres** over `𝒜` and stable homotopy over `𝒜`: the
isomorphisms `χ_nᴳ(A; Y) ≅ ω_nᴳ(A; Y)` form a transformation of homology theories. -/
def sphereHomologyOver (𝒜 : AdmissibleReps G) (C : ObjectProperty (PointedGSpace.{u} G))
    (A : PointedGSpace.{u} G) : UnstableHomologyTheory.Transformation
      ((sphereSpectrumOver 𝒜).bifunctor.homology C A) (stableHomologyOver 𝒜 C A) where
  t n Y := (sphereGradedOverEquiv 𝒜 A Y.obj n).toAddMonoidHom
  naturality n _ _ f z := sphereGradedOverEquiv_gradedMap (.id G A.pt) (PointedGSpace.map f.hom) n z
  σ_comm n _ _ z := sphereGradedOverEquiv_suspendRight n z

theorem bijective_sphereHomologyOver (C : ObjectProperty (PointedGSpace.{u} G))
    (A : PointedGSpace.{u} G) (n : ℤ) (Y : C.FullSubcategory) :
    Function.Bijective ((sphereHomologyOver 𝒜 C A).t n Y) :=
  (sphereGradedOverEquiv 𝒜 A Y.obj n).bijective

end Comparison

end TopComb
