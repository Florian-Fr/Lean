module

public import TopComb.EquivariantHomotopy.TorusRep.StableLinearity
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.LinearSphereComplex
public import TopComb.EquivariantHomotopy.TorusSpheres
public import TopComb.AdditiveInvariant.Over.OfCells

/-!
# Unit spheres with trivial action and orbits of characters

Unit spheres of representations of a torus are built from two kinds of spheres by joins: the spheres
with trivial action, and the circles on which the torus acts through a character onto the circle
group. Both are finite homotopy representations in the sense of T. tom Dieck, *Transformation
Groups*, II (10.1). Unit spheres of representations of a torus with the same dimension function are
equivariantly homeomorphic.

* `TopComb.TorusRep.finiteComplex_of_trivial`: finite complexes with trivial action;
* `TopComb.TorusRep.ordinary_repSphere_of_finite`: a unit sphere which is a finite complex is a
  homotopy representation, for compact abelian Lie groups;
* `TopComb.TorusRep.finiteComplex_trivialSphere`, `TopComb.TorusRep.finiteComplex_characterCircle`;
* `TopComb.TorusRep.exists_homeomorph_of_dim`: linear spheres with the same dimension function.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Metric Module

namespace TopComb.TorusRep

universe u v

open HomotopyRep

/-! ### Trivial actions -/

/-- A finite complex for a trivial group `P` is a finite `G`-complex for the trivial action of a
compact group `G`. -/
theorem finiteComplex_of_trivial {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (P : Type u) [Group P] [Subsingleton P] [TopologicalSpace P]
    {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [MulAction P X]
    [hP : ContinuousSMul P X] (h : ∀ (g : G) (x : X), g • x = x)
    (hX : FiniteComplex P X) : FiniteComplex G X := by
  obtain ⟨K, hK⟩ := hX
  have h' (g : P) (x : X) : g • x = x := by rw [Subsingleton.elim g 1, one_smul]
  have : ContinuousSMul G X := ⟨continuous_snd.congr fun p => (h p.1 p.2).symm⟩
  let Z : FiniteGComplex P := ⟨⟨X⟩, K, hK⟩
  let C := Z.cellData
  let D : FiniteCellData (G := G) ⟨X⟩ :=
    { ι := C.ι
      finite := C.finite
      isotropy := fun _ => ⊤
      isClosed_isotropy := fun _ => isClosed_univ
      charMap := C.charMap
      smul_charMap := fun _ _ _ _ => h _ _
      injective := fun {n i j g g' x y} hx hy he => by
        have he' : C.charMap i x = C.charMap j y := (h _ _).symm.trans (he.trans (h _ _))
        obtain ⟨h1, h2, -⟩ := C.injective (g := 1) (h := 1) hx hy (congrArg _ he')
        exact ⟨h1, h2, trivial⟩
      dim_eq := fun {n m i j g g' x y} hx hy he => by
        have he' : C.charMap i x = C.charMap j y := (h _ _).symm.trans (he.trans (h _ _))
        exact C.dim_eq (g := 1) (h := 1) hx hy (congrArg _ he')
      exists_eq := fun z => by
        obtain ⟨n, i, g, x, hx, he⟩ := C.exists_eq (show Z.space from z)
        exact ⟨n, i, 1, x, hx, (h _ _).trans ((h' _ _).symm.trans he)⟩
      boundary := fun i x hx => by
        obtain ⟨m, hm, j, g, y, hy, he⟩ := C.boundary i x hx
        exact ⟨m, hm, j, 1, y, hy, (h _ _).trans ((h' _ _).symm.trans he)⟩ }
  exact ⟨D.toComplex.complex, D.toComplex.finite⟩

/-! ### Linear spheres -/

section Linear

variable {G V : Type u} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V))

/-- The action on the vectors of an orthogonal representation. -/
abbrev vecAction : MulAction G V where
  smul g v := ρ g v
  one_smul v := by change ρ 1 v = v; rw [map_one]; rfl
  mul_smul g g' v := by change ρ (g * g') v = ρ g (ρ g' v); rw [map_mul]; rfl

theorem vecAction_isometric : letI := vecAction ρ; IsLinearIsometricAction G V :=
  let _ := vecAction ρ
  ⟨fun g r v => (ρ g).map_smul r v, fun g v => (ρ g).norm_map v⟩

theorem vecAction_add : letI := vecAction ρ; ∀ (g : G) (u v : V), g • (u + v) = g • u + g • v :=
  fun g u v => (ρ g).map_add u v

theorem dim_vecAction (H : Subgroup G) : letI := vecAction ρ
    LinearSphere.dim (vecAction_isometric ρ) (vecAction_add ρ) H = RepSphere.dim ρ H := rfl

variable [FiniteDimensional ℝ V] [TopologicalSpace G]

/-- The dimension function of the unit sphere of an orthogonal representation. -/
theorem hasDimensions_dim : HasDimensions (RepSphere ρ) (RepSphere.dim ρ) :=
  let _ := vecAction ρ
  fun H _ => (LinearSphere.spheres (vecAction_isometric ρ) (vecAction_add ρ) H).1

end Linear

section Abelian

variable {T V W : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (ρ : T →* (V ≃ₗᵢ[ℝ] V)) (τ : T →* (W ≃ₗᵢ[ℝ] W))
  [hρ : Fact (Continuous fun p : T × V => ρ p.1 p.2)]
  [hτ : Fact (Continuous fun p : T × W => τ p.1 p.2)]

/-- The unit sphere of a representation of a compact abelian Lie group is a homotopy representation
as soon as it is a finite complex. -/
theorem ordinary_repSphere_of_finite (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)
    (h : FiniteComplex T (RepSphere ρ)) : Ordinary (RepSphere ρ) (RepSphere.dim ρ) := by
  let _ := vecAction ρ
  have hl := vecAction_isometric ρ
  have ha := vecAction_add ρ
  have : ContinuousSMul T V := ⟨hρ.out⟩
  obtain ⟨K, hK⟩ := h
  obtain ⟨n, hn⟩ := exists_skeletonLT_of_finite K hK
  have hfin := finite_stabilizers (finite_range_orbitTypeOf_of_isLinearIsometricAction hT hl ha)
  exact ⟨⟨⟨inferInstance, ⟨K, n, eq_univ_of_univ_subset
      (hn.symm.subset.trans (K.skeletonLT_mono n.le_succ))⟩,
    finite_range_orbitTypeOf_sphere hT hl ha, hasDimensions_dim ρ⟩,
    fun H _ => (LinearSphere.spheres hl ha H).2⟩, fun x K _ hK => LinearSphere.strict hl ha x hK,
    fun x y => LinearSphere.intersection hl ha hfin x y⟩

variable [IsTopologicalGroup T] [ConnectedSpace T]

/-- **Linear spheres with the same dimension function.** For a torus the unit spheres of two
representations with the same dimension function are equivariantly homeomorphic. -/
theorem exists_homeomorph_of_dim
    (h : ∀ H : Subgroup T, IsClosed (H : Set T) → RepSphere.dim ρ H = RepSphere.dim τ H) :
    ∃ e : RepSphere ρ ≃ₜ RepSphere τ, ∀ (g : T) x, e (g • x) = g • e x := by
  let _ := vecAction ρ
  let _ := vecAction τ
  have : ContinuousSMul T V := ⟨hρ.out⟩
  have : ContinuousSMul T W := ⟨hτ.out⟩
  obtain ⟨e, he⟩ := LinearSphere.linear_equiv_of_fixed_homotopy (vecAction_isometric ρ)
    (vecAction_isometric τ) (vecAction_add ρ) (vecAction_add τ) fun H hH => by
      obtain ⟨a⟩ := hasDimensions_dim ρ H hH
      obtain ⟨b⟩ := hasDimensions_dim τ H hH
      rw [← h H hH] at b
      exact ⟨a.trans b.symm⟩
  exact ⟨LinearSphere.radialHomeomorph (vecAction_isometric ρ) (vecAction_isometric τ) e,
    LinearSphere.radialHomeomorph_smul _ _ e he⟩

end Abelian

/-! ### The two kinds of spheres -/

section Generators

variable (T : Type u) [Group T] [TopologicalSpace T]

/-- The trivial representation on `ℝⁿ`. -/
abbrev trivialSphereRep (n : ℕ) :
    T →* (EuclideanSpace ℝ (ULift.{u} (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin n))) := 1

instance continuous_trivialSphereRep (n : ℕ) :
    Fact (Continuous fun p : T × EuclideanSpace ℝ (ULift.{u} (Fin n)) =>
      trivialSphereRep T n p.1 p.2) := ⟨continuous_snd⟩

private theorem finiteComplex_trivialSphere_aux [CompactSpace T] (P : Type u) [Group P]
    [Subsingleton P] [TopologicalSpace P] [DiscreteTopology P] (n : ℕ) :
    FiniteComplex T (RepSphere (trivialSphereRep T n)) := by
  have h : FiniteComplex P (RepSphere (trivialSphereRep P n)) := finiteComplex_repSphere _
  let i₁ : MulAction P (RepSphere (trivialSphereRep T n)) :=
    inferInstanceAs (MulAction P (RepSphere (trivialSphereRep P n)))
  have i₂ : ContinuousSMul P (RepSphere (trivialSphereRep P n)) := inferInstance
  exact finiteComplex_of_trivial (X := RepSphere (trivialSphereRep T n)) (P := P)
    (hP := i₂) (fun _ _ => rfl) h

/-- The sphere `S^{n-1}` with trivial action is a finite complex. -/
theorem finiteComplex_trivialSphere [CompactSpace T] (n : ℕ) :
    FiniteComplex T (RepSphere (trivialSphereRep T n)) := by
  let _ : TopologicalSpace (Equiv.Perm PEmpty.{u + 1}) := ⊥
  have : DiscreteTopology (Equiv.Perm PEmpty.{u + 1}) := ⟨rfl⟩
  exact finiteComplex_trivialSphere_aux T (Equiv.Perm PEmpty.{u + 1}) n

omit [TopologicalSpace T] in
theorem dim_trivialSphereRep (n : ℕ) (H : Subgroup T) :
    RepSphere.dim (trivialSphereRep T n) H = n := by
  have h : RepSphere.fixedSpace (trivialSphereRep T n) H = ⊤ := top_unique fun _ _ _ _ => rfl
  rw [RepSphere.dim, h, finrank_top, finrank_euclideanSpace, Fintype.card_ulift, Fintype.card_fin]

end Generators

section Circle

variable {T : Type u} [CommGroup T] [TopologicalSpace T]

/-- The one-dimensional complex representation of a character. -/
abbrev characterCircle (c : T →ₜ* Circle) : T →* (CharSpace.{u} 1 ≃ₗᵢ[ℝ] CharSpace.{u} 1) :=
  charRep fun _ : Fin 1 => c

/-- The circle with the action through a character onto the circle group is one orbit, hence a
finite complex. -/
theorem finiteComplex_characterCircle [CompactSpace T] {c : T →ₜ* Circle}
    (hc : Function.Surjective c) : FiniteComplex T (RepSphere (characterCircle c)) := by
  have hn (v : CharSpace.{u} 1) : ‖v‖ = ‖v ⟨0⟩‖ := by
    rw [PiLp.norm_eq_of_L2, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
    rfl
  let p : RepSphere (characterCircle c) := ⟨WithLp.toLp 2 fun _ => 1, by
    rw [mem_sphere_zero_iff_norm, hn]
    exact norm_one⟩
  have hsmul (g : T) : (g • p).1 ⟨0⟩ = (c g : ℂ) := mul_one _
  have hfix (g : T) : g • p = p ↔ g ∈ c.toMonoidHom.ker := by
    constructor
    · intro h
      refine Circle.ext ((hsmul g).symm.trans ?_)
      rw [h]
      rfl
    · intro h
      refine Subtype.ext (PiLp.ext fun i => ?_)
      obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
      refine (hsmul g).trans ?_
      rw [show c g = 1 from h]
      rfl
  have hT2 : T2Space (RepSphere (characterCircle c)) :=
    inferInstanceAs (T2Space (sphere (0 : CharSpace.{u} 1) 1))
  let ι : ℕ → Type u := fun n => {_x : PUnit.{u + 1} // n = 0}
  have hι : Finite (Σ n, ι n) := Finite.of_injective (β := PUnit.{u + 1}) (fun _ => ⟨⟩) (by
    rintro ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ _
    rfl)
  let D : FiniteCellData (G := T) ⟨RepSphere (characterCircle c)⟩ :=
    { ι := ι
      finite := hι
      isotropy := fun _ => c.toMonoidHom.ker
      isClosed_isotropy := fun _ => isClosed_singleton.preimage c.continuous
      charMap := fun _ => ContinuousMap.const _ p
      smul_charMap := fun _ k hk _ => (hfix k).mpr hk
      injective := by
        rintro _ ⟨_, rfl⟩ ⟨_, _⟩ g h x y _ _ he
        refine ⟨rfl, Subsingleton.elim _ _, (hfix _).mp ?_⟩
        rw [mul_smul, inv_smul_eq_iff]
        exact he.symm
      dim_eq := fun {_ _ i j} _ _ _ _ _ _ _ => i.2.trans j.2.symm
      exists_eq := fun z => by
        have hz : ‖z.1 ⟨0⟩‖ = 1 := (hn _).symm.trans (mem_sphere_zero_iff_norm.mp z.2)
        obtain ⟨g, hg⟩ := hc ⟨z.1 ⟨0⟩, mem_sphere_zero_iff_norm.mpr hz⟩
        refine ⟨0, ⟨⟨⟩, rfl⟩, g, CubeDisk.center 0, ?_, Subtype.ext (PiLp.ext fun i => ?_)⟩
        · rw [CubeDisk.norm_center]
          exact zero_lt_one
        · obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
          exact (hsmul g).trans (congrArg Subtype.val hg)
      boundary := by
        rintro _ ⟨_, rfl⟩ x hx
        rw [Subsingleton.elim (x : Fin 0 → ℝ) 0, norm_zero] at hx
        exact absurd hx zero_ne_one }
  exact ⟨D.toComplex.complex, D.toComplex.finite⟩

end Circle

end TopComb.TorusRep
