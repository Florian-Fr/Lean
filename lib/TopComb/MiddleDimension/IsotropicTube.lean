module

public import TopComb.MiddleDimension.IsotropicSphere
public import TopComb.MiddleDimension.FillingForm
public import TopComb.MiddleDimension.EvenForms
public import TopComb.MiddleDimension.LineProduct
public import TopComb.FramedSurgery.FramedTubes
public import TopComb.FramedSurgery.Embeddings
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

@[expose] public section

/-!
# Tubes around isotropic classes

Let `X` be an `(m-1)`-connected framed filling of dimension `2m` of a homology sphere, `m ≥ 4` even.

* `TopComb.MiddleDimension.exists_tube_of_class`: every class in `Hₘ(X; ℤ)` is the class of the core
  of a framed tube in `X × (-1, 1)`;
* `TopComb.MiddleDimension.isNConnected_iff_subsingleton`: a simply connected space is `n`-connected
  if and only if its integral homology vanishes in the degrees `1, …, n`;
* `TopComb.MiddleDimension.exists_isotropic_tube`: if the index of `X` is `0` and `Hₘ(X; ℤ) ≠ 0`,
  there is such a tube with a primitive class `x`, whose parallel sphere is homologous to `x × c` in
  the complement of the core.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti Metric CategoryTheory TopologicalSpace
open TopComb.FramedSurgery TopComb.FramedManifolds TopComb.SimplexCochains
open TopComb.InvolutionSignature

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

attribute [local instance] lineCharts

section Class

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] {n : ℕ}
  {φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → X × ℝ}

/-- The class of the core in `X`. -/
theorem sphereClass_eq (h : IsSphereTube (E := E × ℝ) φ) :
    sphereClass h = homMap (ContinuousMap.fst.comp h.core) (n + 2) (sphereGen (n + 1)) := by
  have h1 : sphereClass h = homMap ((proj h).comp ((link h).comp
      ((ContinuousMap.id _).prodMk (.const _ (pole _))))) (n + 2) (sphereGen (n + 1)) := by
    rw [homMap_comp, homMap_comp]
    rfl
  rw [h1]
  have h2 : ((proj h).comp
      ((link h).comp ((ContinuousMap.id _).prodMk (.const _ (pole _))))).Homotopic
      (ContinuousMap.fst.comp h.core) :=
    (ContinuousMap.Homotopic.refl ContinuousMap.fst).comp (h.homotopic_parallel (pole _))
  rw [homMap_eq_of_homotopic h2]

/-- **Tubes around spheres in a given class.** Let `X` be `(m-1)`-connected of dimension `2m` with
an open collar and a framing. Every class in `Hₘ(X; ℤ)` is the class of the core of a framed tube in
`X × ℝ` that has compact closure in `{f > δ} × (-1, 1)`. -/
theorem exists_tube_of_class {S V W : Type} [TopologicalSpace S] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    (hE : finrank ℝ E = n + 2 + (n + 2)) (c : OpenCollar X S) {δ : ℝ} (hδ : δ < c.size)
    {θ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x × V →ₗ[ℝ] W} (hθ : IsFraming θ)
    (hX : IsNConnected (n + 1) X) (v : AbsHomology X (n + 2)) :
    ∃ (φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → X × ℝ)
      (h : IsSphereTube (E := E × ℝ) φ), IsFramedTube (E := E × ℝ) φ (lineFraming θ) ∧
      sphereClass h = v ∧ ∃ K : Set (X × ℝ), IsCompact K ∧ range φ ⊆ K ∧
        ∀ z ∈ K, δ < c.dist z.1 ∧ |z.2| < 1 := by
  have : IsManifold 𝓘(ℝ, E × ℝ) ∞ (X × ℝ) := isManifold_line
  have : FiniteDimensional ℝ (E × ℝ) := inferInstance
  have hE' : finrank ℝ (E × ℝ) = n + 2 + (n + 2) + 1 := by
    rw [finrank_prod, hE, finrank_self]
  obtain ⟨f, hf⟩ := exists_homMap_sphereGen hX v
  obtain ⟨δ', hδ₁, hδ₂⟩ := exists_between hδ
  obtain ⟨g, H, -, -, hg⟩ := c.exists_push_in hδ₂
  let U : TopologicalSpace.Opens (X × ℝ) := ⟨{z | δ < c.dist z.1 ∧ |z.2| < 1},
    (isOpen_lt continuous_const (c.continuous_dist.comp continuous_fst)).inter
      (isOpen_lt continuous_snd.abs continuous_const)⟩
  let f' : C(UnitSphere (n + 2), U) := ⟨fun x ↦ ⟨(g (f x), 0), hδ₁.trans_le (hg _), by simp⟩,
    by fun_prop⟩
  obtain ⟨g₁, h1, h2, h3, h4, -⟩ := exists_sphere_embedding (E := E × ℝ) (i := n + 2)
    (by rw [hE']; omega) f' countable_empty
  have k1 : ContMDiff (𝓡 (n + 2)) 𝓘(ℝ, E × ℝ) ∞ fun x ↦ (g₁ x : X × ℝ) :=
    contMDiff_subtype_val.comp h2
  have k2 (x : UnitSphere (n + 2)) :
      Injective (mfderiv (𝓡 (n + 2)) 𝓘(ℝ, E × ℝ) (fun x ↦ (g₁ x : X × ℝ)) x) := by
    have k3 := (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, E × ℝ)) U (g₁ x)).comp x
      ((h2 x).mdifferentiableAt (by simp)).hasMFDerivAt
    intro a b hab
    exact h4 x ((DFunLike.congr_fun k3.mfderiv a).symm.trans
      (hab.trans (DFunLike.congr_fun k3.mfderiv b)))
  obtain ⟨φ, h, hφ, hφ₀, K, hK, hKU, hφK⟩ := exists_framed_tube (E := E × ℝ) (i := n + 2)
    (l := n + 2) hE' (by omega) le_rfl (isFraming_line hθ) k1
    (Subtype.val_injective.comp h3) k2 U.isOpen fun x ↦ (g₁ x).2
  refine ⟨φ, h, hφ, ?_, K, hK, hφK, hKU⟩
  let q : C(U, X) := ⟨fun z ↦ z.1.1, by fun_prop⟩
  have k4 : ContinuousMap.fst.comp h.core = q.comp g₁ :=
    ContinuousMap.ext fun x ↦ congrArg Prod.fst (hφ₀ x)
  have k5 : f.Homotopic (q.comp g₁) :=
    ((ContinuousMap.Homotopic.comp ⟨H⟩ (.refl f)).trans
      ((ContinuousMap.Homotopic.refl q).comp h1) :)
  rw [sphereClass_eq, k4, ← homMap_eq_of_homotopic k5, hf]

end Class

/-! ### Homology and connectivity -/

theorem subsingleton_absHomology_iff {X : Type} [TopologicalSpace X] {j : ℕ} :
    Subsingleton (AbsHomology X j) ↔ Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  rw [← (absIso X j).isZero_iff]
  exact (ModuleCat.isZero_iff_subsingleton (M := AbsHomology X j)).symm

theorem isNConnected_iff_subsingleton {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {n : ℕ} (hn : 1 ≤ n) :
    IsNConnected n X ↔ ∀ j, 0 < j → j ≤ n → Subsingleton (AbsHomology X j) := by
  constructor
  · exact fun h j h1 h2 ↦ subsingleton_absHomology_iff.2 (h.isZero_singularHomology ℤ h1 h2)
  · exact fun h ↦ (isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace hn).2
      fun j h1 h2 ↦ subsingleton_absHomology_iff.1 (h j (by omega) h2)

/-- `TopComb.MiddleDimension.exists_primitive_isotropic` for a given structure of a module over `ℤ`
on the free abelian group. -/
theorem exists_primitive_isotropic_module {H V : Type} [AddCommGroup H] [I : Module ℤ H]
    [AddCommGroup V] [Module ℝ V] {r : ℕ} (hr : 0 < r) (b : Basis (Fin r) ℤ H)
    (c : Basis (Fin r) ℝ V) (j : H →+ V)
    (hj : ∀ i, j (b i) = c i) (β : H →ₗ[ℤ] H →ₗ[ℤ] ℤ) (hs : ∀ x y, β x y = β y x)
    (he : ∀ x, Even (β x x)) (hu : ∀ l : H →ₗ[ℤ] ℤ, ∃ x, β x = l) (Q : QuadraticForm ℝ V)
    (hQ : ∀ x, Q (j x) = β x x) (hi : quadIndex Q = 0) :
    ∃ x, β x x = 0 ∧ ∀ (m : ℤ) y, x = m • y → IsUnit m := by
  obtain rfl : I = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  exact exists_primitive_isotropic hr b c j hj β hs he hu Q hQ hi

/-- A middle pair of index `0` with an even form has a primitive isotropic class. -/
theorem IsMiddlePair.exists_primitive {X : Type} [TopologicalSpace X] {A : Set X} {i : ℕ}
    {w : PairHomology X A (i + 1 + i + 1)} (hw : IsMiddlePair w)
    [Module.Finite ℤ (AbsHomology X (i + 1))] (h0 : ¬ Subsingleton (AbsHomology X (i + 1)))
    (hQ : quadIndex (pairForm A (mid_add i) (pairEval w)) = 0)
    (he : ∀ x, x ≠ 0 → Even (hw.form x x)) :
    ∃ x, hw.form x x = 0 ∧ ∀ (m : ℤ) y, x = m • y → IsUnit m := by
  have : Module.IsTorsionFree ℤ (AbsHomology X (i + 1)) := hw.isTorsionFree
  have : Nontrivial (AbsHomology X (i + 1)) := not_subsingleton_iff_nontrivial.1 h0
  let b := finBasis ℤ (AbsHomology X (i + 1))
  obtain ⟨c, hc⟩ := hw.exists_basis b
  refine exists_primitive_isotropic_module finrank_pos b c (hw.dualClass ℝ) hc hw.form
    hw.form_symm (fun x ↦ ?_) hw.exists_form_eq _ hw.pairForm_eq hQ
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact Even.zero
  · exact he x hx

section Filling

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ}

theorem noncompactSpace_of_collar {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Nonempty S] (c : OpenCollar X S) : NoncompactSpace X := by
  refine ⟨fun hX ↦ ?_⟩
  let y : S := Classical.arbitrary S
  have h0 := half_pos c.size_pos
  obtain ⟨x, -, hx⟩ := hX.exists_isMinOn ⟨c.param (c.size / 2, y), mem_univ _⟩
    c.continuous_dist.continuousOn
  have h1 : 0 < min (c.dist x) c.size := lt_min (c.dist_pos x) c.size_pos
  have h2 := hx (mem_univ (c.param (min (c.dist x) c.size / 2, y)))
  change c.dist x ≤ c.dist _ at h2
  rw [c.dist_param _ _ (half_pos h1) ((half_lt_self h1).trans_le (min_le_right _ _))] at h2
  exact ((half_lt_self h1).trans_le (min_le_left _ _)).not_ge h2

theorem subsingleton_top [Nonempty S] {u : AbsHomology S d} (P : FramedFilling J u V W)
    [PreconnectedSpace P.carrier] : Subsingleton (AbsHomology P.carrier (d + 1)) := by
  have := noncompactSpace_of_collar P.collar
  have h1 := isZero_singularHomology_of_noncompactSpace (M := P.carrier)
    (E := EuclideanSpace ℝ (Fin (d + 1))) (ModuleCat.of ℤ ℤ) finrank_euclideanSpace_fin le_rfl
  exact ModuleCat.subsingleton_of_isZero (h1.of_iso (absIso P.carrier (d + 1)))

variable [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ V] [Nontrivial V]
  [FiniteDimensional ℝ W] {n : ℕ} {u : AbsHomology S (n + 1 + 1 + (n + 1))}

/-- **An embedded sphere of a primitive isotropic class.** Let `X` be an `(m-1)`-connected framed
filling of dimension `2m`, `m ≥ 4` even, of a homology sphere, and let the index of `X` be `0`. If
`Hₘ(X; ℤ) ≠ 0`, there is a framed tube in `X × (-1, 1)` whose core has a primitive class
`x ∈ Hₘ(X; ℤ)`, such that the parallel sphere is homologous to `x × c` in the complement of the
core, for `|c| ≥ 1`. -/
theorem exists_isotropic_tube (P : FramedFilling J u V W)
    (hS : IsHomologySphere S (n + 1 + 1 + (n + 1))) (h3 : 3 ≤ n + 1) (he : Even (n + 1 + 1))
    (hP : IsNConnected (n + 1) P.carrier) (hu : u ≠ 0) (hi : P.index (mid_add (n + 1)) = 0)
    (h0 : ¬ Subsingleton (AbsHomology P.carrier (n + 2))) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ < P.collar.size) :
    ∃ (φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → P.carrier × ℝ)
      (h : IsSphereTube (E := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1)) × ℝ) φ),
      IsFramedTube (E := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1)) × ℝ) φ
        (lineFraming P.framing) ∧
      (∃ K : Set (P.carrier × ℝ), IsCompact K ∧ range φ ⊆ K ∧
        ∀ z ∈ K, δ < P.collar.dist z.1 ∧ |z.2| < 1) ∧
      (∀ (m : ℤ) y, sphereClass h = m • y → IsUnit m) ∧
      ∀ t (ht : ∀ p, (φ p).2 ≠ t), 1 ≤ |t| →
        parallelClass h = homMap (slice h t ht) (n + 2) (sphereClass h) := by
  have : SimplyConnectedSpace P.carrier :=
    isNConnected_one_iff_simplyConnectedSpace.1 (hP.mono (by omega))
  have hP' := (isNConnected_iff_subsingleton (by omega)).1 hP
  let A : Set P.carrier := {x | P.collar.dist x < δ}
  obtain ⟨w, hw, hQ, o, ho⟩ := exists_isMiddlePair P hS h3 he hP' hu hi hδ₀ hδ (A := A) rfl
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1))) = n + 2 + (n + 2) :=
    finrank_euclideanSpace_fin
  have hX : Subsingleton (AbsHomology P.carrier (n + 2 + (n + 2))) := subsingleton_top P
  have key : ∀ (φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → P.carrier × ℝ)
      (h : IsSphereTube (E := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1)) × ℝ) φ),
      sphereClass h ≠ 0 → (∀ p, δ < P.collar.dist (φ p).1 ∧ |(φ p).2| < 1) →
      Even (hw.form (sphereClass h) (sphereClass h)) ∧
        (hw.form (sphereClass h) (sphereClass h) = 0 → ∀ t (ht : ∀ p, (φ p).2 ≠ t), 1 ≤ |t| →
          parallelClass h = homMap (slice h t ht) (n + 2) (sphereClass h)) := by
    intro φ h hx hφ
    have hA (p) : (φ p).1 ∉ A := fun h1 ↦ (hφ p).1.not_gt h1
    let z : P.carrier × ℝ := φ (basePoint _, 0)
    have hzA : z.1 ∉ A := hA _
    have hz : z ∉ h.compl := fun h1 ↦ h1 ⟨basePoint _, rfl⟩
    have hmaps : MapsTo (ContinuousMap.id P.carrier) A {z.1}ᶜ := fun y hy h1 ↦
      hzA ((h1 : y = z.1) ▸ hy)
    have hs (p) : (φ p).2 ≠ 1 := fun h1 ↦ by simpa [h1] using (hφ p).2
    have hs' (p) : (φ p).2 ≠ -1 := fun h1 ↦ by simpa [h1] using (hφ p).2
    obtain ⟨c, hc⟩ := exists_pairEval_ne_zero (X := P.carrier) (n := n + 1 + 1 + (n + 1)) (x := z.1)
      (w := pairPush (ContinuousMap.id P.carrier) hmaps _ w) finrank_euclideanSpace_fin (by
        rw [ho z.1 hmaps]
        rw [o.fundamentalClassOn_singleton]
        exact (o z.1).property)
    have hz1 := abs_lt.1 (hφ (basePoint _, 0)).2
    have h5 := exists_pairEval_slice_ne h hz hzA hs hs' hz1.2 hz1.1 w hmaps c hc
    refine ⟨(even_form_and_parallelClass_eq h hw hA hs hs' hX hx h5).1, fun h7 t ht ht' ↦ ?_⟩
    rcases le_abs'.1 ht' with h8 | h8
    · exact (even_form_and_parallelClass_eq h hw hA hs ht hX hx
        (exists_pairEval_slice_ne h hz hzA hs ht hz1.2 (h8.trans_lt hz1.1) w hmaps c hc)).2 h7
    · obtain ⟨e, he⟩ :=
        exists_pairEval_slice_ne h hz hzA ht hs' (hz1.2.trans_le h8) hz1.1 w hmaps c hc
      exact (even_form_and_parallelClass_eq h hw hA hs' ht hX hx ⟨e, he.symm⟩).2 h7
  have hF : SigmaCompactSpace P.carrier :=
    have : LocallyCompactSpace P.carrier := ChartedSpace.locallyCompactSpace
      (EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1))) P.carrier
    inferInstance
  have hF : Module.Finite ℤ (AbsHomology P.carrier (n + 1 + 1)) :=
    finite_absHomology (E := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1))) P.collar _
  obtain ⟨x, hx, hx'⟩ := hw.exists_primitive h0 hQ fun x hx ↦ by
    obtain ⟨φ, h, -, rfl, K, -, hφ, hK⟩ :=
      exists_tube_of_class (E := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1)))
        hE P.collar hδ P.isFraming hP x
    exact (key φ h hx fun p ↦ hK _ (hφ (mem_range_self p))).1
  obtain ⟨φ, h, hφ', rfl, K, hK', hφ, hK⟩ :=
    exists_tube_of_class (E := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1)))
      hE P.collar hδ P.isFraming hP x
  have hx0 : sphereClass h ≠ 0 := fun h1 ↦
    not_isUnit_zero (hx' 0 0 (h1.trans (zero_smul ℤ _).symm))
  exact ⟨φ, h, hφ', ⟨K, hK', hφ, hK⟩, hx',
    (key φ h hx0 fun p ↦ hK _ (hφ (mem_range_self p))).2 hx⟩

end Filling

end TopComb.MiddleDimension
