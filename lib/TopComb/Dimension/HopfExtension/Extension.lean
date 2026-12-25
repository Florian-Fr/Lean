module

public import TopComb.Dimension.HopfExtension.RelativeStep
public import TopComb.Cech.Bockstein
public import TopComb.Dimension.LocallyConnectedExtension
public import TopComb.Dimension.RetractExtension
public import TopComb.Dimension.Sphere
public import TopComb.LensSpace.MapDegree
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

@[expose] public section

/-!
# Hopf's extension theorem on paracompact spaces

Let `X` be paracompact Hausdorff with `dim X ≤ n + 3` (the covering dimension
`HasCoveringDimLE`), and let `A ⊆ X` be closed.

* `HopfExtension.exists_extension_of_relVanishes`: let `Y` be a compact `(n + 1)`-connected
  Euclidean neighborhood retract. If `Ȟⁿ⁺³(X, A)` vanishes with coefficients in the group of the
  obstruction, `π_{n+2}(Y)`, then every map `A → Y` extends to `X`.
* `HopfExtension.exists_extension_of_subsingleton_cohomology`: the case of coefficients
  `π_{n+2}(Y, y)`, with the Čech cohomology of the pair.
* `HopfExtension.exists_sphere_extension`: **Hopf's extension theorem** for maps into the sphere
  `S^{n+2}` and integral coefficients (H. Hopf, *Die Klassen der Abbildungen der n-dimensionalen
  Polyeder auf die n-dimensionale Sphäre*, Comment. Math. Helv. 5 (1933); C. H. Dowker, *Mapping
  theorems for non-compact spaces*, Amer. J. Math. 69 (1947), for paracompact spaces). The spheres
  `S⁰` and `S¹` are treated in `TopComb.Dimension.HopfExtension.ZeroSphere` and
  `TopComb.Dimension.HopfExtension.Circle`.

In the proof, points `v x` of the target, in `ℝᴺ`, for a fine covering `u` indexed by the points of
`X`, define a map on the simplices of the nerve whose intersection meets `A`. It extends to the
`(n + 2)`-skeleton of the nerve, since `Y` is `(n + 1)`-connected. On a finer covering the map is
changed on the `(n + 2)`-simplices that do not meet `A` and extended to the `(n + 3)`-skeleton. The
composite with the barycentric map of a partition of unity of order at most `n + 4` is defined on
`X`, and its restriction to `A` is homotopic to the given map.
-/

noncomputable section

open Convexity Finset Topology TopologicalSpace Metric unitInterval
open TopComb.TopObstruction TopComb.NerveMaps TopComb.AlexanderSpanier

namespace TopComb.HopfExtension

section Initial

variable {V Y : Type*} [TopologicalSpace Y] {n : ℕ}

/-- **Extension over the low skeleta relative to a subcomplex.** Let `Y` be `(n - 1)`-connected and
let `g` be continuous on the simplices of `L`. There is a function that agrees with `g` on `L` and
is continuous on every simplex with at most `n + 1` vertices. -/
theorem exists_continuousOn_simplexFace_of_subcomplex (hY : IsConnBelow n Y)
    (L : PreAbstractSimplicialComplex V) (g : (V → ℝ) → Y)
    (hg : ∀ τ ∈ L, ContinuousOn g (simplexFace τ)) :
    ∃ g' : (V → ℝ) → Y, (∀ τ : Finset V, τ.card ≤ n + 1 → ContinuousOn g' (simplexFace τ)) ∧
      ∀ τ ∈ L, Set.EqOn g' g (simplexFace τ) := by
  classical
  obtain ⟨h, hh⟩ := exists_continuousOn_simplexFace hY g
  let g' : (V → ℝ) → Y := fun w => if ∃ τ ∈ L, w ∈ simplexFace τ then g w else h w
  refine ⟨g', fun τ hτ => (hh τ hτ).1.congr fun w hw => ?_, fun τ hτ w hw =>
    ite_eq_left ⟨τ, hτ, hw⟩⟩
  by_cases hL : ∃ τ' ∈ L, w ∈ simplexFace τ'
  · refine (ite_eq_left hL).trans ?_
    obtain ⟨κ, hκ, hwκ⟩ := hL
    have hi : w ∈ simplexFace (κ ∩ τ) := by
      refine ⟨hw.1, fun i hi => ?_, ?_⟩
      · by_contra h0
        exact hi (mem_inter.2 ⟨by_contra fun h' => h0 (hwκ.2.1 i h'),
          by_contra fun h' => h0 (hw.2.1 i h')⟩)
      · rw [← hwκ.2.2]
        refine sum_subset inter_subset_left fun i _ hi => hw.2.1 i fun h' => hi ?_
        exact mem_inter.2 ⟨‹_›, h'⟩
    have hκt : κ ∩ τ ∈ L :=
      (L.isRelLowerSet_faces hκ).2 inter_subset_left (simplexFace_nonempty_of_mem hi)
    exact ((hh (κ ∩ τ) ((card_le_card inter_subset_right).trans hτ)).2 (hg _ hκt) hi).symm
  · exact ite_eq_right hL

/-- The weights of a face, as functions. -/
theorem continuous_coe_map {k : ℕ} {a : Fin k → V} (ha : Function.Injective a) :
    Continuous fun p : ObSimplex k => ((p.map a).weights : V → ℝ) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j, rfl⟩ := hi
    refine (StdSimplex.continuous_weights_apply ℝ j).congr fun p => ?_
    rw [StdSimplex.weights_map]
    exact (Finsupp.mapDomain_apply_of_injective ha _ _).symm
  · refine (continuous_const (y := (0 : ℝ))).congr fun p => ?_
    rw [StdSimplex.weights_map]
    exact (Finsupp.mapDomain_of_notMem_range _ _ hi).symm

theorem coe_mem_simplexFace {w : StdSimplex ℝ V} {τ : Finset V} (h : w.weights.support ⊆ τ) :
    (w.weights : V → ℝ) ∈ simplexFace τ := by
  refine ⟨fun i => w.nonneg i, fun i hi => ?_, ?_⟩
  · by_contra h0
    exact hi (h (Finsupp.mem_support_iff.2 h0))
  · rw [← w.total, Finsupp.sum]
    exact (sum_subset h fun i _ hi => Finsupp.notMem_support_iff.1 hi).symm

/-- A function that is continuous on a simplex is continuous in its coordinates. -/
theorem continuous_comp_map [LinearOrder V] {g : (V → ℝ) → Y} {k : ℕ} {a : Fin k → V}
    (ha : StrictMono a) (hg : ContinuousOn g (simplexFace (Finset.univ.image a))) :
    Continuous fun p : ObSimplex k => g (p.map a).weights :=
  hg.comp_continuous (continuous_coe_map ha.injective) fun p =>
    coe_mem_simplexFace (support_map_subset a p)

end Initial

universe u

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- **Extension of maps if the obstruction group vanishes.** Let `X` be paracompact Hausdorff with
`dim X ≤ n + 3`, `A ⊆ X` closed, `Y` a compact `(n + 1)`-connected Euclidean neighborhood retract.
If `Ȟⁿ⁺³(X, A)` vanishes with coefficients in the group `B` of the classes of maps of the boundary
of an `(n + 3)`-simplex into `Y`, then every map `A → Y` extends to `X`. -/
theorem exists_extension_of_relVanishes [LinearOrder X] [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X (n + 3)) {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [PathConnectedSpace Y] (hYr : IsEuclideanNeighborhoodRetract Y) (hY : IsConnBelow (n + 2) Y)
    {B : Type} [AddCommGroup B] (c : BoundaryClass Y n B) {A : Set X} (hA : IsClosed A)
    (hB : RelVanishes A B (n + 3)) (φ : C(A, Y)) : ∃ F : C(X, Y), ∀ a : A, F a = φ a := by
  classical
  obtain ⟨y₀⟩ := hYr.nonempty
  obtain ⟨N, e, r, ε, he, hε, hr, hre⟩ := hYr.exists_thickening
  -- a covering whose members meet `A` in sets with small images
  have hst (x : A) : ∃ t : Set X, IsOpen t ∧
      Subtype.val ⁻¹' t = φ ⁻¹' (e ⁻¹' ball (e (φ x)) (ε / 2)) :=
    isOpen_induced_iff.1 ((isOpen_ball.preimage he.continuous).preimage φ.continuous)
  choose t hto hteq using hst
  let u : PointCovering X := ⟨fun x => if h : x ∈ A then t ⟨x, h⟩ else Aᶜ, fun x => by
    by_cases h : x ∈ A
    · simpa only [h, dite_true] using hto ⟨x, h⟩
    · simpa only [h, dite_false] using hA.isOpen_compl, fun x => by
    by_cases h : x ∈ A
    · simp only [h, dite_true]
      have : (⟨x, h⟩ : A) ∈ Subtype.val ⁻¹' t ⟨x, h⟩ := by
        rw [hteq]
        exact mem_ball_self (half_pos hε)
      exact this
    · rw [dite_eq_right h]
      exact h⟩
  let v : X → EuclideanSpace ℝ (Fin N) := fun x => if h : x ∈ A then e (φ ⟨x, h⟩) else e y₀
  have huv (a : A) (x : X) (h : a.1 ∈ u.sets x) : v x ∈ ball (e (φ a)) (ε / 2) := by
    by_cases hx : x ∈ A
    · have ha : a ∈ Subtype.val ⁻¹' t ⟨x, hx⟩ := by
        rw [show u.sets x = t ⟨x, hx⟩ from dite_eq_left hx] at h
        exact h
      rw [hteq] at ha
      simp only [v, hx, dite_true]
      rw [mem_ball_comm]
      exact ha
    · rw [show u.sets x = Aᶜ from dite_eq_right hx] at h
      exact (h a.2).elim
  have hthick (y : Y) (z : EuclideanSpace ℝ (Fin N)) (hz : z ∈ ball (e y) (ε / 2)) :
      z ∈ thickening ε (Set.range e) :=
    mem_thickening_iff.2 ⟨e y, Set.mem_range_self y, (mem_ball.1 hz).trans (half_lt_self hε)⟩
  -- the map on the simplices that meet `A`
  let s : (X → ℝ) → EuclideanSpace ℝ (Fin N) := fun w => ∑ᶠ x, w x • v x
  have hs {τ : Finset X} {w : X → ℝ} (hw : w ∈ simplexFace τ) : s w = ∑ x ∈ τ, w x • v x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    by_contra h0
    exact hx ((congrArg (· • v x) (hw.2.1 x h0)).trans (zero_smul ℝ _))
  have hsb {τ : Finset X} {w : X → ℝ} (hw : w ∈ simplexFace τ) (a : A)
      (ha : ∀ x ∈ τ, a.1 ∈ u.sets x) : s w ∈ ball (e (φ a)) (ε / 2) := by
    rw [hs hw]
    exact (convex_ball _ _).sum_mem (fun x _ => hw.1 x) hw.2.2 fun x hx => huv a x (ha x hx)
  have hg (τ : Finset X) (hτ : τ ∈ subnerve u A) :
      ContinuousOn (fun w => r (s w)) (simplexFace τ) := by
    obtain ⟨-, a, ha, haA⟩ := hτ
    refine hr.comp ?_ fun w hw => hthick _ _ (hsb hw ⟨a, haA⟩ (Set.mem_iInter₂.1 ha))
    refine ContinuousOn.congr ?_ fun w hw => hs hw
    fun_prop
  obtain ⟨g, hgc, hgL⟩ := exists_continuousOn_simplexFace_of_subcomplex hY (subnerve u A)
    (fun w => r (s w)) hg
  let f : StdSimplex ℝ X → Y := fun w => g w.weights
  have hf : IsLayerMap u.nerve (n + 3) f := fun l hl a ha =>
    continuous_comp_map ha.1 (hgc _ (card_image_le.trans (by simpa using hl)))
  -- the obstruction step
  obtain ⟨u', hu, f', hf', hff⟩ := exists_finer_relative_step c hB u hf fun a ha hL =>
    continuous_comp_map ha ((hg _ hL).congr (hgL _ hL))
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim u'.sets u'.isOpen
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, u'.mem x⟩)
  have hρu (x : X) (i : X) (hi : i ∈ ρ.finsupport x) : x ∈ u'.sets i :=
    Nerve.mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport x).1 hi)
  have hne (x : X) : (ρ.finsupport x).Nonempty := by
    rw [← support_partitionWeights]
    exact StdSimplex.support_weights_nonempty _
  let ψ : C(X, Y) := ⟨_, continuous_comp_partitionWeights hf' ρ
    (fun x => ⟨hne x, x, Set.mem_iInter₂.2 (hρu x)⟩) hcard⟩
  have hw (x : X) : ((partitionWeights ρ x).weights : X → ℝ) ∈ simplexFace (ρ.finsupport x) :=
    coe_mem_simplexFace (support_partitionWeights ρ x).subset
  -- the map on `A`
  have hsA (a : A) : s (partitionWeights ρ a.1).weights ∈ ball (e (φ a)) (ε / 2) :=
    hsb (hw a.1) a fun x hx => hu x (hρu a.1 x hx)
  have hψ (a : A) : ψ a.1 = r (s (partitionWeights ρ a.1).weights) := by
    have h1 : ρ.finsupport a.1 ∈ subnerve u' A :=
      ⟨hne _, a.1, Set.mem_iInter₂.2 (hρu a.1), a.2⟩
    refine (hff _ ?_ ?_).trans (hgL _ (subnerve_anti hu A h1) (hw a.1))
    · rwa [support_partitionWeights]
    · rw [support_partitionWeights]
      exact hcard _
  have hsc : Continuous fun x : X => s (partitionWeights ρ x).weights :=
    ρ.continuous_finsum_smul (g := fun i _ => v i) fun _ _ _ => continuousAt_const
  -- the straight-line homotopy in `ℝᴺ`, followed by `r`
  let h : I × A → EuclideanSpace ℝ (Fin N) := fun p =>
    (1 - (p.1 : ℝ)) • e (φ p.2) + (p.1 : ℝ) • s (partitionWeights ρ p.2.1).weights
  have hhc : Continuous h := by
    have h1 : Continuous fun p : I × A => s (partitionWeights ρ p.2.1).weights :=
      hsc.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : I × A => e (φ p.2) :=
      he.continuous.comp (φ.continuous.comp continuous_snd)
    have h3 : Continuous fun p : I × A => (p.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h3).smul h2).add (h3.smul h1)
  have hh : ∀ p, h p ∈ thickening ε (Set.range e) := fun p =>
    hthick (φ p.2) _ (convex_ball _ _ (mem_ball_self (half_pos hε)) (hsA p.2)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _))
  let H : C(I × A, Y) := ⟨fun p => r (h p), hr.comp_continuous hhc hh⟩
  refine HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract hYr hA
    (φ₁ := ψ.comp ⟨Subtype.val, continuous_subtype_val⟩)
    ⟨{ toContinuousMap := H, map_zero_left := fun a => ?_, map_one_left := fun a => ?_ }⟩
    ⟨ψ, fun _ => rfl⟩
  · simp only [H, h, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hre]
  · simp only [H, h, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add,
      ContinuousMap.comp_apply, hψ]

/-- **Extension of maps into highly connected spaces.** Let `X` be paracompact Hausdorff with
`dim X ≤ n + 3`, `A ⊆ X` closed, `Y` a compact, simply connected, `(n + 1)`-connected Euclidean
neighborhood retract. If `Ȟⁿ⁺³(X, A; π_{n+2}(Y)) = 0`, then every map `A → Y` extends to `X`. -/
theorem exists_extension_of_subsingleton_cohomology [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X (n + 3)) {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [SimplyConnectedSpace Y] (hYr : IsEuclideanNeighborhoodRetract Y)
    (hY : IsConnBelow (n + 2) Y) (y : Y) {A : Set X} (hA : IsClosed A)
    (h : Subsingleton (Cech.cohomology PUnit.{1} X A (ModuleCat.of ℤ
      (ULift.{u} (Additive (HomotopyGroup (Fin (n + 2)) Y y)))) (n + 3))) (φ : C(A, Y)) :
    ∃ F : C(X, Y), ∀ a : A, F a = φ a := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  obtain ⟨c⟩ := nonempty_boundaryClass y n
  exact exists_extension_of_relVanishes hdim hYr hY c hA (relVanishes_of_subsingleton h) φ

/-- **Hopf's extension theorem** for the spheres of dimension at least two. Let `X` be paracompact
Hausdorff with `dim X ≤ n + 3` and `A ⊆ X` closed. If `Ȟⁿ⁺³(X, A; ℤ) = 0`, then every map from `A`
to the sphere `S^{n+2}` extends to `X`. -/
theorem exists_sphere_extension [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X (n + 3)) {A : Set X} (hA : IsClosed A)
    (h : Subsingleton (Cech.cohomology PUnit.{1} X A Cech.intCoeff.{u} (n + 3)))
    (φ : C(A, sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)) :
    ∃ F : C(X, sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1), ∀ a : A, F a = φ a := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 3))) = n + 3 := by simp
  have hconn : IsConnBelow (n + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
    isConnBelow_sphere_of_finrank (by omega)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := n + 2) (by omega)
  obtain ⟨y⟩ := hconn.1
  obtain ⟨c⟩ := nonempty_boundaryClass y n
  obtain ⟨i⟩ := nonempty_sphere_homotopyGroup_mulEquiv hfin y
  let i' : ℤ ≃+ Additive (HomotopyGroup (Fin (n + 2)) _ y) := (MulEquiv.toAdditiveLeft i).symm
  exact exists_extension_of_relVanishes hdim (isEuclideanNeighborhoodRetract_sphere _ (by omega))
    hconn c hA (RelVanishes.congr (relVanishes_of_subsingleton h) i') φ

end TopComb.HopfExtension
