module

public import TransversalEquipartitions.DegreeLiftChart
public import TopComb.Index.DegreeExcision
public import TopComb.Index.ProductDegree
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product

@[expose] public section

/-!
# The degree of the product extension

The extension and a product with an identity map have the same local degree, up to
the choice of orientations. The comparison takes place in open tubes containing their
fibres. The product with the identity has the degree of the original map, by the cross
product formula for the fundamental class.
-/

noncomputable section

open Metric Module Set Topology TauCeti TauCeti.HomologicalOrientation
open TopComb TopComb.Examples TopComb.SphereDegree

namespace TransversalEquipartitions

private abbrev CompactNormalAmbient (e : ℕ) := WithLp 2 (ℝ × DegreeNormal e)
private abbrev CompactNormal (e : ℕ) := sphere (0 : CompactNormalAmbient e) 1

theorem finrank_degreeNormal (e : ℕ) : finrank ℝ (DegreeNormal e) = 2 * e := by
  simp [DegreeNormal, Fintype.card_prod]

private theorem finrank_compactNormalAmbient (e : ℕ) :
    finrank ℝ (CompactNormalAmbient e) = 2 * e + 1 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (DegreeNormal e)).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_degreeNormal, Nat.add_comm]

private theorem finrank_degreeLiftTarget (a e : ℕ) {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hV : finrank ℝ V = 2 * a + 1) :
    finrank ℝ (WithLp 2 (V × DegreeNormal e)) = 2 * (a + e) + 1 := by
  have : Fact (finrank ℝ V = 2 * a + 1) := ⟨hV⟩
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_succ (2 * a)
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ V (DegreeNormal e)).toLinearEquiv.finrank_eq,
    Module.finrank_prod, hV, finrank_degreeNormal]
  omega

private def sphereOne : sphere (0 : ℝ) 1 := ⟨1, by simp⟩

private theorem isOpen_sphereOne : IsOpen ({sphereOne} : Set (sphere (0 : ℝ) 1)) := by
  have h : ({sphereOne} : Set (sphere (0 : ℝ) 1)) = {x | 0 < x.1} := by
    ext x
    change x = sphereOne ↔ 0 < x.1
    refine ⟨fun hx => hx.symm ▸ zero_lt_one, fun hx => Subtype.ext ?_⟩
    have hx1 : ‖x.1‖ = (1 : ℝ) := by simp
    simpa [Real.norm_of_nonneg hx.le, sphereOne] using hx1
  rw [h]
  exact isOpen_lt continuous_const continuous_subtype_val

/-- Embed the normal directions into the positive hemisphere of the compact normal sphere. -/
private def compactNormalTube (e : ℕ) : C(DegreeNormal e, CompactNormal e) :=
  sphereTube.comp ((ContinuousMap.const (DegreeNormal e) sphereOne).prodMk (ContinuousMap.id _))

private theorem isOpenEmbedding_compactNormalTube (e : ℕ) : IsOpenEmbedding (compactNormalTube e) := by
  have hr : range (Prod.mk sphereOne : DegreeNormal e → sphere (0 : ℝ) 1 × DegreeNormal e) =
      Prod.fst ⁻¹' {sphereOne} := by
    ext ⟨x, w⟩
    refine ⟨fun ⟨v, h⟩ => (congrArg Prod.fst h).symm, fun h => ⟨w, Prod.ext h.symm rfl⟩⟩
  have h : IsOpenEmbedding (Prod.mk sphereOne : DegreeNormal e → sphere (0 : ℝ) 1 × DegreeNormal e) :=
    ⟨isEmbedding_prodMkRight sphereOne, hr ▸ isOpen_sphereOne.preimage continuous_fst⟩
  exact isOpenEmbedding_sphereTube.comp h

/-- Use a linearly equivalent space as the chart model. -/
@[instance_reducible]
private def chartedSpaceOfFinrankEq {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [ChartedSpace E X] (h : finrank ℝ E = finrank ℝ F) : ChartedSpace F X :=
  let L := (LinearEquiv.ofFinrankEq E F h).toContinuousLinearEquiv
  letI : ChartedSpace F E := L.symm.toHomeomorph.chartedSpace
  ChartedSpace.comp F E X

private theorem degree_degreeLift_aux {a e d : ℕ} {V P Q : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2 * a + 1)]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [ChartedSpace P (Fin 2 → Sphere (a + e))]
    [ChartedSpace Q (sphere (0 : WithLp 2 (V × DegreeNormal e)) 1)]
    (ha : 2 ≤ a) (he : 1 ≤ e) (hd : d = 2 * a + 2 * e)
    (hP : finrank ℝ P = d) (hQ : finrank ℝ Q = d)
    (o₀ : HomologicalOrientation (Fin 2 → Sphere a) (Fin 2 → DegreeEuclidean a) (2 * a))
    (p₀ : HomologicalOrientation (sphere (0 : V) 1) (DegreeEuclidean (2 * a)) (2 * a))
    (o₁ : HomologicalOrientation (Fin 2 → Sphere (a + e)) P d)
    (p₁ : HomologicalOrientation (sphere (0 : WithLp 2 (V × DegreeNormal e)) 1) Q d)
    (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      o₁.degree p₁ hP (degreeNormalize (degreeLift f) (degreeLift_ne_zero f hf)) =
        ε * o₀.degree p₀ (finrank_spherePowModel 2 a) (degreeNormalize f hf) := by
  subst d
  let X := Fin 2 → Sphere a
  let Y := sphere (0 : V) 1
  let E := Fin 2 → DegreeEuclidean a
  let F := DegreeEuclidean (2 * a)
  let G := DegreeEuclidean (2 * e)
  let W := DegreeNormal e
  let Z := CompactNormal e
  let T := sphere (0 : WithLp 2 (V × W)) 1
  have hV : finrank ℝ V = 2 * a + 1 := Fact.out
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_succ (2 * a)
  have : Fact (finrank ℝ (CompactNormalAmbient e) = 2 * e + 1) := ⟨finrank_compactNormalAmbient e⟩
  have : Fact (finrank ℝ (WithLp 2 (V × W)) = 2 * (a + e) + 1) := ⟨finrank_degreeLiftTarget a e hV⟩
  have : SimplyConnectedSpace (Sphere a) := simplyConnectedSpace_examplesSphere ha
  have : SimplyConnectedSpace X := simplyConnectedSpace_pi
  have hsim {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
      (hA : 2 < finrank ℝ A) : SimplyConnectedSpace (sphere (0 : A) 1) := by
    refine TauCeti.simplyConnectedSpace_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hA
  have : SimplyConnectedSpace T := hsim (by dsimp [T, W]; rw [finrank_degreeLiftTarget a e hV]; omega)
  have : SimplyConnectedSpace Y := hsim (by omega)
  have : SimplyConnectedSpace Z := hsim (by rw [finrank_compactNormalAmbient]; omega)
  let : ChartedSpace E X := inferInstanceAs (ChartedSpace (Fin 2 → DegreeEuclidean a) (Fin 2 → Sphere a))
  let : ChartedSpace F Y := inferInstanceAs (ChartedSpace (DegreeEuclidean (2 * a)) (sphere (0 : V) 1))
  let : ChartedSpace G Z := inferInstanceAs (ChartedSpace (DegreeEuclidean (2 * e)) (CompactNormal e))
  have hE : finrank ℝ E = 2 * a := finrank_spherePowModel 2 a
  have hF : finrank ℝ F = 2 * a := by simp [F, DegreeEuclidean]
  have hG : finrank ℝ G = 2 * e := by simp [G, DegreeEuclidean]
  have hW : finrank ℝ W = 2 * e := finrank_degreeNormal e
  let : ChartedSpace (E × W) (X × W) := prodChartedSpace E X W W
  let : ChartedSpace (F × W) (Y × W) := prodChartedSpace F Y W W
  let : ChartedSpace (E × G) (X × Z) := prodChartedSpace E X G Z
  let : ChartedSpace (F × G) (Y × Z) := prodChartedSpace F Y G Z
  let : ChartedSpace P (X × W) := chartedSpaceOfFinrankEq (E := E × W) (by
    rw [Module.finrank_prod, hE, hW, hP])
  let : ChartedSpace Q (Y × W) := chartedSpaceOfFinrankEq (E := F × W) (by
    rw [Module.finrank_prod, hF, hW, hQ])
  let : ChartedSpace P (X × Z) := chartedSpaceOfFinrankEq (E := E × G) (by
    rw [Module.finrank_prod, hE, hG, hP])
  let : ChartedSpace Q (Y × Z) := chartedSpaceOfFinrankEq (E := F × G) (by
    rw [Module.finrank_prod, hF, hG, hQ])
  obtain ⟨oZ⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := Z) hG
  obtain ⟨oP⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := X × Z) hP
  obtain ⟨oQ⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := Y × Z) hQ
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let z : Y × W := (y, 0)
  let ψ : C(Fin 2 → Sphere (a + e), T) := degreeNormalize (degreeLift f) (degreeLift_ne_zero f hf)
  let j : C(X × W, Fin 2 → Sphere (a + e)) := degreeSourceTube a e
  let k : C(Y × W, T) := sphereTube
  let j' : C(X × W, X × Z) := (ContinuousMap.id X).prodMap (compactNormalTube e)
  let k' : C(Y × W, Y × Z) := (ContinuousMap.id Y).prodMap (compactNormalTube e)
  let g : C(X × W, Y × W) := degreeChartLift f hf
  let f₀ : C(X, Y) := degreeNormalize f hf
  let f' : C(X × Z, Y × Z) := f₀.prodMap (ContinuousMap.id Z)
  let g' : C(X × W, Y × W) := f₀.prodMap (ContinuousMap.id W)
  have hj : IsOpenEmbedding j := isOpenEmbedding_degreeSourceTube a e
  have hk : IsOpenEmbedding k := isOpenEmbedding_sphereTube
  have hj' : IsOpenEmbedding j' := IsOpenEmbedding.id.prodMap (isOpenEmbedding_compactNormalTube e)
  have hk' : IsOpenEmbedding k' := IsOpenEmbedding.id.prodMap (isOpenEmbedding_compactNormalTube e)
  have hs : ψ ⁻¹' {k z} ⊆ range j := degreeLift_fibre_subset f hf y
  have hs' : f' ⁻¹' {k' z} ⊆ range j' := by
    intro x hx
    have hx₂ : x.2 = compactNormalTube e 0 := congrArg Prod.snd (mem_singleton_iff.1 hx)
    exact ⟨(x.1, 0), Prod.ext rfl hx₂.symm⟩
  have hcomm : ψ.comp j = k.comp g := ContinuousMap.ext (degreeLift_in_charts f hf)
  have hcomm' : f'.comp j' = k'.comp g' := rfl
  have h₁ := degree_via_openEmbeddings o₁ p₁ hP hQ hj hk ψ g z hs hcomm
  have h₂ := degree_via_openEmbeddings oP oQ hP hQ hj' hk' f' g' z hs' hcomm'
  have h₃ := (o₁.comap hj).localDegree_eq_of_homotopy_of_isCompact (p₁.comap hk) hP hQ
    (degreeChartHomotopy f hf) (degreeChartHomotopy_fibre_compact f hf y)
  obtain ⟨ε, hε, h₄⟩ := localDegree_eq_sign_of_orientations (o₁.comap hj) (oP.comap hj')
    (p₁.comap hk) (oQ.comap hk') hP hQ g' z
  obtain ⟨η, hη, h₅⟩ := degree_prodMap_id hE hF hG hP hQ o₀ p₀ oZ oP oQ f₀
  refine ⟨ε * η, Int.isUnit_iff.1 ((Int.isUnit_iff.2 hε).mul (Int.isUnit_iff.2 hη)), ?_⟩
  rw [h₁, h₃, h₄, ← h₂, h₅, mul_assoc]

/-- **Equation (5.2)**. The radial projection of the product extension has the same degree
as the normalized original map, up to the overall sign from the orientation choices. -/
theorem equation_5_2 {a e : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ha : 2 ≤ a) (he : 1 ≤ e) [Fact (finrank ℝ V = 2 * a + 1)]
    [Fact (finrank ℝ (WithLp 2 (V × DegreeNormal e)) = 2 * (a + e) + 1)]
    (o₀ : HomologicalOrientation (Fin 2 → Sphere a) (Fin 2 → DegreeEuclidean a) (2 * a))
    (p₀ : HomologicalOrientation (sphere (0 : V) 1) (DegreeEuclidean (2 * a)) (2 * a))
    (o₁ : HomologicalOrientation (Fin 2 → Sphere (a + e)) (Fin 2 → DegreeEuclidean (a + e)) (2 * (a + e)))
    (p₁ : HomologicalOrientation (sphere (0 : WithLp 2 (V × DegreeNormal e)) 1)
      (DegreeEuclidean (2 * (a + e))) (2 * (a + e)))
    (f : C(Fin 2 → Sphere a, V)) (hf : ∀ x, f x ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      o₁.degree p₁ (finrank_spherePowModel 2 (a + e)) (degreeNormalize (degreeLift f) (degreeLift_ne_zero f hf)) =
        ε * o₀.degree p₀ (finrank_spherePowModel 2 a) (degreeNormalize f hf) :=
  degree_degreeLift_aux ha he (by omega) (finrank_spherePowModel 2 (a + e)) (by simp [DegreeEuclidean])
    o₀ p₀ o₁ p₁ f hf

end TransversalEquipartitions
