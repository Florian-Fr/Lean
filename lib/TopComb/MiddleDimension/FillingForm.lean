module

public import TopComb.MiddleDimension.MiddleForm
public import TopComb.MiddleDimension.SphereClasses
public import TopComb.FramedSurgery.Filling
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Morse.Generic.Strong
public import TauCeti.Geometry.Manifold.Morse.Exhaustion
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

@[expose] public section

/-!
# The intersection form of a framed filling

Let `P` be a simply connected framed filling of a homology sphere `S` of dimension `2m - 1`, `m ≥ 4`
even, with `Hⱼ(P; ℤ) = 0` for `0 < j < m`. Then `Hₘ(P; ℤ)` is a finitely generated free abelian
group with a unimodular symmetric form, and the index of `P` is, up to a factor, the index of this
form.

* `TopComb.MiddleDimension.exists_finiteCWType_retract`: the identity of a manifold with a collar
  factors, up to homotopy, through a finite complex;
* `TopComb.MiddleDimension.finite_absHomology`: the integral homology of a manifold with a collar is
  finitely generated;
* `TopComb.MiddleDimension.IsHomologySphere`: the homology of a sphere;
* `TopComb.MiddleDimension.exists_isMiddlePair`: the class `w` of a framed filling.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature
open TopComb.FramedSurgery
open scoped Manifold ContDiff

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb

namespace OpenCollar

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] (c : OpenCollar X S)

/-- **The collar is homotopy equivalent to `S`.** -/
def homotopyEquivCollarSet : ContinuousMap.HomotopyEquiv S c.collarSet :=
  ⟨c.sliceCollar, c.projCollar, c.projCollar_comp_sliceCollar ▸ .refl _, by
    have h2 : ∀ (t : unitInterval) (x : c.collarSet),
        0 < (1 - (t : ℝ)) * (c.size / 2) + t * c.dist x ∧
          (1 - (t : ℝ)) * (c.size / 2) + t * c.dist x < c.size := fun t x ↦ by
      have a := c.dist_pos x
      have b : c.dist x < c.size := x.2
      have t0 := t.2.1
      have t1 := t.2.2
      have e := c.size_pos
      constructor <;> nlinarith
    exact ⟨{ toFun := fun p ↦ ⟨c.param ((1 - (p.1 : ℝ)) * (c.size / 2) + p.1 * c.dist p.2,
        c.proj p.2), c.param_mem _ (h2 _ _).1 (h2 _ _).2⟩
             continuous_toFun := by
              refine Continuous.subtype_mk (c.continuousOn_param.comp_continuous ?_
                fun p ↦ h2 _ _) _
              have := c.continuous_dist
              exact (by fun_prop : Continuous _).prodMk
                (c.projCollar.continuous.comp continuous_snd)
             map_zero_left := fun x ↦ Subtype.ext (by simp; rfl)
             map_one_left := fun x ↦ Subtype.ext (by simpa using c.param_dist x x.2) }⟩⟩

end OpenCollar

namespace MiddleDimension

section Homology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy equivalence induces bijections in homology. -/
theorem bijective_homMap (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Function.Bijective (homMap e.toFun n) := by
  have h1 (x : AbsHomology X n) : homMap e.invFun n (homMap e.toFun n x) = x := by
    rw [← homMap_comp, homMap_eq_of_homotopic e.left_inv, homMap_id]
  have h2 (y : AbsHomology Y n) : homMap e.toFun n (homMap e.invFun n y) = y := by
    rw [← homMap_comp, homMap_eq_of_homotopic e.right_inv, homMap_id]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-- **Domination by a finite complex.** The identity of a manifold `X` with a collar is homotopic to
a map with values in a subset that has the homotopy type of a finite CW complex. -/
theorem exists_finiteCWType_retract {X S E : Type} [TopologicalSpace X] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space X]
    [SigmaCompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (c : OpenCollar X S) :
    ∃ (Y : Set X) (r : C(X, Y)), FiniteCWType Y ∧
      (ContinuousMap.id X).Homotopic ((ContinuousMap.subtypeVal Y).comp r) := by
  obtain ⟨g, H, -, -, hg⟩ := c.exists_push_in (half_lt_self c.size_pos)
  obtain ⟨f, hfm, hfp, ⟨m, hm⟩⟩ :=
    TauCeti.exists_isMorse_isProperMap_bddBelow (I := 𝓘(ℝ, E)) (M := X)
  obtain ⟨B, hB⟩ := ((c.isCompact _ (half_pos c.size_pos)).image f.contMDiff.continuous).bddAbove
  obtain ⟨b, ⟨hb1, -⟩, hb⟩ := hfm.exists_isRegularValue_mem_Ioo (lt_add_one (max B m))
    (hfp.isCompact_preimage isCompact_Icc)
  have hm' : ∀ x, m ≤ f x := fun x ↦ hm (mem_range_self x)
  have ha : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (m - 1) :=
    TauCeti.isRegularValue_iff.2 fun x hx ↦ by have := hm' x; linarith
  have : IsEmpty {x | f x ≤ m - 1} := ⟨fun x ↦ by have := hm' x.1; linarith [x.2.out]⟩
  obtain ⟨W, _, _, _, hfin, ⟨e⟩, -⟩ := hfm.exists_cwComplex_homotopyEquiv_sublevel
    (by linarith [le_max_right B m] : m - 1 ≤ b)
    (hfp.isCompact_preimage isCompact_Icc) ha hb PEmpty.{1} Homeomorph.empty.toHomotopyEquiv
  have := hfin
  have hgb (x) : f (g x) ≤ b := (hB ⟨g x, hg x, rfl⟩).trans ((le_max_left B m).trans hb1.le)
  refine ⟨{x | f x ≤ b}, ⟨fun x ↦ ⟨g x, hgb x⟩, by fun_prop⟩, ?_, ⟨H⟩⟩
  exact (e.symm.trans (Homeomorph.Set.univ W).symm.toHomotopyEquiv).finiteCWType

/-- **The homology of a manifold with a collar** is finitely generated. -/
theorem finite_absHomology {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] (c : OpenCollar X S) (n : ℕ) :
    Module.Finite ℤ (AbsHomology X n) := by
  obtain ⟨Y, r, hY, hr⟩ := exists_finiteCWType_retract (E := E) c
  have h1 : Module.Finite ℤ (AbsHomology Y n) :=
    TauCeti.finite_singularHomology_of_finiteCWType Y intObj n
  refine Module.Finite.of_surjective (homMap (ContinuousMap.subtypeVal Y) n).hom
    fun x ↦ ⟨homMap r n x, ?_⟩
  refine (homMap_comp _ r n x).symm.trans ?_
  rw [← homMap_eq_of_homotopic hr, homMap_id]

/-- The space `S` has the integral homology of a sphere of dimension `d` in the degrees `j` with
`0 < j < d`, and `H_d(S; ℤ)` is cyclic. -/
structure IsHomologySphere (S : Type) [TopologicalSpace S] (d : ℕ) : Prop where
  subsingleton : ∀ j, 0 < j → j < d → Subsingleton (AbsHomology S j)
  exists_generator : ∃ g : AbsHomology S d, ∀ v, ∃ a : ℤ, v = a • g

end Homology

section Index

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {A : Set X} {n : ℕ}

theorem _root_.TopComb.FramedManifolds.HasBoundaryValue.smul
    {ν : PairH ℝ X A (n + 1) →ₗ[ℝ] ℝ} {i : C(S, X)} {v : (Sing (TopCat.of S) n → ℝ) → ℝ}
    (h : HasBoundaryValue ν i v) (a : ℝ) : HasBoundaryValue (a • ν) i fun φ ↦ a * v φ :=
  fun γ b hb ↦ congrArg (a * ·) (h γ b hb)

theorem pairIndex_smul_eq_zero {m d : ℕ} (h : m + m = d) {μ : PairH ℝ X A d →ₗ[ℝ] ℝ}
    (hμ : pairIndex A h μ = 0) (a : ℝ) : pairIndex A h (a • μ) = 0 :=
  quadIndex_smul_eq_zero hμ a

theorem cycleValue_zsmul {k : Type} [CommRing k] {φ : Sing (TopCat.of S) n → k} (h : IsCocycle φ)
    (a : ℤ) (x : AbsHomology S n) : cycleValue φ (a • x) = a * cycleValue φ x := by
  obtain ⟨b, hb⟩ := h.exists_represents (k := k) (M := ModuleCat.of k k)
  rw [← absEval_eq hb, ← absEval_eq hb, ← absEvalHom_apply, ← absEvalHom_apply, map_zsmul,
    zsmul_eq_mul]

theorem mid_add (i : ℕ) : i + 1 + (i + 1) = i + 1 + i + 1 := rfl

end Index

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ V] [Nontrivial V] [FiniteDimensional ℝ W]
  {i : ℕ} {u : AbsHomology S (i + 1 + i)}

/-- **The class of a framed filling.** Let `P` be a simply connected framed filling of a homology
sphere `S` of dimension `2m - 1`, `m = i + 1 ≥ 4` even, such that `Hⱼ(P; ℤ) = 0` for `0 < j < m`,
and let `u ≠ 0`. If the index of `P` is zero, then for the part `A = {f < δ}` of the collar there is
a class `w` such that `(P, A, w)` satisfies duality, the form `a ↦ ⟨a ⌣ a, w⟩` has index zero and
`w` restricts to the fundamental classes of the points outside `A`. -/
theorem exists_isMiddlePair (P : FramedFilling J u V W) (hS : IsHomologySphere S (i + 1 + i))
    (h3 : 3 ≤ i) (he : Even (i + 1)) [SimplyConnectedSpace P.carrier]
    (hP : ∀ j, 0 < j → j ≤ i → Subsingleton (AbsHomology P.carrier j)) (hu : u ≠ 0)
    (hi : P.index (mid_add i) = 0) {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < P.collar.size)
    {A : Set P.carrier} (hA : A = {x | P.collar.dist x < δ}) :
    ∃ w : PairHomology P.carrier A (i + 1 + i + 1), IsMiddlePair w ∧
      quadIndex (pairForm A (mid_add i) (pairEval w)) = 0 ∧
      ∃ o : HomologicalOrientation P.carrier (EuclideanSpace ℝ (Fin (i + 1 + i + 1)))
          (i + 1 + i + 1), ∀ x (hx : MapsTo (ContinuousMap.id P.carrier) A {x}ᶜ),
        pairPush (ContinuousMap.id P.carrier) hx (i + 1 + i + 1) w =
          o.fundamentalClassOn finrank_euclideanSpace_fin isCompact_singleton := by
  let Q := P.shrink hδ₀ hδ.le
  obtain rfl : A = Q.collar.collarSet := hA
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := P.carrier)
    (E := EuclideanSpace ℝ (Fin (i + 1 + i + 1))) (d := i + 1 + i + 1) finrank_euclideanSpace_fin
  obtain ⟨w, hw, hwo⟩ := exists_dualityClass P.collar o finrank_euclideanSpace_fin hδ₀ hδ
    (A := Q.collar.collarSet) fun _ ↦ Iff.rfl
  have hE := Q.collar.homotopyEquivCollarSet
  have hsub : ∀ j, 0 < j → j ≤ i + 1 → Subsingleton (AbsHomology Q.collar.collarSet j) :=
    fun j h h' ↦ by
      have := hS.subsingleton j h (by omega)
      exact (bijective_homMap hE j).2.subsingleton
  refine ⟨w, ⟨h3, he, hw, hP, hsub⟩, ?_, o, hwo⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have S₁ : Subsingleton (AbsH ℝ S (j + 1)) :=
    subsingleton_absH (hS.subsingleton _ (by omega) (by omega))
      (hS.subsingleton _ (by omega) (by omega))
  have S₂ : Subsingleton (AbsH ℝ S (j + 1 + 1)) :=
    subsingleton_absH (hS.subsingleton _ (by omega) (by omega))
      (hS.subsingleton _ (by omega) (by omega))
  obtain ⟨g, hg⟩ := hS.exists_generator
  obtain ⟨b, hb⟩ := hg u
  obtain ⟨v, hv⟩ := (bijective_homMap Q.collar.homotopyEquivCollarSet _).2
    ((TopPair.ofSubset (X := TopCat.of P.carrier) Q.collar.collarSet).singularHomologyδ intObj
      _ _ rfl w)
  obtain ⟨a, ha⟩ := hg v
  have hb₀ : (b : ℝ) ≠ 0 := by
    rintro h
    rw [Int.cast_eq_zero.1 h, zero_smul] at hb
    exact hu hb
  obtain ⟨ν, hν⟩ := Q.exists_functional
  have h1 : HasBoundaryValue (k := ℝ) (pairEval w) Q.collar.slice fun φ ↦ cycleValue φ v :=
    hasBoundaryValue_pairEval Q.collar.sliceCollar hv.symm
  have h2 : HasBoundaryValue (k := ℝ) ((a / b : ℝ) • ν) Q.collar.slice
      fun φ ↦ cycleValue φ v := by
    intro γ c hc
    have h3 : IsCocycle fun σ ↦ γ (push (TopCat.ofHom Q.collar.slice) σ) :=
      isCocycle_push_of_mem hc _ Q.collar.slice_mem
    refine (hν.smul (a / b : ℝ) γ c hc).trans ?_
    have h4 := (congrArg (cycleValue _) hb).trans (cycleValue_zsmul h3 b g)
    have h5 := (congrArg (cycleValue _) ha).trans (cycleValue_zsmul h3 a g)
    refine (congrArg ((a / b : ℝ) * ·) h4).trans (Eq.trans ?_ h5.symm)
    field_simp
  have h5 : pairIndex Q.collar.collarSet (mid_add (j + 1)) ν = 0 := by
    rw [← Q.index_eq_pairIndex rfl rfl he S₁ S₂ hν,
      Q.index_eq_index P (P.agree_shrink hδ₀ hδ.le) rfl rfl he S₁ S₂, hi]
  change pairIndex Q.collar.collarSet (mid_add (j + 1)) (pairEval w) = 0
  refine (pairIndex_eq_of_framingsAgree Q.isSmooth Q.isSmooth Q.isFraming Q.isFraming
    (FramedFilling.Agree.refl Q) (by simp) rfl (mid_add (j + 1)) he S₁ S₂ h1 h2).trans ?_
  exact pairIndex_smul_eq_zero (mid_add (j + 1)) h5 _

end MiddleDimension

end TopComb
