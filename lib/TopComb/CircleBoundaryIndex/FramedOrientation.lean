module

public import TopComb.FramedManifolds.Parallelizable
public import TopComb.FramedManifolds.FramedTube
public import TopComb.TransformationGroups.KnotSpaceExamples.NormalOrientation
public import TauCeti.Geometry.Manifold.ContMDiff.Parametrization

@[expose] public section

/-!
# Framed closed manifolds are orientable

* `TopComb.nonempty_homologicalOrientation_of_hasFraming`: a closed manifold with a framing has an
  orientation;
* `TopComb.FramedManifolds.cupIndex_eq_zero_of_framing`: its index is zero.
-/

noncomputable section

open Set Function Topology Module TauCeti Manifold
open scoped ContDiff Manifold unitInterval

namespace TopComb

open FramedManifolds

variable {E M V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Closed manifolds with a framing are orientable**: such a manifold `M` has an embedding in `ℝᴺ`
with a neighbourhood `M × ℝʳ`. -/
theorem nonempty_homologicalOrientation_of_hasFraming (hM : HasFraming 𝓘(ℝ, E) M V W) :
    Nonempty (HomologicalOrientation M E (finrank ℝ E)) := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨⟨fun a ↦ isEmptyElim a, fun {x} _ ↦ (IsEmpty.false x.as).elim⟩⟩
  obtain ⟨r₀, hr₀⟩ := exists_framedTube hM
  obtain ⟨e, -, -⟩ := hr₀ (r₀ + 1) (by omega) _ rfl
  let F := EuclideanSpace ℝ (Fin (r₀ + 1))
  have hF : finrank ℝ F = r₀ + 1 := finrank_euclideanSpace_fin
  let P := Fin (finrank ℝ E + (r₀ + 1)) → ℝ
  have hP : finrank ℝ P = finrank ℝ (E × F) := by
    rw [finrank_prod, hF, finrank_fin_fun]
  let L : P ≃L[ℝ] E × F := .ofFinrankEq hP
  let : ChartedSpace (E × F) P := L.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  obtain ⟨oP⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := P) (E := E × F)
    (finrank_prod (R := ℝ) (M := E) (M' := F))
  let : ChartedSpace (E × F) (M × F) := prodChartedSpace E M F F
  let A : Set (M × F) := {q | q.2 = 0}
  let φ : M ≃ₜ A :=
    { toFun x := ⟨(x, 0), rfl⟩
      invFun a := a.1.1
      left_inv _ := rfl
      right_inv a := Subtype.ext (Prod.ext rfl a.2.symm) }
  let : ChartedSpace E A := φ.chartedSpace
  have key : ∀ a : A, ∃ e : C(E × F, M × F),
      IsNormalChart (ContinuousMap.snd : C(M × F, F)) A e ∧ e (0, 0) = a := by
    intro a
    obtain ⟨κ, h0, hκ, -⟩ := exists_isOpenEmbedding_isLocalDiffeomorph (n := ⊤) (F := E) a.1.1
    refine ⟨⟨Prod.map κ id, hκ.continuous.prodMap continuous_id⟩,
      ⟨hκ.prodMap .id, fun _ ↦ .rfl, ⟨ContinuousMap.snd.comp ContinuousMap.snd, fun _ ↦ rfl,
        fun _ ↦ rfl, fun _ _ h ↦ h⟩⟩, Prod.ext h0 a.2.symm⟩
  obtain ⟨oA⟩ := nonempty_orientation_of_isNormalChart (by omega : 0 < finrank ℝ F) rfl
    (oP.comap e.isOpenEmbedding) key
  exact ⟨oA.comap (j := (φ : C(M, A))) φ.isOpenEmbedding⟩

/-- **Framed closed manifolds have index** `0`, with respect to each functional on the top
cohomology. The orientation comes from the framing. -/
theorem FramedManifolds.cupIndex_eq_zero_of_framing {m d : ℕ} (hE : finrank ℝ E = d) (hm : Even m)
    (hm₀ : 0 < m) (h : m + m = d) (hM : HasFraming 𝓘(ℝ, E) M V W) (μ : AbsH ℝ M d →ₗ[ℝ] ℝ) :
    cupIndex h μ = 0 := by
  subst hE
  obtain ⟨o⟩ := nonempty_homologicalOrientation_of_hasFraming hM
  exact cupIndex_eq_zero_of_hasFraming o rfl hm hm₀ h hM μ

end TopComb
