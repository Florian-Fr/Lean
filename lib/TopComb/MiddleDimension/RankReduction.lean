module

public import TopComb.MiddleDimension.LevelEnd
public import TopComb.MiddleDimension.StripTopology

@[expose] public section

/-!
# Reduction of the rank of the middle homology group

Let `X` be an `(m-1)`-connected framed filling of dimension `2m`, `m ≥ 4` even, of a homology sphere
`S`. If the index of `X` is `0` and `Hₘ(X; ℤ) ≠ 0`, there is an embedded sphere in `X × (-1, 1)`
with a primitive isotropic class. The replacement of its tube gives a manifold `Z` with a function
that has a level equal to `X`, and above it a single handle that kills the class. The next level is
an `(m-1)`-connected framed filling of `S` of index `0`, and its middle homology group has a smaller
rank (`TopComb.MiddleDimension.exists_filling_lower_rank`).

* `TopComb.MiddleDimension.subsingleton_below_middle`: the homology in degree `m - 1`, by duality.
-/

noncomputable section

open Set Function Topology Manifold Module TauCeti Metric CategoryTheory TopologicalSpace Limits
open TopComb.FramedSurgery TopComb.FramedManifolds TopComb.LowestHandles TopComb.SimplexCochains
open DifferentialGeometry.Topology

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem sigmaCompactSpace_carrier {d : ℕ} {u : AbsHomology S d} (P : FramedFilling J u V W) :
    SigmaCompactSpace P.carrier :=
  have : LocallyCompactSpace P.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (d + 1))) P.carrier
  inferInstance

theorem finite_filling {d : ℕ} {u : AbsHomology S d} (P : FramedFilling J u V W) (n : ℕ) :
    Module.Finite ℤ (AbsHomology P.carrier n) :=
  have := sigmaCompactSpace_carrier P
  finite_absHomology (E := EuclideanSpace ℝ (Fin (d + 1))) P.collar n

theorem projective_filling {d : ℕ} {u : AbsHomology S d} (P : FramedFilling J u V W) {n : ℕ}
    (h : IsTorsionFree ℤ (AbsHomology P.carrier n)) : Projective (AbsHomology P.carrier n) := by
  have := finite_filling P n
  have : Module.Free ℤ (AbsHomology P.carrier n) := inferInstance
  have h1 : Module.Projective ℤ (AbsHomology P.carrier n) := inferInstance
  exact (IsProjective.iff_projective (AbsHomology P.carrier n)).1 h1

/-- **The homology below the middle dimension.** Let `X` be a simply connected filling of dimension
`2m` of a homology sphere, `m = i + 1`. If `Hₘ(X; ℤ)` is torsion free and `Hₘ₊₁(X; ℤ) = 0`, then
`Hₘ₋₁(X; ℤ) = 0`. -/
theorem subsingleton_below_middle {i : ℕ} (hi : 1 ≤ i) {u : AbsHomology S (i + 1 + i)}
    (P : FramedFilling J u V W) (hS : IsHomologySphere S (i + 1 + i))
    [SimplyConnectedSpace P.carrier] (h₁ : IsTorsionFree ℤ (AbsHomology P.carrier (i + 1)))
    (h₂ : Subsingleton (AbsHomology P.carrier (i + 1 + 1))) :
    Subsingleton (AbsHomology P.carrier i) := by
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := P.carrier)
    (E := EuclideanSpace ℝ (Fin (i + 1 + i + 1))) (d := i + 1 + i + 1) finrank_euclideanSpace_fin
  have hδ₀ := half_pos P.collar.size_pos
  let Q := P.shrink hδ₀ (half_le_self P.collar.size_pos.le)
  obtain ⟨w, hw, -⟩ := exists_dualityClass P.collar o finrank_euclideanSpace_fin hδ₀
    (half_lt_self P.collar.size_pos) (A := Q.collar.collarSet) fun _ ↦ Iff.rfl
  have hE := Q.collar.homotopyEquivCollarSet
  have hA (j : ℕ) (h : 0 < j) (h' : j ≤ i + 1) :
      Subsingleton (AbsHomology Q.collar.collarSet j) := by
    have := hS.subsingleton j h (by omega)
    exact (bijective_homMap hE j).2.subsingleton
  have h3 : Subsingleton (AbsH ℤ Q.collar.collarSet (i + 1)) :=
    subsingleton_absH (hA _ (by omega) (by omega)) (hA _ (by omega) le_rfl)
  have h4 : Subsingleton (AbsH ℤ P.carrier (i + 1 + 1)) := by
    have := projective_filling P h₁
    refine subsingleton_of_forall_eq 0 fun a ↦ eq_zero_of_absEval fun x ↦ ?_
    rw [Subsingleton.elim x 0]
    exact map_zero (absEvalHom a)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h4' : Subsingleton (AbsH ℤ Q.carrier (j + 2 + 1)) := h4
  have h5 : Subsingleton (PairH ℤ P.carrier Q.collar.collarSet (j + 1 + 1 + 1)) :=
    (injective_toAbs Q.collar.collarSet rfl).subsingleton
  have h6 : Subsingleton (IntegralH P.carrier Q.collar.collarSet (j + 1 + 1 + 1)) :=
    bijective_castClass_int.1.subsingleton
  exact (hw (j + 1 + 1 + 1) (j + 1) (by omega)).2.subsingleton

/-- The homology groups of homeomorphic spaces. -/
def homologyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    AbsHomology X n ≃ₗ[ℤ] AbsHomology Y n :=
  LinearEquiv.ofBijective (homMap (e : C(X, Y)) n).hom (bijective_homMap_homeo e n)

theorem isTorsionFree_of_equiv {M N : Type} [AddCommGroup M] [AddCommGroup N] [I₁ : Module ℤ M]
    [I₂ : Module ℤ N] (e : M ≃ₗ[ℤ] N) [IsTorsionFree ℤ N] : IsTorsionFree ℤ M := by
  obtain rfl : I₁ = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain rfl : I₂ = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  exact e.injective.moduleIsTorsionFree _ (map_zsmul e)

section Step

attribute [local instance] lineCharts

variable [IsManifold J ∞ S] [Nonempty S] [FiniteDimensional ℝ V] [Nontrivial V]
  [FiniteDimensional ℝ W] {n : ℕ} {u : AbsHomology S (n + 1 + 1 + (n + 1))}

/-- **Reduction of the rank.** Let `X` be an `(m-1)`-connected framed filling of dimension `2m`,
`m ≥ 4` even, of a homology sphere `S`, and let the index of `X` be `0`. If `Hₘ(X; ℤ) ≠ 0`, there is
an `(m-1)`-connected framed filling of `S` of index `0` whose middle homology group has a smaller
rank. -/
theorem exists_filling_lower_rank (P : FramedFilling J u V W)
    (hS : IsHomologySphere S (n + 1 + 1 + (n + 1))) (h3 : 3 ≤ n + 1) (he : Even (n + 1 + 1))
    (hP : IsNConnected (n + 1) P.carrier) (hu : u ≠ 0) (hi : P.index (mid_add (n + 1)) = 0)
    (h0 : ¬ Subsingleton (AbsHomology P.carrier (n + 2))) :
    ∃ Q : FramedFilling J u (V × ℝ) (W × ℝ), IsNConnected (n + 1) Q.carrier ∧
      Q.index (mid_add (n + 1)) = 0 ∧
      finrank ℤ (AbsHomology Q.carrier (n + 2)) < finrank ℤ (AbsHomology P.carrier (n + 2)) := by
  let E₀ : Type := EuclideanSpace ℝ (Fin (n + 1 + 1 + (n + 1) + 1))
  have hE₀ : finrank ℝ E₀ = n + 2 + (n + 2) := finrank_euclideanSpace_fin
  have hE : finrank ℝ (E₀ × ℝ) = n + 2 + (n + 2) + 1 := by
    rw [finrank_prod, hE₀, finrank_self]
  have hδ₀ := half_pos P.collar.size_pos
  have hδ := half_lt_self P.collar.size_pos
  have : SigmaCompactSpace P.carrier := sigmaCompactSpace_carrier P
  have : IsManifold 𝓘(ℝ, E₀ × ℝ) ∞ (P.carrier × ℝ) := isManifold_line
  obtain ⟨φ, h, hφF, ⟨K, hK, hφK, hKb⟩, hx, hp⟩ :=
    exists_isotropic_tube P hS h3 he hP hu hi h0 hδ₀ hδ
  have hφ₁ (p) : P.collar.size / 2 < P.collar.dist (φ p).1 := (hKb _ (hφK (mem_range_self p))).1
  have hφ₂ (p) : |(φ p).2| < 1 := (hKb _ (hφK (mem_range_self p))).2
  have ht (p) : (φ p).2 ≠ -1 := fun h1 ↦ by simpa [h1] using hφ₂ p
  obtain ⟨Z, _, _, s₁, s₂, _, _, hsc, r⟩ := h.exists_replacement hE
  have : SecondCountableTopology Z := hsc inferInstance
  have : LocallyCompactSpace Z := ChartedSpace.locallyCompactSpace (E₀ × ℝ) Z
  obtain ⟨θ', hθ', hθ⟩ := r.exists_framing (isFraming_line P.isFraming) hφF
  have hθ : ExtendsFraming h s₁ P.framing θ' := hθ
  obtain ⟨f, hf⟩ := exists_isHeight r hφ₂
  obtain ⟨g, d, hg, hmod, -, hl⟩ := hf.exists_level r hK hφK hφ₂ hE₀ (by omega) hP hx ht
    (hp _ ht (by simp))
  obtain ⟨K₂, hK₂, hK₂', hgK⟩ := hmod.eqOff
  obtain ⟨ε, hεδ, hend, hε⟩ := hf.exists_isLevelEnd (c := d) r hδ₀ hδ hφ₁ hg.continuous hK₂ hgK
  have hr (x) (hx : P.collar.dist x < ε) (t : ℝ) : (x, t) ∉ range φ := by
    rintro ⟨p, hp⟩
    have h1 := hφ₁ p
    rw [hp] at h1
    exact (hx.trans_le hεδ).not_gt h1
  have k₂ (x) (hx : P.collar.dist x < ε) (ξ : E₀ × ℝ) (v : V) :
      (θ' (endMap h s₁ d x) (ξ, v)).2 =
        mfderiv 𝓘(ℝ, E₀ × ℝ) 𝓘(ℝ, ℝ) g (endMap h s₁ d x) ξ := by
    have h1 := coe_intoCompl (h.mem_compl_of_notMem_range (hr x hx d))
    refine (hθ.apply_snd r hf (x := intoCompl h (x, d)) (by rw [h1]; exact hr x hx d) ξ v).trans ?_
    have h2 : g =ᶠ[𝓝 (endMap h s₁ d x)] f := by
      filter_upwards [hK₂'.isOpen_compl.mem_nhds (hε x hx d).1] with z hz
      exact hgK hz
    exact (DFunLike.congr_fun h2.mfderiv_eq ξ).symm
  have k₃ (j : C(S, g ⁻¹' {d})) (hj : ∀ y, (j y : Z) = endMap h s₁ d (P.collar.param (ε / 2, y))) :
      homMap j (n + 1 + 1 + (n + 1)) u = 0 := by
    let R := P.shrink hend.pos hend.le
    have hR (y : S) : P.collar.dist (R.collar.slice y) < ε :=
      (P.collar.dist_param _ _ (half_pos hend.pos) ((half_lt_self hend.pos).trans_le
        hend.le)).trans_lt (half_lt_self hend.pos)
    let k : C(S, P.carrier) := R.collar.slice
    have hk : homMap k (n + 1 + 1 + (n + 1)) u = 0 := R.homMap_slice
    refine injective_level hl (by omega) (Eq.trans ?_ (map_zero _).symm)
    have h1 : ((ContinuousMap.inclusion (level_subset' hl)).comp j).Homotopic
        (((ContinuousMap.inclusion (level_subset hl)).comp
          (lowerHomeo r hf hφ₂ : C(P.carrier, _))).comp k) := by
      have hc (p : unitInterval × S) : g (endMap h s₁ ((1 - (p.1 : ℝ)) * d + p.1 * -1)
          (R.collar.slice p.2)) ∈ Icc (-1) d := by
        rw [(hε _ (hR p.2) _).2]
        have h4 := hl.lt
        have h5 := p.1.2.1
        have h6 := p.1.2.2
        constructor <;> nlinarith
      refine ⟨{ toFun := fun p ↦ ⟨endMap h s₁ ((1 - (p.1 : ℝ)) * d + p.1 * -1)
                  (R.collar.slice p.2), hc p⟩
                continuous_toFun := Continuous.subtype_mk ?_ _
                map_zero_left := fun y ↦ Subtype.ext ?_
                map_one_left := fun y ↦ Subtype.ext ?_ }⟩
      · have h4 : Continuous fun p : unitInterval × S ↦
            (⟨(R.collar.slice p.2, (1 - (p.1 : ℝ)) * d + p.1 * -1),
              h.mem_compl_of_notMem_range (hr _ (hR p.2) _)⟩ : h.compl) := by fun_prop
        refine (r.isOpenEmbedding_left.continuous.comp h4).congr fun p ↦ ?_
        exact congrArg s₁ (Subtype.ext (coe_intoCompl
          (h.mem_compl_of_notMem_range (hr _ (hR p.2) _))).symm)
      · refine Eq.trans ?_ (hj y).symm
        simp
        rfl
      · refine congrArg s₁ (Subtype.ext ((coe_intoCompl
          (h.mem_compl_of_notMem_range (hr _ (hR y) _))).trans ?_))
        simp
        rfl
    rw [← homMap_comp, homMap_eq_of_homotopic h1, homMap_comp, hk, map_zero]
  obtain ⟨Q, hQ, ⟨e⟩⟩ := hend.exists_filling (by rw [hE]; omega) hg hl.regular hθ'
    (fun x hx ξ v ↦ hθ.apply_endMap r (hr x hx d) ξ v) k₂ k₃
  have hPs : SimplyConnectedSpace P.carrier :=
    isNConnected_one_iff_simplyConnectedSpace.1 (hP.mono (by omega))
  have hPj := (isNConnected_iff_subsingleton (by omega)).1 hP
  obtain ⟨w, hw, -⟩ := exists_isMiddlePair P hS h3 he hPj hu hi hδ₀ hδ rfl
  let a := homologyEquiv (lowerHomeo r hf hφ₂)
  let A : Set Z := f ⁻¹' {-1}
  have a₁ : IsTorsionFree ℤ (AbsHomology A (n + 2)) :=
    have := hw.isTorsionFree
    isTorsionFree_of_equiv (a (n + 2)).symm
  have a₂ : Module.Finite ℤ (AbsHomology A (n + 2)) :=
    have := finite_filling P (n + 2)
    .equiv (a (n + 2))
  have a₃ : Subsingleton (AbsHomology A (n + 2 + 1)) :=
    have := hw.subsingleton_succ
    (a (n + 2 + 1)).symm.injective.subsingleton
  have hx' (m : ℤ) (y : AbsHomology A (n + 2))
      (hy : homMap (lowerHomeo r hf hφ₂ : C(P.carrier, _)) (n + 2) (sphereClass h) = m • y) :
      IsUnit m := by
    refine hx m ((a (n + 2)).symm y) ((a (n + 2)).injective ?_)
    exact hy.trans (((congrArg _ ((a (n + 2)).apply_symm_apply y)).symm).trans
      (map_zsmul (a (n + 2)) m _).symm)
  obtain ⟨b₁, b₂⟩ := isTorsionFree_level hl hx'
  have b₃ := subsingleton_level_succ hl hx' a₃
  have hl' := hl.simplyConnected
  let q := homologyEquiv e
  have c₀ : SimplyConnectedSpace Q.carrier := e.toHomotopyEquiv.simplyConnectedSpace
  have c₁ : IsTorsionFree ℤ (AbsHomology Q.carrier (n + 2)) :=
    isTorsionFree_of_equiv (q (n + 2))
  have c₂ : finrank ℤ (AbsHomology Q.carrier (n + 2)) <
      finrank ℤ (AbsHomology P.carrier (n + 2)) := by
    rw [(q (n + 2)).finrank_eq, (a (n + 2)).finrank_eq]
    exact b₂
  have c₃ : Subsingleton (AbsHomology Q.carrier (n + 2 + 1)) :=
    (q (n + 2 + 1)).injective.subsingleton
  have c₄ : Subsingleton (AbsHomology Q.carrier (n + 1)) :=
    subsingleton_below_middle (by omega) Q hS c₁ c₃
  refine ⟨Q, (isNConnected_iff_subsingleton (by omega)).2 fun j hj hj' ↦ ?_, ?_, c₂⟩
  · rcases Nat.lt_or_ge j (n + 1) with h6 | h6
    · have h7 := hPj j hj hj'
      have h8 : Subsingleton (AbsHomology A j) := (a j).symm.injective.subsingleton
      have h9 := subsingleton_level hl (by omega) h8
      exact (q j).injective.subsingleton
    · obtain rfl : j = n + 1 := by omega
      exact c₄
  · have S₁ : Subsingleton (AbsH ℝ S (n + 1)) :=
      subsingleton_absH (hS.subsingleton _ (by omega) (by omega))
        (hS.subsingleton _ (by omega) (by omega))
    have S₂ : Subsingleton (AbsH ℝ S (n + 1 + 1)) :=
      subsingleton_absH (hS.subsingleton _ (by omega) (by omega))
        (hS.subsingleton _ (by omega) (by omega))
    rw [Q.index_eq_index (stabilize P) hQ rfl _ he S₁ S₂, index_stabilize, hi]

end Step

end TopComb.MiddleDimension
