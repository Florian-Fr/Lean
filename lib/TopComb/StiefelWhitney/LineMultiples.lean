module

public import TopComb.Cohomology.DoubleCover.Associated
public import TopComb.Index.GroupGenusCompact
public import TopComb.Index.GroupGenusZ2
public import TopComb.StiefelWhitney.Multiples
public import TopComb.StiefelWhitney.RepresentationBundle

/-!
# Flat bundles that are multiples of a line bundle

Let a finite group `G` act freely on a compact Hausdorff space `P` with orbit space `Y`, let
`ρ` be an orthogonal representation of `G` on `U`, and `ε : G → {±1}` a homomorphism with associated
line bundle `λ` over `Y`. A continuous family of linear isomorphisms `T_x : U → V`, `x ∈ P`, with
`T_{gx} ρ_g = ε(g) T_x` is an isomorphism of `P ×_G U` with the multiple `n λ`, `n = dim U`.

* `RepresentationBundle.sw_eq_choose_smul`: then `w_i(P ×_G U) = C(n, i) w₁(λ)ⁱ`;
* `RepresentationBundle.mono_w₁_eq_zero_of_fixed`: if in addition `ρ` fixes the vectors of a
  subspace of dimension `k + 1`, then `w₁(λ)ⁱ = 0` for every `i ≥ n - k` with odd `C(n, i)`.
-/

@[expose] public section

noncomputable section

open Module Metric Topology MulAction
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover

namespace TopComb.RepresentationBundle

variable {G P Y U V W : Type} [Group G] [Finite G] [TopologicalSpace P] [CompactSpace P]
  [T2Space P] [MulAction G P] [ContinuousConstSMul G P] [TopologicalSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [Nontrivial U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {q : C(P, Y)} (hq : IsQuotientCoveringMap q G) (ε : G →* ℤˣ) (ρ : G →* (U ≃ₗᵢ[ℝ] U))

/-- The linear map `v ↦ (⟨e₁, v⟩ w, …, ⟨e_n, v⟩ w)` for the standard orthonormal basis of `V`. -/
def tensorLine (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (w : W) : V →ₗ[ℝ] PiLp 2 (fun _ : Fin (finrank ℝ V) => W) where
  toFun v := WithLp.toLp 2 fun i => ⟪stdOrthonormalBasis ℝ V i, v⟫ • w
  map_add' v v' := by
    ext i
    change ⟪_, v + v'⟫ • w = ⟪_, v⟫ • w + ⟪_, v'⟫ • w
    rw [inner_add_right, add_smul]
  map_smul' c v := by
    ext i
    change ⟪_, c • v⟫ • w = c • ⟪_, v⟫ • w
    rw [inner_smul_right, mul_smul]

omit [FiniteDimensional ℝ W] in
@[simp] theorem tensorLine_apply (w : W) (v : V) (i : Fin (finrank ℝ V)) :
    tensorLine V w v i = ⟪stdOrthonormalBasis ℝ V i, v⟫ • w := rfl

omit [FiniteDimensional ℝ W] in
theorem tensorLine_injective {w : W} (hw : w ≠ 0) : Function.Injective (tensorLine V w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine (stdOrthonormalBasis ℝ V).repr.map_eq_zero_iff.1 (PiLp.ext fun i => ?_)
  have h := congrArg (fun x : PiLp 2 (fun _ : Fin (finrank ℝ V) => W) => x i) hv
  rw [OrthonormalBasis.repr_apply_apply]
  exact (smul_eq_zero.1 h).resolve_right hw

/-- **The classes of a multiple of a line bundle.** If linear isomorphisms `T_x : U → V` satisfy
`T_{gx} ρ_g = ε(g) T_x`, then `P ×_G U` is a multiple of the line bundle of the double cover of
`ε`, and its classes are `C(n, i) w₁ⁱ`. -/
theorem sw_eq_choose_smul (hUV : finrank ℝ U = finrank ℝ V) (T : C(P, U →L[ℝ] V))
    (hT : ∀ x, Function.Injective (T x))
    (hG : ∀ (g : G) x u, T (g • x) (ρ g u) = ((ε g : ℤ) : ℝ) • T x u) (i : ℕ) :
    sw ρ hq i = ((finrank ℝ U).choose i : F) •
      mono (w₁ (AssociatedCover.isQuotientCoveringMap_toBase ε hq)) i := by
  have hX := AssociatedCover.isQuotientCoveringMap_toBase ε hq
  have := AssociatedCover.isCancelSMul ε hq
  obtain ⟨d, hd⟩ := GroupGenus.exists_genusLE_of_free (G := ℤˣ) (X := AssociatedCover P ε)
    fun g x h => IsCancelSMul.eq_one_of_smul h
  obtain ⟨f, hf, hodd⟩ :=
    GroupGenus.genusLE_z2_succ_iff.mp (hd.mono d.le_succ)
  let B := (ProjectionBundle.lineBundle hX f hf hodd).copies (finrank ℝ V)
  have h1 := ProjectionBundle.hasRank_lineBundle hX f hf hodd
  have hr : B.HasRank (finrank ℝ V * 1) := h1.copies (finrank ℝ V)
  let a : P → AssociatedCover P ε := fun x => AssociatedCover.mk ε ((x, 1) : P × ℤˣ)
  have ha : Continuous a := (AssociatedCover.mk ε).continuous.comp (Continuous.prodMk_left 1)
  have hag (g : G) (x : P) : f (a (g • x)) = ((ε g : ℤ) : ℝ) • f (a x) := by
    have h : a (g • x) = ε g • a x := by
      have h' : ((g • x, 1) : P × ℤˣ) = (g • x, ε g * (ε g * 1)) :=
        Prod.ext rfl (by rw [mul_one, Int.units_mul_self])
      exact (congrArg (AssociatedCover.mk ε) h').trans
        (AssociatedCover.mk_smul ε g ((x, ε g * 1) : P × ℤˣ))
    rw [h]
    rcases Int.units_eq_one_or (ε g) with h | h
    · rw [h, one_smul]
      simp
    · rw [h, hodd]
      simp
  have hc (u : U) (i : Fin (finrank ℝ V)) :
      Continuous fun x => ⟪stdOrthonormalBasis ℝ V i, T x u⟫ :=
    continuous_const.inner (T.continuous.clm_apply continuous_const)
  let S : C(P, U →L[ℝ] PiLp 2 (fun _ : Fin (finrank ℝ V) => EuclideanSpace ℝ (Fin (d + 1)))) :=
    ⟨fun x => LinearMap.toContinuousLinearMap ((tensorLine V (f (a x))).comp (T x).toLinearMap),
      continuous_clm_apply.2 fun u => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (hc u i).smul (f.continuous.comp ha))⟩
  have hS (x : P) (u : U) : S x u = tensorLine V (f (a x)) (T x u) := rfl
  have hne (x : P) : f (a x) ≠ 0 := norm_ne_zero_iff.1 (by rw [hf]; exact one_ne_zero)
  have h2 := sw_eq_of_frame ρ hq hr (by rw [hUV, mul_one]) S
    (fun x => (tensorLine_injective (hne x)).comp (hT x)) (fun x u => by
      refine ProjectionBundle.mem_fiber_copies.2 fun i => ?_
      have h3 := ProjectionBundle.fiber_lineBundle hX f hf hodd (a x)
      change (tensorLine V (f (a x)) (T x u)) i ∈
        (ProjectionBundle.lineBundle hX f hf hodd).fiber (AssociatedCover.toBase ε hq (a x))
      rw [h3, tensorLine_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) (fun g x u => by
      rw [hS, hS, hG, hag]
      ext1 i
      rw [tensorLine_apply, tensorLine_apply, inner_smul_right, smul_smul, mul_right_comm,
        mul_smul]
      rcases Int.units_eq_one_or (ε g) with h | h
      · rw [h]; simp
      · rw [h]; simp) i
  rw [h2, h1.sw_copies_line, ProjectionBundle.sw_lineBundle, hUV]

/-- **Multiples of a line bundle with sections.** In the situation of `sw_eq_choose_smul` suppose
that `ρ` fixes the vectors of a subspace of dimension `k + 1`. Then `w₁(λ)ⁱ = 0` for every
`i ≥ dim U - k` with odd binomial coefficient `C(dim U, i)`. -/
theorem mono_w₁_eq_zero_of_fixed (hUV : finrank ℝ U = finrank ℝ V) (T : C(P, U →L[ℝ] V))
    (hT : ∀ x, Function.Injective (T x))
    (hG : ∀ (g : G) x u, T (g • x) (ρ g u) = ((ε g : ℤ) : ℝ) • T x u) {k : ℕ}
    (L : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] U) (hL : ∀ g v, ρ g (L v) = L v) {i : ℕ}
    (hi : finrank ℝ U ≤ i + k) (hodd : Odd ((finrank ℝ U).choose i)) :
    mono (w₁ (AssociatedCover.isQuotientCoveringMap_toBase ε hq)) i = 0 := by
  have h := sw_eq_choose_smul hq ε ρ hUV T hT hG i
  rwa [sw_eq_zero_of_fixed ρ hq L hL hi, ZMod.natCast_eq_one_iff_odd.2 hodd, one_smul, eq_comm] at h

end TopComb.RepresentationBundle
