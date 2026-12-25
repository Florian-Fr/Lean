module

public import TopComb.CircleSigns.TangentTransport
public import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings
public import TopComb.TransformationGroups.SmoothActions.FixedPointLinearization
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homogeneity
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.Connected

@[expose] public section

/-!
# Framings on the complement of a point

Let `M` be a connected manifold whose tangent bundle is stably trivial on the complement of a point.

* `TopComb.CircleSigns.exists_tangentFraming_compl`: then it is stably trivial on the complement of
  every point;
* `exists_path_forall_smul_ne`: if the circle acts smoothly on `M` and `dim M ≥ 3`, then two
  different fixed points can be joined by a path which avoids some orbit.
-/

noncomputable section

open Module Set unitInterval Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TopComb.CircleSigns

section Framing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The tangent vectors of `M` at the points of an open subset `U` are tangent vectors of `U`, and
this identification is continuous. -/
theorem continuousOn_tangent_open {U : Opens M} {g : M → U} (hg : ∀ x ∈ U, (g x : M) = x) :
    ContinuousOn (fun a : TangentBundle J M ↦ tangentAt J (g a.1) a.2)
      {a | a.1 ∈ (U : Set M)} := by
  have : IsManifold J 1 M := .of_le (n := ∞) (by simp)
  have hgs (x : M) (hx : x ∈ U) : ContMDiffAt J J 1 g x := by
    refine (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).1 ?_
    exact contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun y ↦ Subtype.ext (hg y y.2))
  have h1 : ContMDiffOn J J 1 g U := fun x hx ↦ (hgs x hx).contMDiffWithinAt
  have h2 := h1.continuousOn_tangentMapWithin le_rfl U.isOpen.uniqueMDiffOn
  refine h2.congr fun a ha ↦ ?_
  have h3 : mfderiv J J g a.1 a.2 = a.2 := by
    have h4 := mfderiv_comp (I'' := J) a.1 (g := (Subtype.val : U → M))
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
      ((hgs a.1 ha).mdifferentiableAt one_ne_zero)
    have h5 : mfderiv J J ((Subtype.val : U → M) ∘ g) a.1 = mfderiv J J (id : M → M) a.1 := by
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [U.isOpen.mem_nhds ha] with y hy using hg y hy
    rw [h5, mfderiv_id, TauCeti.Manifold.mfderiv_subtype_val] at h4
    have h7 := (congrArg (fun T : E →L[ℝ] E ↦ T a.2) h4).symm
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv_apply («I» := J) (g a.1) _).symm.trans h7
  have h6 : mfderivWithin J J g U a.1 = mfderiv J J g a.1 :=
    mfderivWithin_of_isOpen U.isOpen ha
  change (⟨g a.1, a.2⟩ : TangentBundle J U) = ⟨g a.1, mfderivWithin J J g U a.1 a.2⟩
  rw [h6, h3]

/-- The pull-back of a framing over a set along a diffeomorphism. -/
def TangentFraming.comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {A : Set M}
    (θ : TangentFraming J A V W) (f : M ≃ₘ^∞⟮J, J⟯ M) :
    TangentFraming J (f ⁻¹' A) V W where
  toEquiv x := (LinearEquiv.ofBijective ((θ.toEquiv (f x) : E × V →ₗ[ℝ] W) ∘ₗ
    LinearMap.prodMap (show E →L[ℝ] E from mfderiv J J f x).toLinearMap LinearMap.id) (by
      have h1 : Function.Bijective (mfderiv J J f x) := by
        rw [← f.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact ContinuousLinearEquiv.bijective _
      exact (θ.toEquiv (f x)).bijective.comp
        (h1.prodMap Function.bijective_id))).toContinuousLinearEquiv
  continuousOn := by
    have : IsManifold J 1 M := .of_le (n := ∞) (by simp)
    have h1 : Continuous fun a : TangentBundle J M × V ↦ (tangentMap J J f a.1, a.2) :=
      ((f.contMDiff.continuous_tangentMap (by simp)).comp continuous_fst).prodMk continuous_snd
    exact θ.continuousOn.comp (s := {a : TangentBundle J M × V | a.1.proj ∈ f ⁻¹' A})
      h1.continuousOn fun a ha ↦ ha

end Framing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  [ConnectedSpace M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Framings on the complement of a point.** If the tangent bundle of a connected manifold is
stably trivial on the complement of one point, then on the complement of every point. -/
theorem exists_tangentFraming_compl {y₀ : M} {U : Opens M} (hU : (U : Set M) = {y₀}ᶜ)
    (h : HasFraming J U V W) (hne : ({y₀}ᶜ : Set M).Nonempty) (y₁ : M) :
    Nonempty (TangentFraming J ({y₁}ᶜ : Set M) V W) := by
  classical
  obtain ⟨θ, hθb, hθ⟩ := h
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ (U : Set M) := hU ▸ hne
  let g : M → U := fun x ↦ if h : x ∈ U then ⟨x, h⟩ else ⟨x₀, hx₀⟩
  have hg (x) (hx : x ∈ U) : (g x : M) = x := by simp only [g, dite_eq_left hx]
  let Θ : TangentFraming J (U : Set M) V W :=
    { toEquiv := fun x ↦ (LinearEquiv.ofBijective (θ (g x) : E × V →ₗ[ℝ] W)
        (hθb (g x))).toContinuousLinearEquiv
      continuousOn := by
        have h1 := ((continuousOn_tangent_open (J := J) hg).comp (s := {a : TangentBundle J M × V |
          a.1.proj ∈ (U : Set M)}) continuous_fst.continuousOn fun a ha ↦ ha).prodMk
            continuous_snd.continuousOn
        exact hθ.comp_continuousOn h1 }
  obtain ⟨Φ, -, -, -, hΦ⟩ := TauCeti.exists_diffeotopy_final_apply_eq 
    («I» := J) (n := ∞) (m := ⊤) le_top (by simp) y₁ y₀
  have h2 : (Φ.final : M → M) ⁻¹' (U : Set M) = {y₁}ᶜ := by
    rw [hU]
    ext x
    change Φ.final x ≠ y₀ ↔ x ≠ y₁
    rw [← hΦ]
    exact Φ.final.injective.ne_iff
  exact ⟨h2 ▸ Θ.comp Φ.final⟩

omit [IsManifold J ∞ M] [T2Space M] in
/-- The complement of a point in a connected manifold of dimension at least two is connected. -/
theorem isPathConnected_compl_point (J : ModelWithCorners ℝ E H) [J.Boundaryless]
    (hd : 2 ≤ finrank ℝ E) (p : M) : IsPathConnected ({p}ᶜ : Set M) := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank]
    exact_mod_cast hd
  let _ : ChartedSpace E H := J.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace E M := ChartedSpace.comp E H M
  exact TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank hrank (finite_singleton p)

/-- **Paths which avoid an orbit.** Let the circle act smoothly on a connected manifold of dimension
at least three. A fixed point can be joined with every other point by a path whose points are not on
the orbit of a suitable point. -/
theorem exists_path_forall_smul_ne [SecondCountableTopology M] [MulAction Circle M]
    [ContMDiffSMul (𝓡 1) J ∞ Circle M] (hd : 3 ≤ finrank ℝ E) {p p' : M} (hpp' : p ≠ p')
    {q : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : Fin q → ℤ} {e : ((Fin q → ℂ) × F) ≃L[ℝ] E}
    (he : IsWeightFrame J m p e) :
    ∃ (y₁ : M) (γ : I → M), Continuous γ ∧ γ 0 = p ∧ γ 1 = p' ∧ ∀ (c : Circle) s, c • γ s ≠ y₁ := by
  classical
  have : ContinuousSMul Circle M :=
    ⟨(ContMDiffSMul.contMDiff_smul : ContMDiff ((𝓡 1).prod J) J ∞
      fun a : Circle × M ↦ a.1 • a.2).continuous⟩
  obtain ⟨U, hpU, φ, hφ0, -, hφ, -⟩ :=
    exists_normalized_linearization (𝓡 1) (G := Circle) J p he.smul_eq
  let ψ : E → M := fun v ↦ (φ.symm v : M)
  have hψ : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψi : Function.Injective ψ := Subtype.val_injective.comp φ.symm.injective
  have hψ0 : ψ 0 = p := by
    change ((φ.symm 0 : U) : M) = p
    rw [← hφ0]
    exact congrArg Subtype.val (φ.symm_apply_apply _)
  have hψc (c : Circle) (v) : c • ψ (e v) =
      ψ (e (fun j ↦ ((c ^ m j : Circle) : ℂ) * v.1 j, v.2)) := by
    rw [← he.dAct_apply]
    exact (hφ c (e v)).symm
  -- two directions which are not on the same orbit
  obtain ⟨v, v₂, hv, hv₂⟩ : ∃ v v₂ : (Fin q → ℂ) × F, v ≠ 0 ∧ ∀ (c : Circle) (a ρ : ℝ), 0 ≤ a →
      0 < ρ → (fun j ↦ ((c ^ m j : Circle) : ℂ) * (a • v).1 j, (a • v).2) ≠ ρ • v₂ := by
    rcases (finrank ℝ F).eq_zero_or_pos with hF | hF
    · have h1 : finrank ℝ E = q * 2 := by
        rw [← e.toLinearEquiv.finrank_eq, finrank_prod, hF, finrank_pi_fintype]
        simp
      have hq : 1 < q := by omega
      refine ⟨(Pi.single ⟨0, by omega⟩ 1, 0), (Pi.single ⟨1, hq⟩ 1, 0), fun h ↦ ?_,
        fun c a ρ _ hρ h ↦ ?_⟩
      · simpa using congrFun (congrArg Prod.fst h) ⟨0, by omega⟩
      · have h2 := congrFun (congrArg Prod.fst h) ⟨1, hq⟩
        simp at h2
        exact hρ.ne (by exact_mod_cast h2)
    · have : Nontrivial F := finrank_pos_iff.1 hF
      obtain ⟨f, hf⟩ := exists_ne (0 : F)
      refine ⟨(0, f), (0, -f), fun h ↦ hf (congrArg Prod.snd h), fun c a ρ ha hρ h ↦ ?_⟩
      have h2 : a • f = ρ • -f := congrArg Prod.snd h
      have h3 : (a + ρ) • f = 0 := by rw [add_smul, h2, smul_neg, neg_add_cancel]
      exact (smul_ne_zero (by positivity) hf) h3
  -- a path from `p'` to a point of the chart which avoids `p`
  have hconn : IsPathConnected ({p}ᶜ : Set M) := isPathConnected_compl_point J (by omega) p
  have hψv : ψ (e v) ≠ p := fun h ↦ hv (by
    rw [← hψ0] at h
    simpa using hψi h)
  obtain ⟨δ, hδ⟩ := hconn.joinedIn _ hψv _ hpp'.symm
  let C : Set M := range fun a : Circle × I ↦ a.1 • δ a.2
  have hC : IsClosed C :=
    (isCompact_range (continuous_fst.smul (δ.continuous.comp continuous_snd))).isClosed
  have hpC : p ∉ C := by
    rintro ⟨⟨c, s⟩, h⟩
    refine hδ s ?_
    have h1 : c • δ s = p := h
    rw [mem_singleton_iff, ← he.smul_eq c⁻¹, ← h1, inv_smul_smul]
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ψ (ρ • e v₂) ∉ C := by
    have h1 : ContinuousAt (fun ρ : ℝ ↦ ψ (ρ • e v₂)) 0 := by fun_prop
    have h2 : ∀ᶠ ρ in nhds (0 : ℝ), ψ (ρ • e v₂) ∈ Cᶜ :=
      h1 (hC.isOpen_compl.mem_nhds (by simpa [hψ0] using hpC))
    obtain ⟨ρ, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ρ, h4, h3⟩
  let S : Set M := {x | ∀ c : Circle, c • x ≠ ψ (ρ • e v₂)}
  have h1 : JoinedIn S p (ψ (e v)) := by
    refine JoinedIn.ofLine (f := fun s ↦ ψ (s • e v)) (by fun_prop) (by simp [hψ0]) (by simp) ?_
    rintro _ ⟨s, hs, rfl⟩ c h
    dsimp only at h
    rw [← map_smul, hψc, ← map_smul] at h
    exact hv₂ c s ρ hs.1 hρ (e.injective (hψi h))
  have h2 : JoinedIn S (ψ (e v)) p' := ⟨δ, fun s c h ↦ hρC ⟨(c, s), h⟩⟩
  obtain ⟨γ, hγ⟩ := h1.trans h2
  exact ⟨_, γ, γ.continuous, γ.source, γ.target, fun c s ↦ hγ s c⟩

end TopComb.CircleSigns
