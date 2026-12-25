module

public import TopComb.Index.OrbitDegree.LocalChange

/-!
# Equivariant maps with values in prescribed subspaces

Let a finite group `Γ` act on a space `X` and by linear isometries on a vector space `W`, and let a
subspace `C x` of `W` be given for each point `x` of `X`, such that `γ` maps `C x` to `C (γ x)`.
This module considers equivariant maps `F` from `X × Y` to `W` with `F (x, y) ∈ C x`. If `X` is the
fixed set `M^T` of a maximal torus `T` of a compact Lie group `G` and `Γ` is its Weyl group, the
restrictions of the `G`-equivariant maps to `M^T` have this property for the subspaces
`C x = V^{G_x}`, although the isotropy groups of the Weyl group do not determine `G_x`.

In a linear chart `S → X` at a point `a` the subspace `P` of `S` denotes the directions in which
`C x` is equal to `C a`.

* `TopComb.OrbitDegreeMaximalRank.IsAdmissible`: the equivariant maps with values in the subspaces;
* `TopComb.OrbitDegreeMaximalRank.Directions`: the properties of the subspace `P`;
* `TopComb.OrbitDegreeMaximalRank.exists_ne_zero_on`: removal of the zeros over a compact subset
  of `P`.

The proof of the last statement is that of the corresponding result for the isotropy groups of a
finite group in `TopComb.Index.OrbitDegree.TubeExtension`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree

local notation "I" => unitInterval

section Projection

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (P : Submodule ℝ S)

/-- The orthogonal projection to a subspace. -/
def proj : S →L[ℝ] P := P.orthogonalProjectionOnto

@[simp] theorem proj_coe (u : P) : proj P u = u := P.orthogonalProjectionOnto_mem_subspace_eq_self u

theorem proj_isometry {l : S ≃ₗᵢ[ℝ] S} (hl : ∀ u ∈ P, l u = u) (t : S) :
    proj P (l t) = proj P t := by
  refine Subtype.ext (P.eq_starProjection_of_mem_of_inner_eq_zero (proj P t).2 fun w hw => ?_)
  have h₁ : l t - proj P t = l (t - proj P t) := by rw [map_sub, hl _ (proj P t).2]
  rw [h₁]
  conv_lhs => rw [← hl w hw]
  rw [LinearIsometryEquiv.inner_map_map]
  exact P.starProjection_inner_eq_zero t w hw

end Projection

variable {Γ X S W Y : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {K : Subgroup Γ} {a : X} [TopologicalSpace Y]

/-- **Admissible maps**: equivariant maps `F` from `X × Y` to `W` with `F (x, y)` in the subspace
`C x`. -/
structure IsAdmissible (σ : Γ →* (W ≃ₗᵢ[ℝ] W)) (C : X → Submodule ℝ W) (F : C(X × Y, W)) :
    Prop where
  smul : ∀ (g : Γ) x y, F (g • x, y) = σ g (F (x, y))
  mem : ∀ x y, F (x, y) ∈ C x

/-- **The directions along a stratum.** The subspace `P` of the linear chart `τ` at `a` is fixed by
the group of the chart, the subspaces `C x` contain `C a` for all points of the chart and are equal
to `C a` along `P`. -/
structure Directions (σ : Γ →* (W ≃ₗᵢ[ℝ] W)) (C : X → Submodule ℝ W) (τ : LinearTube X S K a)
    (P : Submodule ℝ S) : Prop where
  smul_mem : ∀ (g : Γ) (x : X), ∀ v ∈ C x, σ g v ∈ C (g • x)
  rep_eq : ∀ (k : K), ∀ u ∈ P, τ.rep k u = u
  le : ∀ t, C a ≤ C (τ.e t)
  eq : ∀ u ∈ P, C (τ.e u) = C a
  apply_eq : ∀ (k : K), ∀ v ∈ C a, σ k v = v

variable {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {C : X → Submodule ℝ W} {τ : LinearTube X S K a}
  {P : Submodule ℝ S}

theorem Directions.proj_rep [FiniteDimensional ℝ S] (hP : Directions σ C τ P) (k : K) (t : S) :
    proj P (τ.rep k t) = proj P t :=
  proj_isometry P (hP.rep_eq k) t

/-- **Extension by zero from a linear tube** for maps with values in the subspaces. -/
theorem exists_admissible_extension [Finite Γ] [T2Space X] [ContinuousConstSMul Γ X]
    (hτ : τ.IsTube) (hC : ∀ (g : Γ) (x : X), ∀ v ∈ C x, σ g v ∈ C (g • x)) (δ : C(S × Y, W))
    (hδ : ∀ (k : K) t y, δ (τ.rep k t, y) = σ k (δ (t, y))) (hδC : ∀ t y, δ (t, y) ∈ C (τ.e t))
    {B : Set S} (hB : IsCompact B) (h0 : ∀ t ∉ B, ∀ y, δ (t, y) = 0) :
    ∃ Δ : C(X × Y, W), IsAdmissible σ C Δ ∧ (∀ t y, Δ (τ.e t, y) = δ (t, y)) ∧
      ∀ x y, (∀ g : Γ, ∀ t ∈ B, x ≠ g • τ.e t) → Δ (x, y) = 0 := by
  obtain ⟨Δ, h₁, h₂, h₃⟩ := hτ.exists_extension (ρ := σ) δ hδ hB h0
  refine ⟨Δ, ⟨h₁, fun x y => ?_⟩, h₂, h₃⟩
  by_cases h : ∃ (g : Γ) (t : S), t ∈ B ∧ x = g • τ.e t
  · obtain ⟨g, t, -, rfl⟩ := h
    rw [h₁, h₂]
    exact hC g _ _ (hδC t y)
  · push Not at h
    rw [h₃ x y h]
    exact zero_mem _

theorem IsAdmissible.add {F F' : C(X × Y, W)} (h : IsAdmissible σ C F) (h' : IsAdmissible σ C F') :
    IsAdmissible σ C (F + F') :=
  ⟨fun g x y => by
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, h.smul, h'.smul, map_add],
    fun x y => add_mem (h.mem x y) (h'.mem x y)⟩

/-- The restriction of an admissible map to the directions along the stratum of the centre. -/
def Directions.map (hP : Directions σ C τ P) {F : C(X × Y, W)} (hF : IsAdmissible σ C F) :
    C(P × Y, C a) where
  toFun p := ⟨F (τ.e p.1, p.2), (hP.eq p.1 p.1.2).le (hF.mem _ _)⟩
  continuous_toFun := by fun_prop

variable [FiniteDimensional ℝ S] [FiniteDimensional ℝ W]

/-- **Removal of zeros over a compact set of a stratum.** Let `F` be an admissible homotopy which is
nowhere zero on the ends and on a closed invariant set `N`, and let `B` be a compact subset of the
directions `P` along the stratum of `a` such that the dimension of `B × [0, 1]` is less than that of
`C a`. If the points of `N` near the centre lie in `P`, the homotopy can be changed outside `N` and
the ends so that it has no zeros over `B`. -/
theorem exists_ne_zero_on [Finite Γ] [T2Space X] [ContinuousConstSMul Γ X] (hτ : τ.IsTube)
    (hP : Directions σ C τ P) {F : C(X × I, W)} (hF : IsAdmissible σ C F)
    (h0 : ∀ x, F (x, 0) ≠ 0)
    (h1 : ∀ x, F (x, 1) ≠ 0) {N : Set X} (hN : IsClosed N) (hNi : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N)
    (hFN : ∀ x ∈ N, ∀ s, F (x, s) ≠ 0) {R : ℝ} (hR : 0 < R)
    (hNR : ∀ t : S, ‖t‖ ≤ 2 * R → τ.e t ∈ N → t ∈ P) {B : Set P} (hB : IsCompact B)
    (hBR : ∀ u ∈ B, ‖u‖ ≤ R) {n : ℕ}
    (hd : HasCoveringDimLE (B ×ˢ (univ : Set I) : Set (P × I)) n) (hn : n < finrank ℝ (C a)) :
    ∃ F' : C(X × I, W), IsAdmissible σ C F' ∧
      (∀ x, F' (x, 0) = F (x, 0)) ∧ (∀ x, F' (x, 1) = F (x, 1)) ∧
      (∀ x ∈ N, ∀ s, F' (x, s) = F (x, s)) ∧ ∀ u ∈ B, ∀ s, F' (τ.e u, s) ≠ 0 := by
  classical
  let E := C a
  let f : C(P × I, E) := hP.map hF
  let D : Set (P × I) := B ×ˢ univ
  have hD : IsCompact D := hB.prod isCompact_univ
  let A : Set (P × I) := {p | τ.e p.1 ∈ N ∨ p.2 = 0 ∨ p.2 = 1}
  have hA : IsClosed A := (hN.preimage (by fun_prop)).union
    ((isClosed_singleton.preimage continuous_snd).union
      (isClosed_singleton.preimage continuous_snd))
  have hfA (p) (hp : p ∈ A) : f p ≠ 0 := by
    obtain ⟨u, s⟩ := p
    intro h
    have h' : F (τ.e u, s) = 0 := congrArg Subtype.val h
    rcases hp with hp | rfl | rfl
    exacts [hFN _ hp _ h', h0 _ h', h1 _ h']
  -- extend the direction of `f` over `B × [0, 1]`
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let A' : Set D := Subtype.val ⁻¹' A
  let φ : C(A', sphere (0 : E) 1) := ⟨fun p => ⟨NormedSpace.normalize (f p.1.1),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hfA _ p.2))⟩, by
      refine Continuous.subtype_mk ?_ _
      have hc : Continuous fun p : A' => f p.1.1 := by fun_prop
      exact (hc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hfA _ p.2)).smul hc⟩
  obtain ⟨Φ, hΦ⟩ := exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hd
    (isEuclideanNeighborhoodRetract_sphere E (Nat.zero_lt_of_lt hn))
    (isConnBelow_sphere_of_finrank hn)
    (hA.preimage continuous_subtype_val) φ
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq hD.isClosed
    (⟨fun p => (Φ p : E), by fun_prop⟩ : C(D, E))
  have hΨS (p) (hp : p ∈ D) : ‖Ψ p‖ = 1 := by
    have : Ψ p = Φ ⟨p, hp⟩ := congrArg (fun f => f ⟨p, hp⟩) hΨ
    rw [this]
    exact mem_sphere_zero_iff_norm.mp (Φ ⟨p, hp⟩).2
  have hΨA (p) (hp : p ∈ D) (hpA : p ∈ A) : Ψ p = NormedSpace.normalize (f p) := by
    have : Ψ p = Φ ⟨p, hp⟩ := congrArg (fun f => f ⟨p, hp⟩) hΨ
    rw [this]
    exact congrArg Subtype.val (hΦ ⟨⟨p, hp⟩, hpA⟩)
  -- a lower bound for `f` on `A ∩ D`
  obtain ⟨η, hη, hηA⟩ : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ D ∩ A, η ≤ ‖f p‖ := by
    rcases (D ∩ A).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hm⟩ := (hD.inter_right hA).exists_isMinOn h f.continuous.norm.continuousOn
      exact ⟨‖f x‖, norm_pos_iff.mpr (hfA x hx.2), fun y hy => hm hy⟩
  -- the difference to the extension, on the fixed directions
  let h (p : P × I) : E := max ‖f p‖ η • Ψ p - f p
  have hh : Continuous h := by fun_prop
  have hhA (p) (hp : p ∈ D ∩ A) : h p = 0 := by
    simp only [h]
    rw [max_eq_left (hηA p hp), hΨA p hp.1 hp.2, NormedSpace.norm_smul_normalize, sub_self]
  let j := D.indicator h
  have hjA (p) (hp : p ∈ A) : j p = 0 := by
    by_cases hD : p ∈ D
    · exact (indicator_of_mem hD _).trans (hhA p ⟨hD, hp⟩)
    · exact indicator_of_notMem hD _
  have hj : ContinuousOn j (D ∪ A) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hD.isClosed hA
    · exact hh.continuousOn.congr fun p hp => indicator_of_mem hp _
    · exact (continuousOn_const (c := (0 : E))).congr hjA
  obtain ⟨δ₁, hδ₁⟩ := ContinuousMap.exists_restrict_eq (hD.isClosed.union hA)
    (⟨(D ∪ A).domRestrict j, hj.domRestrict⟩ : C((D ∪ A : Set _), E))
  have hδ₁' (p) (hp : p ∈ D ∪ A) : δ₁ p = j p := congrArg (fun f => f ⟨p, hp⟩) hδ₁
  -- cut off in the tube
  let χ (t : S) : ℝ := max 0 (min 1 (2 - ‖t‖ / R))
  let δ : C(S × I, W) := ⟨fun p => χ p.1 • (δ₁ (proj P p.1, p.2) : W), by fun_prop⟩
  have hδu (u : P) (s : I) : δ (u, s) = χ u • (δ₁ (u, s) : W) := by
    change χ u • (δ₁ (proj P u, s) : W) = _
    rw [proj_coe]
  obtain ⟨Δ, hΔ', hΔe, hΔ0⟩ := exists_admissible_extension hτ hP.smul_mem δ (fun k t s => by
      change χ _ • (δ₁ (proj P _, s) : W) = σ k (χ t • (δ₁ (proj P t, s) : W))
      rw [hP.proj_rep, map_smul, hP.apply_eq k _ (δ₁ (proj P t, s)).2]
      simp only [χ, LinearIsometryEquiv.norm_map])
    (fun t s => (C _).smul_mem _ (hP.le t (δ₁ (proj P t, s)).2))
    (isCompact_closedBall (0 : S) (2 * R)) fun t ht s => by
      have hχ : χ t = 0 := by
        rw [mem_closedBall_zero_iff, not_le, ← lt_div_iff₀ hR] at ht
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      change χ t • (δ₁ (proj P t, s) : W) = 0
      rw [hχ, zero_smul]
  have hΔ := hΔ'.smul
  -- the correction vanishes on `N` and on the ends
  have hzero (x : X) (s : I) (hx : x ∈ N ∨ s = 0 ∨ s = 1) : Δ (x, s) = 0 := by
    by_cases hB : ∃ g : Γ, ∃ t ∈ closedBall (0 : S) (2 * R), x = g • τ.e t
    · obtain ⟨g, t, ht, rfl⟩ := hB
      rw [hΔ, hΔe]
      suffices δ (t, s) = 0 by rw [this, map_zero]
      rcases hx with hx | hx
      · have hx' : τ.e t ∈ N := by simpa using hNi g⁻¹ _ hx
        have ht' : t ∈ P := hNR t (mem_closedBall_zero_iff.mp ht) hx'
        change δ (((⟨t, ht'⟩ : P) : S), s) = 0
        rw [hδu, hδ₁' _ (Or.inr (Or.inl hx')), hjA _ (Or.inl hx'), ZeroMemClass.coe_zero,
          smul_zero]
      · change χ t • (δ₁ (proj P t, s) : W) = 0
        rw [hδ₁' _ (Or.inr (Or.inr hx)), hjA _ (Or.inr hx), ZeroMemClass.coe_zero, smul_zero]
    · push Not at hB
      exact hΔ0 x s hB
  refine ⟨F + Δ, hF.add hΔ', fun x => ?_, fun x => ?_, fun x hx s => ?_, fun u hu s => ?_⟩
  · rw [ContinuousMap.add_apply, hzero x 0 (Or.inr (Or.inl rfl)), add_zero]
  · rw [ContinuousMap.add_apply, hzero x 1 (Or.inr (Or.inr rfl)), add_zero]
  · rw [ContinuousMap.add_apply, hzero x s (Or.inl hx), add_zero]
  · have hu' : (u, s) ∈ D := ⟨hu, mem_univ _⟩
    have hχ : χ u = 1 := by
      have : ‖(u : S)‖ / R ≤ 1 := (div_le_one hR).mpr (hBR u hu)
      simp only [χ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hju : j (u, s) = h (u, s) := indicator_of_mem hu' _
    have h₁ : (F + Δ) (τ.e u, s) = ((max ‖f (u, s)‖ η • Ψ (u, s) : E) : W) := by
      rw [ContinuousMap.add_apply, hΔe, hδu, hχ, one_smul, hδ₁' _ (Or.inl hu'), hju]
      change (f (u, s) : W) + ((max ‖f (u, s)‖ η • Ψ (u, s) - f (u, s) : E) : W) = _
      rw [Submodule.coe_sub, add_sub_cancel]
    rw [h₁, ne_eq, ZeroMemClass.coe_eq_zero, smul_eq_zero, not_or]
    refine ⟨(lt_max_of_lt_right hη).ne', fun h => ?_⟩
    have := hΨS _ hu'
    rw [h, norm_zero] at this
    exact zero_ne_one this

end TopComb.OrbitDegreeMaximalRank
