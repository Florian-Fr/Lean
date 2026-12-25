module

public import TopComb.Index.OrbitDegree.Model
public import TopComb.Dimension.EmptyInterior
public import TopComb.Dimension.Hausdorff
public import TopComb.Dimension.RetractExtension
public import TopComb.Dimension.Sphere

/-!
# Changing an equivariant map in a linear tube

Let `e : T → M` be a linear tube at a point `a` of a `G`-space, `G` finite. A map on `T × Y` with
compact support in `T` which is equivariant for the isotropy group of `a` extends by zero to a
`G`-equivariant map on `M × Y`. This is used to make an equivariant homotopy with values in an
orthogonal representation `V` nowhere zero on a given compact subset `C` of `T^K`, if the dimension
of `C × [0, 1]` is less than the dimension of `V^K`. This is the step from one orbit type to the
next in the proof of Theorem 3.1 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps* (pp. 48, 62–66).

* `TopComb.OrbitDegree.LinearTube.IsTube.exists_extension`: extension of a map by zero;
* `TopComb.OrbitDegree.exists_ne_zero_on`: removal of the zeros over a compact subset of `T^K`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction
open scoped unitInterval

namespace TopComb.OrbitDegree

variable {G M T V Y : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K : Subgroup G} {a : M} [TopologicalSpace Y]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- **Extension by zero from a linear tube.** A continuous map `δ` on `T × Y`, equivariant for the
isotropy group of `a` and zero outside a compact subset `B` of `T`, extends to a `G`-equivariant map
on `M × Y` which is zero outside the translates of the image of `B`. -/
theorem LinearTube.IsTube.exists_extension [Finite G] [T2Space M] [ContinuousConstSMul G M]
    {τ : LinearTube M T K a} (hτ : τ.IsTube) (δ : C(T × Y, V))
    (hδ : ∀ (k : K) t y, δ (τ.rep k t, y) = ρ k (δ (t, y))) {B : Set T}
    (hB : IsCompact B) (h0 : ∀ t ∉ B, ∀ y, δ (t, y) = 0) :
    ∃ Δ : C(M × Y, V), (∀ (g : G) x y, Δ (g • x, y) = ρ g (Δ (x, y))) ∧
      (∀ t y, Δ (τ.e t, y) = δ (t, y)) ∧
      ∀ x y, (∀ g : G, ∀ t ∈ B, x ≠ g • τ.e t) → Δ (x, y) = 0 := by
  classical
  have := Fintype.ofFinite G
  let j : T × Y → M × Y := Prod.map τ.e id
  have hj : IsOpenEmbedding j := τ.isOpenEmbedding.prodMap .id
  -- extension by zero over the slice
  let h : M × Y → V := Function.extend j δ fun _ => 0
  have hhe (t : T) (y : Y) : h (τ.e t, y) = δ (t, y) := hj.injective.extend_apply δ _ (t, y)
  have hh0 (x : M) (y : Y) (hx : x ∉ τ.e '' B) : h (x, y) = 0 := by
    by_cases hr : ∃ p, j p = (x, y)
    · obtain ⟨⟨t, y'⟩, hp⟩ := hr
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
      change h (τ.e t, y') = 0
      rw [hhe]
      exact h0 t (fun ht => hx ⟨t, ht, rfl⟩) y'
    · exact Function.extend_apply' δ _ _ hr
  have hhc : Continuous h := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    by_cases hx : x ∈ range τ.e
    · obtain ⟨t, rfl⟩ := hx
      refine (hj.continuousAt_iff (g := h) (x := (t, y))).mp ?_
      have : h ∘ j = δ := funext fun p => hhe p.1 p.2
      rw [this]
      exact δ.continuous.continuousAt
    · have hU : IsOpen {p : M × Y | p.1 ∉ τ.e '' B} :=
        (hB.image τ.e.continuous).isClosed.isOpen_compl.preimage continuous_fst
      refine (continuousAt_const (y := (0 : V))).congr ?_
      filter_upwards [hU.mem_nhds fun h' => hx (image_subset_range _ _ h')] with p hp
      exact (hh0 p.1 p.2 hp).symm
  -- the average over the group
  let c : ℝ := (Fintype.card (K) : ℝ)⁻¹
  let Δ : C(M × Y, V) := ⟨fun p => c • ∑ g : G, ρ g (h (g⁻¹ • p.1, p.2)), by
    refine continuous_const.smul (continuous_finsetSum _ fun g _ => (ρ g).continuous.comp
      (hhc.comp (((continuous_const_smul g⁻¹).comp continuous_fst).prodMk continuous_snd)))⟩
  refine ⟨Δ, fun g x y => ?_, fun t y => ?_, fun x y hx => ?_⟩
  · change c • _ = ρ g (c • _)
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun k => ?_
    rw [Equiv.coe_mulLeft, ← rep_mul_apply, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_smul]
  · change c • ∑ g : G, ρ g (h (g⁻¹ • τ.e t, y)) = _
    have h₁ (g : G) (hg : g ∉ K) : ρ g (h (g⁻¹ • τ.e t, y)) = 0 := by
      rw [hh0, map_zero]
      rintro ⟨t', -, ht'⟩
      exact hg (inv_mem_iff.mp (hτ _ _ _ ht'.symm))
    have h₂ (k : K) : ρ k (h ((k : G)⁻¹ • τ.e t, y)) = δ (t, y) := by
      have := τ.apply_smul k⁻¹ t
      rw [Subgroup.coe_inv] at this
      rw [← this, hhe, hδ, Subgroup.coe_inv, rep_apply_inv_self]
    have h₃ : ∑ g : G, ρ g (h (g⁻¹ • τ.e t, y)) =
        ∑ k : K, ρ k (h ((k : G)⁻¹ • τ.e t, y)) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ K),
        Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ K)) fun g hg =>
          h₁ g (Finset.mem_filter.mp hg).2, add_zero]
      exact Finset.sum_subtype _ (by simp) _
    rw [h₃, Finset.sum_congr rfl fun k _ => h₂ k, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
        Fintype.card_ne_zero), one_smul]
  · change c • ∑ g : G, ρ g (h (g⁻¹ • x, y)) = 0
    rw [Finset.sum_eq_zero, smul_zero]
    intro g _
    rw [hh0, map_zero]
    rintro ⟨t, ht, h'⟩
    exact hx g t ht (by rw [h', smul_inv_smul])

section Fixed

variable [FiniteDimensional ℝ T] [FiniteDimensional ℝ V]

/-- The orthogonal projection to the directions along the fixed set. -/
def LinearTube.proj (τ : LinearTube M T K a) : T →L[ℝ] τ.fix := τ.fix.orthogonalProjectionOnto

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
@[simp] theorem LinearTube.proj_coe (τ : LinearTube M T K a) (u : τ.fix) : τ.proj u = u :=
  τ.fix.orthogonalProjectionOnto_mem_subspace_eq_self u

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem LinearTube.proj_rep (τ : LinearTube M T K a) (k : K) (t : T) :
    τ.proj (τ.rep k t) = τ.proj t :=
  Subtype.ext (starProjection_rep (ρ := τ.rep) (Subgroup.mem_top k) t)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem LinearTube.norm_proj_le (τ : LinearTube M T K a) (t : T) : ‖τ.proj t‖ ≤ ‖t‖ :=
  τ.fix.norm_orthogonalProjectionOnto_apply_le t

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] in
/-- An equivariant map takes the points of the tube which are fixed by the isotropy group of the
centre to vectors which are fixed by this group. -/
theorem LinearTube.apply_e_mem (τ : LinearTube M T K a) {F : C(M × Y, V)}
    (hF : ∀ (g : G) x y, F (g • x, y) = ρ g (F (x, y))) (u : τ.fix) (y : Y) :
    F (τ.e u, y) ∈ fixedVec ρ (K) := fun k hk => by
  rw [← hF, ← τ.apply_smul ⟨k, hk⟩, LinearTube.mem_fix.mp u.2]

/-- The restriction of an equivariant map to the points of the tube which are fixed by the isotropy
group of the centre. -/
def LinearTube.fixMap (τ : LinearTube M T K a) (F : C(M × Y, V))
    (hF : ∀ (g : G) x y, F (g • x, y) = ρ g (F (x, y))) :
    C(τ.fix × Y, fixedVec ρ (K)) where
  toFun p := ⟨F (τ.e p.1, p.2), τ.apply_e_mem hF p.1 p.2⟩
  continuous_toFun := by fun_prop

/-- **Removal of zeros over a compact set of fixed points.** Let `F` be an equivariant homotopy with
values in `V` which is nowhere zero on the ends and on a closed invariant set `N`, and let `C` be a
compact subset of the fixed directions `T^K` of a tube such that the dimension of `C × [0, 1]` is
less than that of `V^K`. If the points of `N` near the centre lie in `T^K`, the homotopy can be
changed outside `N` and the ends so that it has no zeros over `C`. -/
theorem exists_ne_zero_on [Finite G] [T2Space M] [ContinuousConstSMul G M]
    {τ : LinearTube M T K a} (hτ : τ.IsTube) {F : C(M × I, V)}
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) (h0 : ∀ x, F (x, 0) ≠ 0)
    (h1 : ∀ x, F (x, 1) ≠ 0) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (hFN : ∀ x ∈ N, ∀ s, F (x, s) ≠ 0) {R : ℝ} (hR : 0 < R)
    (hNR : ∀ t : T, ‖t‖ ≤ 2 * R → τ.e t ∈ N → t ∈ τ.fix) {C : Set τ.fix} (hC : IsCompact C)
    (hCR : ∀ u ∈ C, ‖u‖ ≤ R) {n : ℕ}
    (hd : HasCoveringDimLE (C ×ˢ (univ : Set I) : Set (τ.fix × I)) n)
    (hn : n < finrank ℝ (fixedVec ρ (K))) :
    ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
      (∀ x, F' (x, 0) = F (x, 0)) ∧ (∀ x, F' (x, 1) = F (x, 1)) ∧
      (∀ x ∈ N, ∀ s, F' (x, s) = F (x, s)) ∧ ∀ u ∈ C, ∀ s, F' (τ.e u, s) ≠ 0 := by
  classical
  let W := fixedVec ρ (K)
  let f : C(τ.fix × I, W) := τ.fixMap F hF
  let S : Set (τ.fix × I) := C ×ˢ univ
  have hS : IsCompact S := hC.prod isCompact_univ
  let A : Set (τ.fix × I) := {p | τ.e p.1 ∈ N ∨ p.2 = 0 ∨ p.2 = 1}
  have hA : IsClosed A := (hN.preimage (by fun_prop)).union
    ((isClosed_singleton.preimage continuous_snd).union
      (isClosed_singleton.preimage continuous_snd))
  have hfA (p) (hp : p ∈ A) : f p ≠ 0 := by
    obtain ⟨u, s⟩ := p
    intro h
    have h' : F (τ.e u, s) = 0 := congrArg Subtype.val h
    rcases hp with hp | rfl | rfl
    exacts [hFN _ hp _ h', h0 _ h', h1 _ h']
  -- extend the direction of `f` over `C × [0, 1]`
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let A' : Set S := Subtype.val ⁻¹' A
  let φ : C(A', sphere (0 : W) 1) := ⟨fun p => ⟨NormedSpace.normalize (f p.1.1),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hfA _ p.2))⟩, by
      refine Continuous.subtype_mk ?_ _
      have hc : Continuous fun p : A' => f p.1.1 := by fun_prop
      exact (hc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hfA _ p.2)).smul hc⟩
  obtain ⟨Φ, hΦ⟩ := exists_extension_of_hasCoveringDimLE_of_isEuclideanNeighborhoodRetract hd
    (isEuclideanNeighborhoodRetract_sphere W (Nat.zero_lt_of_lt hn))
    (isConnBelow_sphere_of_finrank hn)
    (hA.preimage continuous_subtype_val) φ
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq hS.isClosed
    (⟨fun p => (Φ p : W), by fun_prop⟩ : C(S, W))
  have hΨS (p) (hp : p ∈ S) : ‖Ψ p‖ = 1 := by
    have : Ψ p = Φ ⟨p, hp⟩ := congrArg (fun f => f ⟨p, hp⟩) hΨ
    rw [this]
    exact mem_sphere_zero_iff_norm.mp (Φ ⟨p, hp⟩).2
  have hΨA (p) (hp : p ∈ S) (hpA : p ∈ A) : Ψ p = NormedSpace.normalize (f p) := by
    have : Ψ p = Φ ⟨p, hp⟩ := congrArg (fun f => f ⟨p, hp⟩) hΨ
    rw [this]
    exact congrArg Subtype.val (hΦ ⟨⟨p, hp⟩, hpA⟩)
  -- a lower bound for `f` on `A ∩ S`
  obtain ⟨η, hη, hηA⟩ : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ S ∩ A, η ≤ ‖f p‖ := by
    rcases (S ∩ A).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hm⟩ := (hS.inter_right hA).exists_isMinOn h f.continuous.norm.continuousOn
      exact ⟨‖f x‖, norm_pos_iff.mpr (hfA x hx.2), fun y hy => hm hy⟩
  -- the difference to the extension, on the fixed directions
  let h (p : τ.fix × I) : W := max ‖f p‖ η • Ψ p - f p
  have hh : Continuous h := by fun_prop
  have hhA (p) (hp : p ∈ S ∩ A) : h p = 0 := by
    simp only [h]
    rw [max_eq_left (hηA p hp), hΨA p hp.1 hp.2, NormedSpace.norm_smul_normalize, sub_self]
  let j := S.indicator h
  have hjA (p) (hp : p ∈ A) : j p = 0 := by
    by_cases hS : p ∈ S
    · exact (indicator_of_mem hS _).trans (hhA p ⟨hS, hp⟩)
    · exact indicator_of_notMem hS _
  have hj : ContinuousOn j (S ∪ A) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS.isClosed hA
    · exact hh.continuousOn.congr fun p hp => indicator_of_mem hp _
    · exact (continuousOn_const (c := (0 : W))).congr hjA
  obtain ⟨δ₁, hδ₁⟩ := ContinuousMap.exists_restrict_eq (hS.isClosed.union hA)
    (⟨(S ∪ A).domRestrict j, hj.domRestrict⟩ : C((S ∪ A : Set _), W))
  have hδ₁' (p) (hp : p ∈ S ∪ A) : δ₁ p = j p := congrArg (fun f => f ⟨p, hp⟩) hδ₁
  -- cut off in the tube
  let χ (t : T) : ℝ := max 0 (min 1 (2 - ‖t‖ / R))
  let δ : C(T × I, V) := ⟨fun p => χ p.1 • (δ₁ (τ.proj p.1, p.2) : V), by fun_prop⟩
  have hδu (u : τ.fix) (s : I) : δ (u, s) = χ u • (δ₁ (u, s) : V) := by
    change χ u • (δ₁ (τ.proj u, s) : V) = _
    rw [τ.proj_coe]
  obtain ⟨Δ, hΔ, hΔe, hΔ0⟩ := hτ.exists_extension (ρ := ρ) δ (fun k t s => by
      change χ _ • (δ₁ (τ.proj _, s) : V) = ρ k (χ t • (δ₁ (τ.proj t, s) : V))
      rw [τ.proj_rep, map_smul, (δ₁ (τ.proj t, s)).2 k k.2]
      simp only [χ, LinearIsometryEquiv.norm_map])
    (isCompact_closedBall (0 : T) (2 * R)) fun t ht s => by
      have hχ : χ t = 0 := by
        rw [mem_closedBall_zero_iff, not_le, ← lt_div_iff₀ hR] at ht
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      change χ t • (δ₁ (τ.proj t, s) : V) = 0
      rw [hχ, zero_smul]
  -- the correction vanishes on `N` and on the ends
  have hzero (x : M) (s : I) (hx : x ∈ N ∨ s = 0 ∨ s = 1) : Δ (x, s) = 0 := by
    by_cases hB : ∃ g : G, ∃ t ∈ closedBall (0 : T) (2 * R), x = g • τ.e t
    · obtain ⟨g, t, ht, rfl⟩ := hB
      rw [hΔ, hΔe]
      suffices δ (t, s) = 0 by rw [this, map_zero]
      rcases hx with hx | hx
      · have hx' : τ.e t ∈ N := by simpa using hNi g⁻¹ _ hx
        have ht' : t ∈ τ.fix := hNR t (mem_closedBall_zero_iff.mp ht) hx'
        change δ (((⟨t, ht'⟩ : τ.fix) : T), s) = 0
        rw [hδu, hδ₁' _ (Or.inr (Or.inl hx')), hjA _ (Or.inl hx'), ZeroMemClass.coe_zero,
          smul_zero]
      · change χ t • (δ₁ (τ.proj t, s) : V) = 0
        rw [hδ₁' _ (Or.inr (Or.inr hx)), hjA _ (Or.inr hx), ZeroMemClass.coe_zero, smul_zero]
    · push Not at hB
      exact hΔ0 x s hB
  refine ⟨F + Δ, fun g x s => ?_, fun x => ?_, fun x => ?_, fun x hx s => ?_, fun u hu s => ?_⟩
  · rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hF, hΔ, map_add]
  · rw [ContinuousMap.add_apply, hzero x 0 (Or.inr (Or.inl rfl)), add_zero]
  · rw [ContinuousMap.add_apply, hzero x 1 (Or.inr (Or.inr rfl)), add_zero]
  · rw [ContinuousMap.add_apply, hzero x s (Or.inl hx), add_zero]
  · have hu' : (u, s) ∈ S := ⟨hu, mem_univ _⟩
    have hχ : χ u = 1 := by
      have : ‖(u : T)‖ / R ≤ 1 := (div_le_one hR).mpr (hCR u hu)
      simp only [χ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hju : j (u, s) = h (u, s) := indicator_of_mem hu' _
    have h₁ : (F + Δ) (τ.e u, s) = ((max ‖f (u, s)‖ η • Ψ (u, s) : W) : V) := by
      rw [ContinuousMap.add_apply, hΔe, hδu, hχ, one_smul, hδ₁' _ (Or.inl hu'), hju]
      change (f (u, s) : V) + ((max ‖f (u, s)‖ η • Ψ (u, s) - f (u, s) : W) : V) = _
      rw [Submodule.coe_sub, add_sub_cancel]
    rw [h₁, ne_eq, ZeroMemClass.coe_eq_zero, smul_eq_zero, not_or]
    refine ⟨(lt_max_of_lt_right hη).ne', fun h => ?_⟩
    have := hΨS _ hu'
    rw [h, norm_zero] at this
    exact zero_ne_one this

end Fixed

end TopComb.OrbitDegree
