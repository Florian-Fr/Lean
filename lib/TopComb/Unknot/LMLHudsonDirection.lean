module

public import TopComb.PLMfd.SpherePathConnected
public import TopComb.Unknot.LMLHudsonMeridian
public import TopComb.PLTop.GenericCone

@[expose] public section

/-!
# An empty angular sector next to a straightened meridian

In coordinates with the meridian `D^(k+1) × 0`, the normal projection of two PL sheets has
dimension at most `k+p`. Enlarge each member of its finite affine cover to a linear subspace
through the origin. This costs at most one dimension. Hudson's inequality leaves room for an open
set of directions whose nonzero multiples all avoid both sheets, even arbitrarily near the origin.
-/

noncomputable section

open Set Metric TopComb Module TauCeti

namespace TopComb.MW.LML

/-- A finite affine cover of `D^(k+1) × S^(p−1)` by the coordinate faces of the sphere factor. -/
theorem dimLE_complementaryProduct (k p : ℕ) : DimLE (complementaryProduct k p) (k + p : ℕ) := by
  let E := (Fin (k + 1) → ℝ) × (Fin p → ℝ)
  have face (a : Fin p) (t : ℝ) : DimLE {z : E | z.2 a = t} (k + p : ℕ) := by
    let π := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) a).comp
      (LinearMap.snd ℝ (Fin (k + 1) → ℝ) (Fin p → ℝ))
    let z₀ : E := (0, Pi.single a t)
    refine dimLE_of_subset (P := AffineSubspace.mk' z₀ (LinearMap.ker π)) (fun z hz => ?_) ?_
    · change z ∈ AffineSubspace.mk' z₀ (LinearMap.ker π)
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
      change z.2 a - (Pi.single a t : Fin p → ℝ) a = 0
      rw [Pi.single_eq_same, sub_eq_zero]
      exact hz
    · have surj : Function.Surjective π := fun v => ⟨(0, Pi.single a v), Pi.single_eq_same _ _⟩
      have hr := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.2 surj, finrank_top, Module.finrank_self, Module.finrank_prod,
        Module.finrank_fin_fun, Module.finrank_fin_fun] at hr
      rw [AffineSubspace.direction_mk']
      exact_mod_cast (show finrank ℝ π.ker ≤ k + p by omega)
  have h := DimLE.biUnion finite_univ (fun z (_ : z ∈ (univ : Set (Fin p × Bool))) =>
    face z.1 (if z.2 then 1 else -1))
  refine h.mono (fun x hx => ?_) le_rfl
  obtain ⟨a, ha⟩ := (mem_sphere_iff_exists.1 hx.2).2
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 ha with h | h
  · exact mem_biUnion (mem_univ (a, true)) h
  · exact mem_biUnion (mem_univ (a, false)) h

/-- Dimension of a PL embedded complementary product in arbitrary coordinates. -/
theorem dimLE_complementaryProduct_image {k p : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} (i : PLEquiv (complementaryProduct k p) X) :
    DimLE X (k + p : ℕ) := by
  obtain ⟨f, _, hf, _, hfe, _⟩ := i.exists_maps
  have hc : IsCompact (complementaryProduct k p) :=
    (isCompact_closedBall 0 1).prod (isCompact_sphere 0 1)
  have h := SpherePath.dimLE_image (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hc)
    subset_rfl (dimLE_complementaryProduct k p)
  refine h.mono (fun y hy => ?_) le_rfl
  let z := i.toHomeomorph.symm ⟨y, hy⟩
  exact ⟨z, z.2, (hfe z).trans (congrArg Subtype.val (i.toHomeomorph.apply_symm_apply _))⟩

/-- The missing cone may be chosen to meet any prescribed nonempty open set. This permits
straightening its direction by a small shear of the normal cube. -/
theorem exists_missing_cone_in {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℤ} (hr : r + 1 < (finrank ℝ E : ℤ))
    {S O : Set E} (hS : DimLE S r) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ W : Set E, IsOpen W ∧ (O ∩ W).Nonempty ∧
      (∀ w ∈ W, ∀ t : ℝ, t ≠ 0 → t • w ∈ W) ∧ Disjoint W S := by
  obtain ⟨N, P, hcover, hdim⟩ := hS
  let Q (i : Fin N) := affineSpan ℝ (insert (0 : E) (P i : Set E))
  let L (i : Fin N) := (Q i).direction
  let bad := ⋃ i, (L i : Set E)
  have hbad : DimLE bad (r + 1) := by
    refine ⟨N, fun i => (L i).toAffineSubspace, subset_rfl, fun i => ?_⟩
    have rank := finrank_vectorSpan_insert_le (P i) (0 : E)
    have hi := hdim i
    change (finrank ℝ (L i).toAffineSubspace.direction : ℤ) ≤ r + 1
    rw [Submodule.toAffineSubspace_direction]
    change (finrank ℝ (Q i).direction : ℤ) ≤ r + 1
    dsimp only [Q]
    rw [direction_affineSpan]
    omega
  have closedBad : IsClosed bad :=
    isClosed_iUnion_of_finite fun i => (L i).isClosed_of_finiteDimensional
  have scale {t : ℝ} (ht : t ≠ 0) {v : E} : t • v ∈ bad ↔ v ∈ bad :=
    mem_iUnion.trans ((exists_congr fun i => (L i).smul_mem_iff ht).trans mem_iUnion.symm)
  have Ssub : S ⊆ bad := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hy)
    refine mem_iUnion.2 ⟨i, ?_⟩
    have yQ : y ∈ Q i := subset_affineSpan ℝ _ (mem_insert_of_mem _ hi)
    have zQ : 0 ∈ Q i := subset_affineSpan ℝ _ (mem_insert _ _)
    simpa using (Q i).vsub_mem_direction yQ zQ
  obtain ⟨v, hv, hgood⟩ := genericFilter.exists_mem hO hne (hbad.eventually_genericFilter_not_mem hr)
  exact ⟨badᶜ, closedBad.isOpen_compl, ⟨v, hv, hgood⟩,
    fun _ hw _ ht hy => hw ((scale ht).1 hy), disjoint_left.2 (fun _ hw hy => hw (Ssub hy))⟩

/-- For a set with an affine cover of dimension less than `c−1`, an entire open set of
directions gives lines that miss the set off the origin. -/
theorem exists_open_missing_directions {c : ℕ} {r : ℤ} (hc : 0 < c) (hr : r + 1 < (c : ℤ))
    {S : Set (Fin c → ℝ)} (hS : DimLE S r) :
    ∃ (θ : sphere (0 : Fin c → ℝ) 1) (W : Set (Fin c → ℝ)), IsOpen W ∧ θ.val ∈ W ∧
      ∀ w ∈ W, ∀ t : ℝ, t ≠ 0 → t • w ∉ S := by
  let E := Fin c → ℝ
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  obtain ⟨W, hW, ⟨v, hv, hgood⟩, scale, dis⟩ := exists_missing_cone_in
    (by simpa [E] using hr) hS
    (show IsOpen ({0}ᶜ : Set E) from isClosed_singleton.isOpen_compl)
    (show ({0}ᶜ : Set E).Nonempty from
      ⟨1, by simp⟩)
  have vn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hs : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ vn]
  exact ⟨⟨_, hs⟩, W, hW, scale _ hgood _ (inv_ne_zero vn),
    fun _ hw _ ht => disjoint_left.1 dis (scale _ hw _ ht)⟩

/-- In normal coordinates to the standard meridian the same open angular sector avoids both
embedded products. The hypothesis reads `k+p+1 < c` for normal rank `c`. -/
theorem exists_missing_meridian_directions {k p c : ℕ} (hdim : k + p + 1 < c)
    {X Y : Set ((Fin (k + 1) → ℝ) × (Fin c → ℝ))}
    (i : PLEquiv (complementaryProduct k p) X) (j : PLEquiv (complementaryProduct k p) Y) :
    ∃ (θ : sphere (0 : Fin c → ℝ) 1) (W : Set (Fin c → ℝ)), IsOpen W ∧ θ.val ∈ W ∧
      ∀ w ∈ W, ∀ t : ℝ, t ≠ 0 → ∀ z ∈ X ∪ Y, z.2 ≠ t • w := by
  have hd := ((dimLE_complementaryProduct_image i).union (dimLE_complementaryProduct_image j)).image
    (LinearMap.snd ℝ (Fin (k + 1) → ℝ) (Fin c → ℝ)).toAffineMap
  obtain ⟨θ, W, hW, hθ, h⟩ := exists_open_missing_directions (by omega) (by omega) hd
  exact ⟨θ, W, hW, hθ, fun w hw t ht z hz he => h w hw t ht ⟨z, hz, he⟩⟩

/-- In split horizontal/vertical normal coordinates there is a missing line of slope at most
one third in every coordinate. -/
theorem exists_missing_small_slope {c : ℕ} {S : Set ((Fin c → ℝ) × ℝ)} {r : ℤ}
    (hdim : r < c) (hS : DimLE S r) :
    ∃ a : Fin c → ℝ, (∀ j, |a j| ≤ 1 / 3) ∧ ∀ t : ℝ, t ≠ 0 → (t • a, t) ∉ S := by
  let O : Set ((Fin c → ℝ) × ℝ) := ball 0 (1/6 : ℝ) ×ˢ Ioo 1 2
  have ho : IsOpen O := isOpen_ball.prod isOpen_Ioo
  have hn : O.Nonempty := ⟨(0, 3/2), mem_ball_self (by norm_num), by constructor <;> norm_num⟩
  obtain ⟨_, _, ⟨v, hv, hvW⟩, scale, dis⟩ := exists_missing_cone_in
    (by rw [finrank_prod, Module.finrank_fin_fun, Module.finrank_self]; omega) hS ho hn
  let a := fun i => v.1 i / v.2
  have hv₂ : 1 < v.2 := hv.2.1
  have vpos : 0 < v.2 := by linarith
  refine ⟨a, fun i => ?_, fun t ht => ?_⟩
  · change |v.1 i / v.2| ≤ _
    rw [abs_div, abs_of_pos vpos, div_le_iff₀ vpos]
    have hw := mem_ball_zero_iff.1 hv.1
    have hi := norm_le_pi_norm v.1 i
    rw [Real.norm_eq_abs] at hi
    linarith
  · have eq : (t • a, t) = (t / v.2) • v := by
      ext i
      · change t * (v.1 i / v.2) = t / v.2 * v.1 i
        ring
      · change t = t / v.2 * v.2
        rw [div_mul_cancel₀ t vpos.ne']
    rw [eq]
    exact disjoint_left.1 dis (scale _ hvW _ (div_ne_zero ht vpos.ne'))

end TopComb.MW.LML
