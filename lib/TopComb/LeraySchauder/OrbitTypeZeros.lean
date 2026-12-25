module

public import TopComb.LeraySchauder.IsotropyModel
import TopComb.LeraySchauder.IsolatedZeros

/-!
# The degrees of an equivariant map on the fixed vectors of all subgroups

Let a finite group `G` act by linear isometries `τ` and `ρ` on two Euclidean spaces `V` and `W`, and
let `Θ` be an equivariant map without zeros on the frontier of a bounded invariant open set `U`.
Suppose that `dim V^K ≤ dim W^K` for the isotropy groups `K` of the points of `U`. Choose an
isotropy model `D i` for each orbit type for which the two dimensions are equal. There are integers
`b i` such that for all subgroups `H` with `dim V^H = dim W^H` the degree of `Θ` on the vectors
fixed by `H` is `∑ b i * (D i).orbitCoeff`
(`TopComb.LeraySchauder.exists_rowDegree_eq_sum`).

The orbit types of the zeros are treated one after another, beginning with a group `K` of maximal
order. A change of the map on `V^K` leaves finitely many zeros with isotropy group `K`
(`TopComb.LeraySchauder.exists_isolated_zeros_on_fixedVec`). The new map is extended by the isotropy
model near one zero of each orbit, and in an arbitrary equivariant way elsewhere. All other zeros
have smaller isotropy groups up to conjugation, or groups that remain to be treated. Balls around
the isolated zeros are removed from `U`.

The argument is modelled on the proof of Theorem 3.1 in A. Kushkuley and Z. Balanov, *Geometric
Methods in Degree Theory for Equivariant Maps* (1996), for maps on a region of a linear
representation.
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

variable {G V W : Type*} [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)}

/-- A conjugate of a finite group contained in the group is equal to the group. -/
theorem map_conj_eq_of_le {K : Subgroup G} {g : G} (h : K.map (MulAut.conj g).toMonoidHom ≤ K) :
    K.map (MulAut.conj g).toMonoidHom = K :=
  Subgroup.eq_of_le_of_card_ge h (by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective])

omit [Finite G] [FiniteDimensional ℝ W] in
omit [Finite G] in
theorem map_conj_map_conj (K : Subgroup G) (a b : G) :
    (K.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      K.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

omit [Finite G] in
theorem map_conj_one (K : Subgroup G) : K.map (MulAut.conj (1 : G)).toMonoidHom = K := by
  rw [show (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G by ext x; simp, Subgroup.map_id]

omit [Finite G] [FiniteDimensional ℝ V] in
/-- Conjugate subgroups have spaces of fixed vectors of the same dimension. -/
theorem finrank_fixedVec_map_conj (K : Subgroup G) (g : G) :
    finrank ℝ (fixedVec τ (K.map (MulAut.conj g).toMonoidHom)) = finrank ℝ (fixedVec τ K) := by
  have h : fixedVec τ (K.map (MulAut.conj g).toMonoidHom) =
      (fixedVec τ K).map (τ g).toLinearEquiv.toLinearMap := by
    ext x
    constructor
    · intro hx
      refine ⟨τ g⁻¹ x, fun a ha => ?_, rep_apply_inv_self g x⟩
      have h1 : τ (g * a * g⁻¹) x = x := hx _ ⟨a, ha, rfl⟩
      rw [mul_assoc, rep_mul_apply, rep_mul_apply] at h1
      conv_rhs => rw [← h1]
      rw [rep_inv_apply_self]
    · rintro ⟨y, hy, rfl⟩ _ ⟨a, ha, rfl⟩
      change τ (g * a * g⁻¹) (τ g y) = τ g y
      rw [← rep_mul_apply, inv_mul_cancel_right, rep_mul_apply, hy a ha]
  rw [h]
  exact LinearEquiv.finrank_map_eq (τ g).toLinearEquiv _

omit [Finite G] [FiniteDimensional ℝ W] in
/-- **Extension by an isotropy model.** A map `h` on the vectors fixed by `K` is extended to a
`K`-equivariant map by a model in the normal directions. No new zeros arise. -/
theorem exists_extension_by_model {K : Subgroup G} (D : IsotropyModel τ ρ K)
    (h : C(fixedVec τ K, fixedVec ρ K)) :
    ∃ Ξ : C(V, W), (∀ x, Ξ x = D.c
        ((D.A.symm (h ((fixedVec τ K).orthogonalProjectionOnto x)) : V) +
          (x - (fixedVec τ K).orthogonalProjectionOnto x))) ∧
      (∀ x : fixedVec τ K, Ξ x = h x) ∧ (∀ k ∈ K, ∀ x, Ξ (τ k x) = ρ k (Ξ x)) ∧
        ∀ x, Ξ x = 0 → ∃ y : fixedVec τ K, x = y ∧ h y = 0 := by
  let P := (fixedVec τ K).orthogonalProjectionOnto
  have hPu (u : fixedVec τ K) : P u = u :=
    (fixedVec τ K).orthogonalProjectionOnto_mem_subspace_eq_self u
  refine ⟨⟨fun x => D.c ((D.A.symm (h (P x)) : V) + (x - P x)), by fun_prop⟩, fun x => rfl,
    fun x => ?_, fun k hk x => ?_, fun x hx => ?_⟩
  · change D.c ((D.A.symm (h (P x)) : V) + (x - P x)) = h x
    rw [hPu, sub_self, D.c_add, D.A.apply_symm_apply, D.c_zero, add_zero]
  · change D.c ((D.A.symm (h (P (τ k x))) : V) + (τ k x - P (τ k x))) =
      ρ k (D.c ((D.A.symm (h (P x)) : V) + (x - P x)))
    have h1 : P (τ k x) = P x := Subtype.ext (starProjection_rep (ρ := τ) hk x)
    rw [← D.c_smul k hk, map_add (τ k), map_sub (τ k), h1, (D.A.symm (h (P x))).2 k hk,
      (P x).2 k hk]
  · have h1 := D.eq_zero_of_c_eq_zero _ hx
    have h2 : (D.A.symm (h (P x)) : V) = -(x - P x) := eq_neg_of_add_eq_zero_left h1
    have h3 : (D.A.symm (h (P x)) : V) = 0 :=
      Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ (D.A.symm (h (P x))).2
        (h2 ▸ Submodule.neg_mem _ ((fixedVec τ K).sub_starProjection_mem_orthogonal x))
    refine ⟨P x, ?_, ?_⟩
    · rw [h3, zero_eq_neg] at h2
      exact sub_eq_zero.1 h2
    · have h4 : D.A.symm (h (P x)) = 0 := Subtype.ext h3
      exact (map_eq_zero_iff _ D.A.symm.injective).1 h4

omit [Finite G] [FiniteDimensional ℝ V] in
/-- Finitely many points contain exactly one point of each of their orbits. -/
private theorem exists_orbit_representatives {F : Submodule ℝ V} {Y : Set F} (hY : Y.Finite) :
    ∃ R : Finset F, (∀ z ∈ R, z ∈ Y) ∧ (∀ y ∈ Y, ∃ z ∈ R, ∃ g, (y : V) = τ g z) ∧
      ∀ z ∈ R, ∀ z' ∈ R, ∀ g, τ g (z : V) = z' → z = z' := by
  let f : F → Set V := fun x => range fun g => τ g (x : V)
  obtain ⟨R, hRY, hR⟩ := exists_subset_bijOn Y f
  have hRf : R.Finite := hY.subset hRY
  refine ⟨hRf.toFinset, fun z hz => hRY (hRf.mem_toFinset.1 hz), fun y hy => ?_,
    fun z hz z' hz' g hg => ?_⟩
  · obtain ⟨z, hz, hzy⟩ := hR.surjOn (mem_image_of_mem f hy)
    have h1 : (y : V) ∈ f z := hzy ▸ ⟨1, by simp⟩
    obtain ⟨g, hg⟩ := h1
    exact ⟨z, hRf.mem_toFinset.2 hz, g, hg.symm⟩
  · refine hR.injOn (hRf.mem_toFinset.1 hz) (hRf.mem_toFinset.1 hz') ?_
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k * g⁻¹, ?_⟩
      change τ (k * g⁻¹) (z' : V) = τ k z
      rw [← hg, ← rep_mul_apply, inv_mul_cancel_right]
    · rintro ⟨k, rfl⟩
      refine ⟨k * g, ?_⟩
      change τ (k * g) (z : V) = τ k z'
      rw [rep_mul_apply, hg]

/-- **Removal of one orbit type.** Let the isotropy groups of the zeros of `Θ` in `U` lie in the
finite set `S` of subgroups, closed under conjugation and under passage to subgroups, and let `K` be
a maximal element of `S`. There are an invariant open subset `U₁` of `U` and an equivariant map `Θ₁`
without zeros on the frontier of `U₁` whose zeros in `U₁` have isotropy groups in `S` that are not
conjugate to `K`. The degree of `Θ` on the vectors fixed by `H` is the sum of the degree of `Θ₁` on
`U₁` and of a multiple of the coefficient of a model for `K`, with the same factor for all `H`. If
`dim V^K < dim W^K` there is no second term. -/
theorem exists_remove_orbitType {S : Finset (Subgroup G)}
    (hSc : ∀ M ∈ S, ∀ g : G, M.map (MulAut.conj g).toMonoidHom ∈ S)
    (hSl : ∀ M ∈ S, ∀ L ≤ M, L ∈ S) {K : Subgroup G} (hK : ∀ M ∈ S, K ≤ M → M = K)
    (hd : finrank ℝ (fixedVec τ K) ≤ finrank ℝ (fixedVec ρ K))
    (D : finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K) → IsotropyModel τ ρ K)
    {U : Set V} (hU : IsOpen U) (hb : Bornology.IsBounded U) (hUi : ∀ g, ∀ x ∈ U, τ g x ∈ U)
    (Θ : C(V, W)) (hΘ : ∀ g x, Θ (τ g x) = ρ g (Θ x)) (h0 : ∀ x ∈ frontier U, Θ x ≠ 0)
    (hS : ∀ x ∈ U, Θ x = 0 → isotropyGroup τ x ∈ S) :
    ∃ (U₁ : Set V) (Θ₁ : C(V, W)) (c : ℤ), IsOpen U₁ ∧ U₁ ⊆ U ∧ (∀ g, ∀ x ∈ U₁, τ g x ∈ U₁) ∧
      (∀ g x, Θ₁ (τ g x) = ρ g (Θ₁ x)) ∧ (∀ x ∈ frontier U₁, Θ₁ x ≠ 0) ∧
      (∀ x ∈ U₁, Θ₁ x = 0 → isotropyGroup τ x ∈ S ∧
        ∀ g : G, isotropyGroup τ x ≠ K.map (MulAut.conj g).toMonoidHom) ∧
      (∀ (_ : finrank ℝ (fixedVec τ K) < finrank ℝ (fixedVec ρ K)) (H : Subgroup G)
        (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H), rowDegree L Θ U = rowDegree L Θ₁ U₁) ∧
      ∀ (h : finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K)) (H : Subgroup G)
        (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H),
          rowDegree L Θ U = rowDegree L Θ₁ U₁ + c * (D h).orbitCoeff L := by
  classical
  have hUg (g : G) (x : V) : τ g x ∈ U ↔ x ∈ U := by
    refine ⟨fun h => ?_, hUi g x⟩
    have := hUi g⁻¹ _ h
    rwa [rep_inv_apply_self] at this
  have hUcg (g : G) (x : V) (hx : x ∈ closure U) : τ g x ∈ closure U :=
    map_mem_closure (τ g).continuous hx (hUi g)
  -- the closed set where the map is not changed
  let B : Set V := frontier U ∪ ⋃ M : {M : Subgroup G // M ∉ S}, (fixedVec τ M.1 : Set V)
  have hBc : IsClosed B := isClosed_frontier.union
    (isClosed_iUnion_of_finite fun M => Submodule.isClosed_of_finiteDimensional _)
  have hBS (x : V) (hx : x ∉ B) : isotropyGroup τ x ∈ S := by
    by_contra h
    exact hx (Or.inr (mem_iUnion.2 ⟨⟨_, h⟩, fun g hg => hg⟩))
  have hBi (g : G) (x : V) (hx : x ∈ B) : τ g x ∈ B := by
    rcases hx with hx | hx
    · rw [hU.frontier_eq] at hx
      left
      rw [hU.frontier_eq]
      exact ⟨hUcg g x hx.1, fun h => hx.2 ((hUg g x).1 h)⟩
    · obtain ⟨M, hM⟩ := mem_iUnion.1 hx
      refine Or.inr (mem_iUnion.2 ⟨⟨M.1.map (MulAut.conj g).toMonoidHom, fun h => M.2 ?_⟩, ?_⟩)
      · have h1 := hSc _ h g⁻¹
        rwa [map_conj_map_conj, inv_mul_cancel, map_conj_one] at h1
      · rintro _ ⟨a, ha, rfl⟩
        change τ (g * a * g⁻¹) (τ g x) = τ g x
        rw [← rep_mul_apply, inv_mul_cancel_right, rep_mul_apply, hM a ha]
  have hBg (g : G) (x : V) (hx : τ g x ∈ B) : x ∈ B := by
    have := hBi g⁻¹ _ hx
    rwa [rep_inv_apply_self] at this
  have hB0 (x : V) (hx : x ∈ closure U) (hxB : x ∈ B) : Θ x ≠ 0 := by
    by_cases hxU : x ∈ U
    · rcases hxB with h | h
      · exact h0 x h
      · obtain ⟨M, hM⟩ := mem_iUnion.1 h
        exact fun h1 => M.2 (hSl _ (hS x hxU h1) _ hM)
    · exact h0 x (hU.frontier_eq ▸ ⟨hx, hxU⟩)
  have hBK (x : V) (hx : x ∈ closure U) (hxK : x ∈ fixedVec τ K) (hxB : x ∉ B) :
      isotropyGroup τ x = K ∧ x ∈ U := by
    refine ⟨hK _ (hBS x hxB) hxK, ?_⟩
    by_contra h
    exact hxB (Or.inl (hU.frontier_eq ▸ ⟨hx, h⟩))
  obtain ⟨h, hhΘ, hhe, hhf, hhn⟩ :=
    exists_isolated_zeros_on_fixedVec K hd Θ hΘ hU hb hUi hBc hBi hBK hB0
  let Y : Set (fixedVec τ K) := {x | (x : V) ∈ closure U ∧ h x = 0}
  have hYB (y : fixedVec τ K) (hy : y ∈ Y) : (y : V) ∉ B := fun h1 =>
    hB0 y hy.1 h1 ((hhΘ y (Or.inl h1)).symm.trans (congrArg Subtype.val hy.2))
  have hYK (y : fixedVec τ K) (hy : y ∈ Y) : isotropyGroup τ (y : V) = K ∧ (y : V) ∈ U :=
    hBK y hy.1 y.2 (hYB y hy)
  obtain ⟨R, hRY, hRc, hRi⟩ := exists_orbit_representatives (τ := τ) hhf
  -- the extension near the zeros
  obtain ⟨Ξ, hΞ, hΞD⟩ : ∃ Ξ : C(V, W), (Y.Nonempty → (∀ x : fixedVec τ K, Ξ x = h x) ∧
      (∀ k ∈ K, ∀ x, Ξ (τ k x) = ρ k (Ξ x)) ∧
        ∀ x, Ξ x = 0 → ∃ y : fixedVec τ K, x = y ∧ h y = 0) ∧
      ∀ (he : finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K)) (x : V), Ξ x = (D he).c
        (((D he).A.symm (h ((fixedVec τ K).orthogonalProjectionOnto x)) : V) +
          (x - (fixedVec τ K).orthogonalProjectionOnto x)) := by
    rcases hd.lt_or_eq with hlt | he
    · refine ⟨0, fun ⟨y, hy⟩ => (hhn hlt y hy.1 hy.2).elim, fun he => (hlt.ne he).elim⟩
    · obtain ⟨Ξ, h1, h2⟩ := exists_extension_by_model (D he) h
      exact ⟨Ξ, fun _ => h2, fun _ => h1⟩
  -- a common radius
  obtain ⟨s, hs, hsU, hsd⟩ : ∃ s > 0, (∀ z ∈ R, closedBall (z : V) s ⊆ U ∩ Bᶜ) ∧
      ∀ z ∈ R, ∀ z' ∈ R, ∀ g, τ g (z : V) ≠ z' → 2 * s < dist (τ g (z : V)) z' := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ R, closedBall (z : V) s ⊆ U ∩ Bᶜ := by
      rw [Filter.eventually_all_finset]
      intro z hz
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hU.inter hBc.isOpen_compl) (z : V)
        ⟨(hYK z (hRY z hz)).2, hYB z (hRY z hz)⟩
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact (closedBall_subset_ball hs.2).trans h
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ R, ∀ z' ∈ R, ∀ g,
        τ g (z : V) ≠ z' → 2 * s < dist (τ g (z : V)) z' := by
      rw [Filter.eventually_all_finset]
      intro z _
      rw [Filter.eventually_all_finset]
      intro z' _
      rw [Filter.eventually_all]
      intro g
      by_cases h : τ g (z : V) = z'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 h))] with r hr' _
        linarith [hr'.2]
    obtain ⟨s, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨s, h5, h3, h4⟩
  have hsK (z : fixedVec τ K) (hz : z ∈ R) (x : V) (hx : x ∈ closedBall (z : V) s) :
      isotropyGroup τ x ≤ K := by
    intro g hg
    by_contra hgK
    rw [← (hYK z (hRY z hz)).1] at hgK
    have h1 := hsd z hz z hz g hgK
    have h2 : dist (τ g (z : V)) x ≤ s := by
      rw [← show τ g x = x from hg, (τ g).dist_map, dist_comm]
      exact hx
    have h3 := dist_triangle (τ g (z : V)) x z
    rw [mem_closedBall] at hx
    linarith
  -- the common extension
  have hRne {z : fixedVec τ K} (hz : z ∈ R) : Y.Nonempty := ⟨z, hRY z hz⟩
  let P := (fixedVec τ K).orthogonalProjectionOnto
  have hPu (u : V) (hu : u ∈ fixedVec τ K) : P u = ⟨u, hu⟩ :=
    (fixedVec τ K).orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩
  let Dom : Option (Option R) → Set V := fun j =>
    j.elim B fun j => j.elim (fixedVec τ K : Set V) fun z => closedBall (z.1 : V) s
  let fam : Option (Option R) → V → W := fun j =>
    j.elim Θ fun j => j.elim (fun x => h (P x)) fun _ => Ξ
  have hcVB (g : G) (x : V) (hx : x ∈ B) (hgx : τ g x ∈ fixedVec τ K) :
      (h (P (τ g x)) : W) = ρ g (Θ x) := by
    rw [hPu _ hgx, hhΘ _ (Or.inl (hBi g x hx)), hΘ]
  have hcVV (g : G) (x : V) (hx : x ∈ fixedVec τ K) (hgx : τ g x ∈ fixedVec τ K) :
      (h (P (τ g x)) : W) = ρ g (h (P x)) := by
    rw [hPu _ hgx, hPu _ hx]
    exact hhe g _ _ rfl
  have hcbV (z : R) (g : G) (x : V) (hx : x ∈ closedBall (z.1 : V) s)
      (hgx : τ g x ∈ fixedVec τ K) : (h (P (τ g x)) : W) = ρ g (Ξ x) := by
    have h1 := hsK z.1 z.2 x hx
    have h2 : K.map (MulAut.conj g⁻¹).toMonoidHom ≤ isotropyGroup τ x := by
      rintro _ ⟨a, ha, rfl⟩
      change τ (g⁻¹ * a * g⁻¹⁻¹) x = x
      rw [inv_inv, rep_mul_apply, rep_mul_apply, hgx a ha, rep_inv_apply_self]
    have h3 : isotropyGroup τ x = K :=
      le_antisymm h1 ((map_conj_eq_of_le (h2.trans h1)).ge.trans h2)
    have h4 : x ∈ fixedVec τ K := h3.ge
    rw [hcVV g x h4 hgx, hPu x h4, ← (hΞ (hRne z.2)).1 ⟨x, h4⟩]
  have hsymm {f f' : V → W} {g : G} {x : V} (h1 : f (τ g⁻¹ (τ g x)) = ρ g⁻¹ (f' (τ g x))) :
      f' (τ g x) = ρ g (f x) := by
    rw [rep_inv_apply_self] at h1
    rw [h1, rep_apply_inv_self]
  obtain ⟨Θ₁, hΘ₁, hfam⟩ := exists_equivariant_of_family (τ := τ) (ρ := ρ) (D := Dom) (f := fam)
    (by
      rintro (_ | _ | z)
      · exact hBc
      · exact Submodule.isClosed_of_finiteDimensional _
      · exact isClosed_closedBall)
    (by
      rintro (_ | _ | z)
      · exact Θ.continuous.continuousOn
      · exact (continuous_subtype_val.comp (h.continuous.comp P.continuous)).continuousOn
      · exact Ξ.continuous.continuousOn)
    (by
      rintro (_ | _ | z) (_ | _ | z') g x hx hgx
      · exact hΘ g x
      · exact hcVB g x hx hgx
      · exact ((hsU _ z'.2 hgx).2 (hBi g x hx)).elim
      · refine hsymm (f := fun x => h (P x)) (f' := Θ) (hcVB g⁻¹ _ hgx ?_)
        rw [rep_inv_apply_self]; exact hx
      · exact hcVV g x hx hgx
      · refine hsymm (f := fun x => h (P x)) (f' := Ξ) (hcbV z' g⁻¹ _ hgx ?_)
        rw [rep_inv_apply_self]; exact hx
      · exact ((hsU _ z.2 hx).2 (hBg g x hgx)).elim
      · exact hcbV z g x hx hgx
      · have h1 : τ g (z.1 : V) = z'.1 := by
          by_contra h1
          have h2 := hsd _ z.2 _ z'.2 g h1
          have h3 := dist_triangle (τ g (z.1 : V)) (τ g x) z'.1
          rw [(τ g).dist_map, dist_comm (z.1 : V) x] at h3
          have h4 : dist x (z.1 : V) ≤ s := hx
          have h5 : dist (τ g x) (z'.1 : V) ≤ s := hgx
          linarith
        have h2 := hRi _ z.2 _ z'.2 g h1
        have h3 : g ∈ K := by
          rw [← (hYK _ (hRY _ z.2)).1]
          rw [← h2] at h1
          exact h1
        exact (hΞ (hRne z.2)).2.1 g h3 x)
  have hΘ₁B : EqOn Θ₁ Θ B := hfam none
  have hΘ₁K (x : fixedVec τ K) : Θ₁ x = h x := by
    refine (hfam (some none) x.2).trans ?_
    change (h (P x) : W) = h x
    rw [hPu _ x.2]
  have hΘ₁b (z : fixedVec τ K) (hz : z ∈ R) : EqOn Θ₁ Ξ (closedBall (z : V) s) :=
    hfam (some (some ⟨z, hz⟩))
  -- the centres of the balls
  let J := R × (G ⧸ K)
  have : Finite (G ⧸ K) := inferInstance
  have := Fintype.ofFinite (G ⧸ K)
  let cen : J → V := fun p => τ p.2.out (p.1.1 : V)
  have hcen (z : R) (g : G) : cen (z, QuotientGroup.mk g) = τ g (z.1 : V) := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    change τ (QuotientGroup.mk g : G ⧸ K).out (z.1 : V) = _
    rw [hk, rep_mul_apply, z.1.2 k k.2]
  have hcenU (p : J) : closedBall (cen p) s ⊆ U ∩ Bᶜ := by
    intro x hx
    have h1 : τ p.2.out⁻¹ x ∈ closedBall (p.1.1 : V) s := by
      rw [mem_closedBall, ← (τ p.2.out).dist_map, rep_apply_inv_self]
      exact hx
    have h2 := hsU _ p.1.2 h1
    exact ⟨(hUg _ _).1 h2.1, fun h3 => h2.2 (hBi _ _ h3)⟩
  have hcen0 (p : J) (x : V) (hx : x ∈ closedBall (cen p) s) (h1 : Θ₁ x = 0) : x = cen p := by
    have h2 : τ p.2.out⁻¹ x ∈ closedBall (p.1.1 : V) s := by
      rw [mem_closedBall, ← (τ p.2.out).dist_map, rep_apply_inv_self]
      exact hx
    have h3 : Ξ (τ p.2.out⁻¹ x) = 0 := by
      rw [← hΘ₁b _ p.1.2 h2, hΘ₁, h1, map_zero]
    obtain ⟨y, hy, hy0⟩ := (hΞ (hRne p.1.2)).2.2 _ h3
    have hyY : y ∈ Y := ⟨subset_closure (hy ▸ (hsU _ p.1.2 h2).1), hy0⟩
    obtain ⟨z', hz', g, hg⟩ := hRc y hyY
    have h4 : τ g (z' : V) = p.1.1 := by
      by_contra h4
      have h5 := hsd _ hz' _ p.1.2 g h4
      rw [← hg, ← hy] at h5
      rw [mem_closedBall] at h2
      linarith
    rw [← hg, ← hy] at h4
    change x = τ p.2.out (p.1.1 : V)
    rw [← h4, rep_apply_inv_self]
  have hcend (p q : J) (hpq : p ≠ q) : 2 * s < dist (cen p) (cen q) := by
    have h1 : dist (cen p) (cen q) = dist (τ (q.2.out⁻¹ * p.2.out) (p.1.1 : V)) q.1.1 := by
      rw [← (τ q.2.out).dist_map (τ (q.2.out⁻¹ * p.2.out) (p.1.1 : V)), ← rep_mul_apply,
        mul_inv_cancel_left]
    rw [h1]
    refine hsd _ p.1.2 _ q.1.2 _ fun h2 => hpq ?_
    have h3 := hRi _ p.1.2 _ q.1.2 _ h2
    refine Prod.ext (Subtype.ext h3) ?_
    rw [← h3] at h2
    have h4 : q.2.out⁻¹ * p.2.out ∈ K := (hYK _ (hRY _ p.1.2)).1.le h2
    rw [← QuotientGroup.out_eq' p.2, ← QuotientGroup.out_eq' q.2]
    exact (QuotientGroup.eq.2 h4).symm
  let r := s / 2
  have hr : 0 < r := half_pos hs
  have hrs : closedBall (0 : V) r ⊆ closedBall 0 s := closedBall_subset_closedBall (by
    simp only [r]; linarith)
  have hrs' (x : V) : closedBall x r ⊆ closedBall x s := closedBall_subset_closedBall (by
    simp only [r]; linarith)
  let U₁ : Set V := U \ ⋃ p : J, closedBall (cen p) r
  let U₂ : Set V := ⋃ p ∈ (Finset.univ : Finset J), ball (cen p) r
  have hU₁ : IsOpen U₁ := hU.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have hU₂ : IsOpen U₂ := isOpen_biUnion fun _ _ => isOpen_ball
  have hU₁0 (x : V) (hx : x ∈ frontier U₁) : Θ₁ x ≠ 0 := by
    intro h1
    rw [hU₁.frontier_eq] at hx
    have hxc : x ∈ closure U := closure_mono sdiff_subset hx.1
    by_cases hxU : x ∈ U
    · have h2 : x ∈ ⋃ p : J, closedBall (cen p) r := by
        by_contra h2
        exact hx.2 ⟨hxU, h2⟩
      obtain ⟨p, hp⟩ := mem_iUnion.1 h2
      have h3 := hcen0 p x (hrs' _ hp) h1
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx.1 (ball (cen p) r) isOpen_ball
        (h3 ▸ mem_ball_self hr)
      exact hy'.2 (mem_iUnion.2 ⟨p, ball_subset_closedBall hy⟩)
    · have h2 : x ∈ B := Or.inl (hU.frontier_eq ▸ ⟨hxc, hxU⟩)
      rw [hΘ₁B h2] at h1
      exact hB0 x hxc h2 h1
  -- the zeros of the new map
  have hzero (x : V) (hx : x ∈ U) (h1 : Θ₁ x = 0) : isotropyGroup τ x ∈ S := by
    refine hBS x fun h2 => ?_
    rw [hΘ₁B h2] at h1
    exact hB0 x (subset_closure hx) h2 h1
  have hzeroK (x : V) (hx : x ∈ U) (h1 : Θ₁ x = 0) (g : G)
      (hg : isotropyGroup τ x = K.map (MulAut.conj g).toMonoidHom) : ∃ p : J, x = cen p := by
    have h2 : τ g⁻¹ x ∈ fixedVec τ K := by
      intro a ha
      have h3 : g * a * g⁻¹ ∈ isotropyGroup τ x := hg ▸ ⟨a, ha, rfl⟩
      have h4 : τ (g * a * g⁻¹) x = x := h3
      rw [mul_assoc, rep_mul_apply, rep_mul_apply] at h4
      conv_rhs => rw [← h4]
      rw [rep_inv_apply_self]
    have h3 : (⟨_, h2⟩ : fixedVec τ K) ∈ Y := by
      refine ⟨hUcg _ _ (subset_closure hx), Subtype.ext ?_⟩
      rw [← hΘ₁K, hΘ₁, h1, map_zero]
      rfl
    obtain ⟨z, hz, k, hk⟩ := hRc _ h3
    refine ⟨(⟨z, hz⟩, QuotientGroup.mk (g * k)), ?_⟩
    rw [hcen, rep_mul_apply]
    change x = τ g (τ k (z : V))
    rw [← hk, rep_apply_inv_self]
  -- the degree of the old map in terms of the new one
  have hcov (x : V) (hx : x ∈ U) (h1 : Θ₁ x = 0) : x ∈ U₁ ∪ U₂ := by
    by_cases h2 : x ∈ ⋃ p : J, closedBall (cen p) r
    · obtain ⟨p, hp⟩ := mem_iUnion.1 h2
      refine Or.inr (mem_iUnion₂.2 ⟨p, Finset.mem_univ _, ?_⟩)
      rw [hcen0 p x (hrs' _ hp) h1]
      exact mem_ball_self hr
    · exact Or.inl ⟨hx, h2⟩
  have hdis : Disjoint U₁ U₂ := by
    refine disjoint_left.2 fun x hx hx' => hx.2 ?_
    obtain ⟨p, -, hp⟩ := mem_iUnion₂.1 hx'
    exact mem_iUnion.2 ⟨p, ball_subset_closedBall hp⟩
  have hdeg (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) : rowDegree L Θ U =
      rowDegree L Θ₁ U₁ + ∑ p : J, rowDegree L Θ₁ (ball (cen p) r) := by
    rw [rowDegree_congr_frontier L hU hb Θ.continuous.continuousOn Θ₁.continuous.continuousOn
      (fun x _ g => hΘ g x) h0 fun x hx => (hΘ₁B (Or.inl hx)).symm]
    rw [rowDegree_eq_add L hU hb Θ₁.continuous.continuousOn (fun x _ g => hΘ₁ g x)
      (fun x hx => by rw [hΘ₁B (Or.inl hx)]; exact h0 x hx) hU₁ hU₂ sdiff_subset
      (iUnion₂_subset fun p _ => (ball_subset_closedBall.trans (hrs' _)).trans
        ((hcenU p).trans inter_subset_left)) hcov hdis]
    · congr 1
      refine rowDegree_biUnion L _ (fun p _ => isOpen_ball) (fun p _ => isBounded_ball) ?_
        Θ₁.continuous (fun x g => hΘ₁ g x) fun p _ x hx h1 => ?_
      · intro p _ q _ hpq
        refine ball_disjoint_ball ?_
        have := hcend p q hpq
        simp only [r]
        linarith
      · have h2 := hcen0 p x (hrs' _ (closure_ball_subset_closedBall
          (frontier_subset_closure hx))) h1
        rw [isOpen_ball.frontier_eq] at hx
        exact hx.2 (h2 ▸ mem_ball_self hr)

  refine ⟨U₁, Θ₁, if he : finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K) then
      ∑ z : R, brouwerDegree (fun x => (D he).A.symm (h x)) (ball z.1 r) 0 else 0,
    hU₁, sdiff_subset, fun g x hx => ⟨hUi g x hx.1, fun h1 => hx.2 ?_⟩, hΘ₁, hU₁0,
    fun x hx h1 => ⟨hzero x hx.1 h1, fun g hg => ?_⟩, fun hlt H L => ?_, fun he H L => ?_⟩
  · obtain ⟨⟨z, q⟩, hp⟩ := mem_iUnion.1 h1
    refine mem_iUnion.2 ⟨(z, QuotientGroup.mk (g⁻¹ * q.out)), ?_⟩
    rw [hcen, rep_mul_apply, mem_closedBall, ← (τ g).dist_map, rep_apply_inv_self]
    exact hp
  · obtain ⟨p, hp⟩ := hzeroK x hx.1 h1 g hg
    exact hx.2 (mem_iUnion.2 ⟨p, hp ▸ mem_closedBall_self hr.le⟩)
  · rw [hdeg]
    have : IsEmpty J := ⟨fun p => hhn hlt _ (hRY _ p.1.2).1 (hRY _ p.1.2).2⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  · rw [hdeg, dite_eq_left he, IsotropyModel.orbitCoeff, finsum_eq_sum_of_fintype,
      Fintype.sum_prod_type, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · refine (D he).rowDegree_ball L hq h.continuous hr (fun x hx h1 => ?_) fun x hx => ?_
      · have h2 : Θ₁ x = 0 := by rw [hΘ₁K, h1]; rfl
        have h3 := hcen0 (z, QuotientGroup.mk 1) x (by
          rw [hcen, map_one]
          exact hrs' _ hx) h2
        rw [hcen, map_one] at h3
        exact Subtype.ext h3
      · have h2 : τ q.out⁻¹ x ∈ closedBall (z.1 : V) s := by
          rw [mem_closedBall, ← (τ q.out).dist_map, rep_apply_inv_self]
          exact hrs' _ (ball_subset_closedBall hx)
        rw [← hΞD he, ← hΘ₁b _ z.2 h2, hΘ₁, rep_apply_inv_self]
    · rw [mul_zero]
      refine rowDegree_eq_zero_of_forall_ne L (fun x _ g => hΘ₁ g x) fun x hx hxH h1 => hq ?_
      have h2 := hcen0 (z, q) x (hrs' _ (ball_subset_closedBall hx)) h1
      intro a ha
      refine (hYK _ (hRY _ z.2)).1.le ?_
      change τ (q.out⁻¹ * a * q.out) (z.1 : V) = z.1
      have h3 := hxH a ha
      rw [h2] at h3
      change τ a (τ q.out (z.1 : V)) = τ q.out z.1 at h3
      rw [rep_mul_apply, rep_mul_apply, h3, rep_inv_apply_self]

/-- **The degrees on the vectors fixed by all subgroups.** Let `Θ` be an equivariant map without
zeros on the frontier of the bounded invariant open set `U`. Let `dim V^L ≤ dim W^L` for all
isotropy groups `L` of points of `U`, and let `D i` be isotropy models for groups `K i` that
represent all orbit types in `U` for which equality holds. There are integers `b i` such that for
all subgroups `H` with `dim V^H = dim W^H` the degree of `Θ` on the vectors fixed by `H` is
`∑ i, b i * (D i).orbitCoeff`. -/
theorem exists_rowDegree_eq_sum {ι : Type*} [Fintype ι] {K : ι → Subgroup G}
    (D : ∀ i, IsotropyModel τ ρ (K i)) {U : Set V} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hUi : ∀ g, ∀ x ∈ U, τ g x ∈ U)
    (hd : ∀ x ∈ U, finrank ℝ (fixedVec τ (isotropyGroup τ x)) ≤
      finrank ℝ (fixedVec ρ (isotropyGroup τ x)))
    (hK : ∀ x ∈ U, finrank ℝ (fixedVec τ (isotropyGroup τ x)) =
      finrank ℝ (fixedVec ρ (isotropyGroup τ x)) →
        ∃ i, ∃ g : G, isotropyGroup τ x = (K i).map (MulAut.conj g).toMonoidHom)
    (Θ : C(V, W)) (hΘ : ∀ g x, Θ (τ g x) = ρ g (Θ x)) (h0 : ∀ x ∈ frontier U, Θ x ≠ 0) :
    ∃ b : ι → ℤ, ∀ (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H),
      rowDegree L Θ U = ∑ i, b i * (D i).orbitCoeff L := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  have key : ∀ (S : Finset (Subgroup G)) (_ : ∀ M ∈ S, ∀ g : G,
      M.map (MulAut.conj g).toMonoidHom ∈ S) (_ : ∀ M ∈ S, ∀ L ≤ M, L ∈ S) (U' : Set V)
      (Θ : C(V, W)), IsOpen U' → U' ⊆ U → (∀ g, ∀ x ∈ U', τ g x ∈ U') →
      (∀ g x, Θ (τ g x) = ρ g (Θ x)) → (∀ x ∈ frontier U', Θ x ≠ 0) →
      (∀ x ∈ U', Θ x = 0 → isotropyGroup τ x ∈ S) →
      ∃ b : ι → ℤ, ∀ (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H),
        rowDegree L Θ U' = ∑ i, b i * (D i).orbitCoeff L := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
    intro hSc hSl U' Θ hU' hUU hUi' hΘ h0 hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, fun H L => ?_⟩
      rw [rowDegree_eq_zero_of_forall_ne L (fun x _ g => hΘ g x) fun x hx _ h =>
        Finset.notMem_empty _ (hS x hx h)]
      simp
    obtain ⟨M, hMS, hMm⟩ := S.exists_maximal hne
    -- the removal of the orbit type of a maximal group
    have hS' (N : Subgroup G) (hN : ∀ P ∈ S, N ≤ P → P = N) (hNS : N ∈ S) :
        let S' := S.filter fun P => ∀ g : G, P ≠ N.map (MulAut.conj g).toMonoidHom
        S' ⊂ S ∧ (∀ P ∈ S', ∀ g : G, P.map (MulAut.conj g).toMonoidHom ∈ S') ∧
          ∀ P ∈ S', ∀ L ≤ P, L ∈ S' := by
      refine ⟨Finset.filter_ssubset.2 ⟨N, hNS, fun h => h 1 (map_conj_one N).symm⟩,
        fun P hP g => ?_, fun P hP L hL => ?_⟩
      · rw [Finset.mem_filter] at hP ⊢
        refine ⟨hSc P hP.1 g, fun k hk => hP.2 (g⁻¹ * k) ?_⟩
        rw [← map_conj_map_conj, ← hk, map_conj_map_conj, inv_mul_cancel, map_conj_one]
      · rw [Finset.mem_filter] at hP ⊢
        refine ⟨hSl P hP.1 L hL, fun k hk => hP.2 k ?_⟩
        have h1 := hN _ (hSc P hP.1 k⁻¹) (by
          have h2 := Subgroup.map_mono (f := (MulAut.conj k⁻¹).toMonoidHom) hL
          rwa [hk, map_conj_map_conj, inv_mul_cancel, map_conj_one] at h2)
        rw [← h1, map_conj_map_conj, mul_inv_cancel, map_conj_one]
    by_cases hz : ∃ x ∈ U', Θ x = 0 ∧ ∃ g : G,
        isotropyGroup τ x = M.map (MulAut.conj g).toMonoidHom
    swap
    · obtain ⟨h1, h2, h3⟩ := hS' M (fun P hP h => (hMm hP h).antisymm h) hMS
      refine ih _ h1 h2 h3 U' Θ hU' hUU hUi' hΘ h0 fun x hx hx0 => ?_
      exact Finset.mem_filter.2 ⟨hS x hx hx0, fun g hg => hz ⟨x, hx, hx0, g, hg⟩⟩
    obtain ⟨x, hx, hx0, g, hg⟩ := hz
    have hmax (k : G) : ∀ P ∈ S, M.map (MulAut.conj k).toMonoidHom ≤ P →
        P = M.map (MulAut.conj k).toMonoidHom := by
      intro P hP h
      have h1 := Subgroup.map_mono (f := (MulAut.conj k⁻¹).toMonoidHom) h
      rw [map_conj_map_conj, inv_mul_cancel, map_conj_one] at h1
      have h2 : P.map (MulAut.conj k⁻¹).toMonoidHom = M :=
        (hMm (hSc P hP k⁻¹) h1).antisymm h1
      rw [← h2, map_conj_map_conj, mul_inv_cancel, map_conj_one]
    rcases (hd x (hUU hx)).lt_or_eq with hlt | he
    · rw [hg] at hlt
      obtain ⟨h1, h2, h3⟩ := hS' _ (hmax g) (hSc M hMS g)
      obtain ⟨U₁, Θ₁, -, a1, a2, a3, a4, a5, a6, a7, -⟩ := exists_remove_orbitType hSc hSl
        (hmax g) hlt.le (fun h => (hlt.ne h).elim) hU' (hb.subset hUU) hUi' Θ hΘ h0 hS
      obtain ⟨b, hb'⟩ := ih _ h1 h2 h3 U₁ Θ₁ a1 (a2.trans hUU) a3 a4 a5 fun y hy hy0 =>
        Finset.mem_filter.2 (a6 y hy hy0)
      exact ⟨b, fun H L => (a7 hlt H L).trans (hb' H L)⟩
    · obtain ⟨i, k, hk⟩ := hK x (hUU hx) he
      have hKi : K i = M.map (MulAut.conj (k⁻¹ * g)).toMonoidHom := by
        rw [← map_conj_map_conj, ← hg, hk, map_conj_map_conj, inv_mul_cancel, map_conj_one]
      rw [hk, finrank_fixedVec_map_conj, finrank_fixedVec_map_conj] at he
      have hm : ∀ P ∈ S, K i ≤ P → P = K i := hKi ▸ hmax (k⁻¹ * g)
      obtain ⟨h1, h2, h3⟩ := hS' (K i) hm (hKi ▸ hSc M hMS _)
      obtain ⟨U₁, Θ₁, c, a1, a2, a3, a4, a5, a6, -, a7⟩ := exists_remove_orbitType hSc hSl
        hm he.le (fun _ => D i) hU' (hb.subset hUU) hUi' Θ hΘ h0 hS
      obtain ⟨b, hb'⟩ := ih _ h1 h2 h3 U₁ Θ₁ a1 (a2.trans hUU) a3 a4 a5 fun y hy hy0 =>
        Finset.mem_filter.2 (a6 y hy hy0)
      refine ⟨b + Pi.single i c, fun H L => ?_⟩
      rw [a7 he H L, hb' H L]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same]
  exact key Finset.univ (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ => Finset.mem_univ _) U Θ hU
    subset_rfl hUi hΘ h0 fun _ _ _ => Finset.mem_univ _

end TopComb.LeraySchauder
