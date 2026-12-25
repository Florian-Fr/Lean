module

public import TopComb.LeraySchauder.OrbitTypeWinding
public import Mathlib.GroupTheory.GroupAction.Defs
import TopComb.LeraySchauder.Degree
import TopComb.LeraySchauder.OrbitTypeZeros

/-!
# Winding numbers of an equivariant field on the fixed spaces

A finite group `G` acts by linear isometries on an inner product space `E` of arbitrary dimension.
Let `Φ` be an equivariant compact vector field on a bounded invariant open neighbourhood `Ω` of
zero, without zeros on the frontier. For a subgroup `H` let `γ(Φ^H)` be the winding number of the
restriction of `Φ` to the vectors fixed by `H` (`TopComb.LeraySchauder.fixedWinding`).

* `TopComb.LeraySchauder.exists_fixedWinding_eq_sum`: `γ(Φ^H) = 1 + ∑ b K * |(G / K)^H|`, where the
  sum is over isotropy groups `K` of points of the frontier, and the integers `b K` do not depend on
  `H`;
* `TopComb.LeraySchauder.dvd_fixedWinding_sub`: `γ(Φ^H)` and `γ(Φ^G)` agree modulo every common
  divisor of the numbers `|(G / K)^H|`, `K ≠ G`;
* `TopComb.LeraySchauder.dvd_windingNumber_sub_fixedWinding_top`: `γ(Φ)` and `γ(Φ^G)` agree modulo
  every common divisor of the indices `|G / K|`, `K ≠ G`;
* `TopComb.LeraySchauder.fixedWinding_eq_one`: `γ(Φ^H) = 1` if `H` fixes no point of the frontier.

The field is compared with the identity by `TopComb.LeraySchauder.exists_rowWinding_sub_eq_sum`. The
source of the statements is Theorem 4.2 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps* (1996).
-/

@[expose] public section

noncomputable section

open Set Metric Module TauCeti TopComb.OrbitDegree

namespace TopComb.LeraySchauder

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (σ : G →* (E ≃ₗᵢ[ℝ] E)) (H : Subgroup G) {Ω : Set E} {Φ : E → E}

/-- **The winding number on the vectors fixed by `H`.** The field `Φ` is restricted to the space of
fixed vectors `E^H` and to the frontier of `Ω ∩ E^H` in this space. -/
def fixedWinding (Φ : E → E) (Ω : Set E) : ℤ :=
  windingNumber (fun x : fixedVec σ H => toSubmodule (fixedVec σ H) (Φ x)) ((↑) ⁻¹' Ω)

variable {σ}

theorem isCompactField_fixedVec (hΦ : IsCompactField Φ (closure Ω))
    (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (σ g x) = σ g (Φ x)) :
    IsCompactField (fun x : fixedVec σ H => toSubmodule (fixedVec σ H) (Φ x))
      (closure ((↑) ⁻¹' Ω)) := by
  have hcl : MapsTo ((↑) : fixedVec σ H → E) (closure ((↑) ⁻¹' Ω)) (closure Ω) :=
    continuous_subtype_val.closure_preimage_subset Ω
  have hm (x : fixedVec σ H) (hx : x ∈ closure ((↑) ⁻¹' Ω)) : Φ x ∈ fixedVec σ H := fun g hg => by
    rw [← hΦe g _ (hcl hx), x.2 g hg]
  refine ((IsCompactMapOn.comp hΦ continuous_subtype_val.continuousOn hcl).toSubmodule
    (F := fixedVec σ H) (isClosed_fixedVec H) fun x hx =>
      (fixedVec σ H).sub_mem x.2 (hm x hx)).congr fun x hx => Subtype.ext ?_
  rw [coe_toSubmodule_of_mem ((fixedVec σ H).sub_mem x.2 (hm x hx)), Submodule.coe_sub,
    coe_toSubmodule_of_mem (hm x hx)]

/-- The restriction of an equivariant field to fixed vectors has no new zeros. -/
theorem toSubmodule_ne_zero (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (σ g x) = σ g (Φ x))
    (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) (x : fixedVec σ H)
    (hx : x ∈ frontier (((↑) : fixedVec σ H → E) ⁻¹' Ω)) :
    toSubmodule (fixedVec σ H) (Φ x) ≠ 0 := by
  have hx' := continuous_subtype_val.frontier_preimage_subset Ω hx
  intro h
  refine hΦ0 _ hx' ?_
  have hm : Φ x ∈ fixedVec σ H := fun g hg => by
    rw [← hΦe g _ (frontier_subset_closure hx'), x.2 g hg]
  rw [toSubmodule_of_mem hm] at h
  exact congrArg Subtype.val h

/-- If `H` fixes no point of the frontier, the winding number on the vectors fixed by `H` is one. -/
theorem fixedWinding_eq_one (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hH : ∀ x ∈ frontier Ω, x ∉ fixedVec σ H) : fixedWinding σ H Φ Ω = 1 := by
  have h1 := degree_id_of_mem (E := fixedVec σ H) (hΩ.preimage continuous_subtype_val)
    (isBounded_preimage_coe hb) (p := 0) h0
  rw [degree_zero] at h1
  rw [← h1]
  exact windingNumber_congr fun x hx =>
    (hH _ (continuous_subtype_val.frontier_preimage_subset Ω hx) x.2).elim

variable (σ) in
/-- For the trivial group the winding number is that of the field on `E`. -/
theorem fixedWinding_bot (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (frontier Ω)) (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) :
    fixedWinding σ ⊥ Φ Ω = windingNumber Φ Ω := by
  rw [← windingNumber_conj (fixedVecBot σ) hΩ hb hΦ hΦ0]
  have hset : fixedVecBot σ '' Ω = ((↑) ⁻¹' Ω : Set (fixedVec σ (⊥ : Subgroup G))) :=
    (fixedVecBot σ).toEquiv.image_eq_preimage_symm Ω
  rw [hset]
  exact windingNumber_congr fun x _ => toSubmodule_of_mem (mem_fixedVec_bot _)

/-- Every ray from a point of a bounded neighbourhood of zero meets the frontier. The isotropy group
is constant along the ray. -/
theorem exists_mem_frontier_isotropyGroup_eq (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {x : E}
    (hx : x ∈ Ω) (hx0 : x ≠ 0) : ∃ y ∈ frontier Ω, isotropyGroup σ y = isotropyGroup σ x := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  let T : Set E := (fun t : ℝ => t • x) '' Ici 1
  have hT : IsPreconnected T := isPreconnected_Ici.image _ (by fun_prop)
  have h1 : (T ∩ Ω).Nonempty := ⟨x, ⟨1, mem_Ici.2 le_rfl, one_smul ℝ x⟩, hx⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h2 : (T ∩ Ωᶜ).Nonempty := by
    have h4 : 0 ≤ (|R| + 1) / ‖x‖ := by positivity
    refine ⟨(1 + (|R| + 1) / ‖x‖) • x, ⟨_, mem_Ici.2 (le_add_of_nonneg_right h4), rfl⟩,
      fun h => ?_⟩
    have h3 := hR _ h
    rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hn.ne'] at h3
    linarith [le_abs_self R]
  obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ : (T ∩ frontier Ω).Nonempty := by
    by_contra! h
    have h3 (y : E) (hy : y ∈ T) (hyΩ : y ∉ Ω) : y ∈ (closure Ω)ᶜ := fun hc =>
      (h.subset ⟨hy, hΩ.frontier_eq ▸ ⟨hc, hyΩ⟩⟩ : y ∈ (∅ : Set E))
    obtain ⟨z, hz, hzΩ⟩ := h2
    obtain ⟨y, -, hy1, hy2⟩ := hT Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
      (fun y hy => or_iff_not_imp_left.2 (h3 y hy)) h1 ⟨z, hz, h3 z hz hzΩ⟩
    exact hy2 (subset_closure hy1)
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
  refine ⟨_, hy, Subgroup.ext fun g => ?_⟩
  change σ g (t • x) = t • x ↔ σ g x = x
  rw [map_smul]
  exact (smul_right_injective E ht0).eq_iff

private theorem smul_coset_eq_iff {K : Subgroup G} (q : G ⧸ K) (a : G) :
    a • q = q ↔ q.out⁻¹ * a * q.out ∈ K := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  change (QuotientGroup.mk (a * q.out) : G ⧸ K) = QuotientGroup.mk q.out ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

section Formula

/-- The zero space, with its unique isotropy models. -/
private abbrev Z : Type := EuclideanSpace ℝ (Fin 0)

private def zeroModel (K : Subgroup G) :
    IsotropyModel (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) K where
  A := ContinuousLinearEquiv.refl ℝ _
  c := ContinuousMap.id _
  c_zero := rfl
  c_smul _ _ _ := rfl
  c_add _ _ := rfl
  eq_zero_of_c_eq_zero v _ := Subsingleton.elim v 0

private theorem orbitCoeff_zeroModel [Finite G] (K : Subgroup G)
    (L : fixedVec (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) H ≃L[ℝ] fixedVec (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) H) :
    (zeroModel K).orbitCoeff L = Nat.card (MulAction.fixedPoints H (G ⧸ K)) := by
  classical
  have := Fintype.ofFinite (G ⧸ K)
  have h1 (θ : Z → Z) : rowDegree L θ univ = 1 := by
    refine Eq.trans ?_ (brouwerDegree_id_sub_const
      (E := fixedVec (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) H) (c := 0) isOpen_univ (mem_univ _))
    exact brouwerDegree_congr_on fun x _ => Subsingleton.elim _ _
  have h2 (q : G ⧸ K) : (∀ a ∈ H, q.out⁻¹ * a * q.out ∈ K) ↔ q ∈ MulAction.fixedPoints H (G ⧸ K) :=
    ⟨fun h a => (smul_coset_eq_iff q a).2 (h a a.2),
      fun h a ha => (smul_coset_eq_iff q a).1 (h ⟨a, ha⟩)⟩
  rw [IsotropyModel.orbitCoeff, finsum_eq_sum_of_fintype]
  simp only [h1, h2]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The field on the product with the zero space. -/
private def zeroField (Φ : E → E) (p : Z × E) : Z × E := (0, p.2 - Φ p.2)

private theorem rowWinding_zeroField (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΦ : IsCompactField Φ (closure Ω)) (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (σ g x) = σ g (Φ x))
    (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0)
    (L : fixedVec (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) H ≃L[ℝ] fixedVec (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) H) :
    rowWinding σ L (zeroField Φ) (Prod.snd ⁻¹' Ω) = fixedWinding σ H Φ Ω := by
  let X := fixedVec (1 : G →* (Z ≃ₗᵢ[ℝ] Z)) H
  let j : fixedVec σ H →ₗᵢ[ℝ] X × fixedVec σ H :=
    { toLinearMap := LinearMap.inr ℝ _ _
      norm_map' := fun x => by simp [Prod.norm_def] }
  let S : Set (X × fixedVec σ H) := {p | ((p.1 : Z), (p.2 : E)) ∈ (Prod.snd ⁻¹' Ω : Set (Z × E))}
  have hsnd : Continuous fun p : X × fixedVec σ H => (p.2 : E) := by fun_prop
  have hS : IsOpen S := hΩ.preimage hsnd
  have hbS : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun p hp => ?_⟩
    have h1 := hR _ hp
    rw [Prod.norm_def, Subsingleton.elim p.1 0, norm_zero, max_eq_right (norm_nonneg _)]
    exact h1
  have hcl : MapsTo (fun p : X × fixedVec σ H => (p.2 : E)) (closure S) (closure Ω) :=
    hsnd.closure_preimage_subset Ω
  have hfr : MapsTo (fun p : X × fixedVec σ H => (p.2 : E)) (frontier S) (frontier Ω) :=
    hsnd.frontier_preimage_subset Ω
  have hm (p : X × fixedVec σ H) (hp : p ∈ closure S) : (p.2 : E) - Φ p.2 ∈ fixedVec σ H :=
    (fixedVec σ H).sub_mem p.2.2 fun g hg => by rw [← hΦe g _ (hcl hp), p.2.2 g hg]
  have h1 := windingNumber_id_sub_linearIsometry hS hbS j
    (A := fun p => toSubmodule (fixedVec σ H) ((p.2 : E) - Φ p.2))
    (((IsCompactMapOn.comp hΦ hsnd.continuousOn hcl).toSubmodule (isClosed_fixedVec H) hm).mono
      frontier_subset_closure) fun p hp h => by
        have h2 := congrArg Subtype.val (Prod.ext_iff.1 h).2
        replace h2 : (p.2 : E) = toSubmodule (fixedVec σ H) ((p.2 : E) - Φ p.2) := h2
        rw [coe_toSubmodule_of_mem (hm p (frontier_subset_closure hp))] at h2
        exact hΦ0 _ (hfr hp) (sub_eq_self.1 h2.symm)
  refine Eq.trans (windingNumber_congr fun p _ => ?_)
    (h1.trans (windingNumber_congr fun x hx => ?_))
  · exact Prod.ext (Subsingleton.elim _ _) rfl
  · have h2 : (x : E) ∈ closure Ω := frontier_subset_closure
      (continuous_subtype_val.frontier_preimage_subset Ω hx)
    have h3 : Φ x ∈ fixedVec σ H := fun g hg => by rw [← hΦe g _ h2, x.2 g hg]
    refine Subtype.ext ?_
    change (x : E) - toSubmodule (fixedVec σ H) ((x : E) - Φ x) = toSubmodule (fixedVec σ H) (Φ x)
    rw [coe_toSubmodule_of_mem ((fixedVec σ H).sub_mem x.2 h3), coe_toSubmodule_of_mem h3,
      sub_sub_cancel]

/-- **The winding numbers on all fixed spaces.** Let `Φ` be an equivariant compact vector field on a
bounded invariant open neighbourhood `Ω` of zero, without zeros on the frontier. There are integers
`b K`, zero unless `K` is an isotropy group of a point of the frontier, such that for all subgroups
`H` the winding number on the vectors fixed by `H` is `1 + ∑ b K * |(G / K)^H|`. -/
theorem exists_fixedWinding_eq_sum [Finite G] [Fintype (Subgroup G)] (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (h0 : (0 : E) ∈ Ω) (hΩi : ∀ g, ∀ x ∈ Ω, σ g x ∈ Ω) (hΦ : IsCompactField Φ (closure Ω))
    (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (σ g x) = σ g (Φ x)) (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0) :
    ∃ b : Subgroup G → ℤ, (∀ K, b K ≠ 0 → ∃ x ∈ frontier Ω, isotropyGroup σ x = K) ∧
      ∀ H : Subgroup G, fixedWinding σ H Φ Ω =
        1 + ∑ K, b K * Nat.card (MulAction.fixedPoints H (G ⧸ K)) := by
  classical
  let O : Set (Z × E) := Prod.snd ⁻¹' Ω
  have hO : IsOpen O := hΩ.preimage continuous_snd
  have hOb : Bornology.IsBounded O := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun p hp => ?_⟩
    rw [Prod.norm_def, Subsingleton.elim p.1 0, norm_zero, max_eq_right (norm_nonneg _)]
    exact hR _ hp
  have hcl : MapsTo Prod.snd (closure O) (closure Ω) := continuous_snd.closure_preimage_subset Ω
  have hfr : MapsTo Prod.snd (frontier O) (frontier Ω) :=
    continuous_snd.frontier_preimage_subset Ω
  let I := {K : Subgroup G // ∃ x ∈ frontier Ω, isotropyGroup σ x = K}
  have hc {Ψ : E → E} (hΨ : IsCompactField Ψ (closure Ω)) :
      IsCompactMapOn (zeroField Ψ) (closure O) :=
    (IsCompactMapOn.const (0 : Z)).prodMk (IsCompactMapOn.comp hΨ continuousOn_snd hcl)
  have he {Ψ : E → E} (hΨ : ∀ g, ∀ x ∈ closure Ω, Ψ (σ g x) = σ g (Ψ x)) (g : G) (p : Z × E)
      (hp : p ∈ closure O) : zeroField Ψ ((1 : G →* (Z ≃ₗᵢ[ℝ] Z)) g p.1, σ g p.2) =
        ((1 : G →* (Z ≃ₗᵢ[ℝ] Z)) g (zeroField Ψ p).1, σ g (zeroField Ψ p).2) := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change σ g p.2 - Ψ (σ g p.2) = σ g (p.2 - Ψ p.2)
    rw [hΨ g _ (hcl hp), map_sub]
  have hn {Ψ : E → E} (hΨ : ∀ x ∈ frontier Ω, Ψ x ≠ 0) (p : Z × E) (hp : p ∈ frontier O) :
      ((zeroField Ψ p).1, p.2 - (zeroField Ψ p).2) ≠ 0 := fun h => hΨ _ (hfr hp) (by
    have h1 : p.2 - (p.2 - Ψ p.2) = 0 := (Prod.ext_iff.1 h).2
    rwa [sub_sub_cancel] at h1)
  have hid0 : ∀ x ∈ frontier Ω, x ≠ 0 := fun x hx h => (hΩ.frontier_eq ▸ hx).2 (h ▸ h0)
  have hN : ({0} : Set (Z × E)) ∩ frontier O = ∅ := by
    ext p
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨h1, h2⟩
    exact hid0 _ (hfr h2) (by rw [show p = 0 from h1]; rfl)
  have := Fintype.ofFinite I
  obtain ⟨b, h⟩ := exists_rowWinding_sub_eq_sum (σ := σ) (τ := (1 : G →* (Z ≃ₗᵢ[ℝ] Z)))
    (ρ := (1 : G →* (Z ≃ₗᵢ[ℝ] Z))) (ι := I) (fun K => zeroModel K.1) hO hOb
    (fun g p hp => hΩi g _ hp) (isClosed_singleton (x := 0)) (fun g p hp => by
      rw [show p = 0 from hp]
      exact Prod.ext (Subsingleton.elim _ _) (map_zero _)) (fun _ _ _ => le_rfl)
    (fun p hp hpN _ => by
      have h1 : p.2 ≠ 0 := fun h1 => hpN (Prod.ext (Subsingleton.elim _ _) h1)
      obtain ⟨y, hy, h2⟩ := exists_mem_frontier_isotropyGroup_eq (σ := σ) hΩ hb hp h1
      refine ⟨⟨_, y, hy, rfl⟩, 1, Eq.trans ?_ (map_conj_one _).symm⟩
      change _ = isotropyGroup σ y
      rw [h2, inf_eq_right]
      exact fun g _ => Subsingleton.elim _ _)
    (hc hΦ) (hc (Ψ := fun x => x) .id) (he hΦe) (he fun _ _ _ => rfl) (hn hΦ0) (hn hid0)
    (Λ := fun _ => 0) (.const _) (by rw [hN]; exact fun _ _ _ _ h => h.elim)
    (by rw [hN]; exact fun _ _ _ h => h.elim) (by rw [hN]; exact fun _ h => h.elim)
    (by rw [hN]; exact fun _ h => h.elim)
  refine ⟨fun K => if hK : ∃ x ∈ frontier Ω, isotropyGroup σ x = K then b ⟨K, hK⟩ else 0,
    fun K hK => by
      by_contra h1
      exact hK (dite_eq_right h1), fun H => ?_⟩
  have h1 := h H (ContinuousLinearEquiv.refl ℝ _)
  have h2 : fixedWinding σ H (fun x => x) Ω = 1 := by
    have h3 := degree_id_of_mem (E := fixedVec σ H) (hΩ.preimage continuous_subtype_val)
      (isBounded_preimage_coe hb) (p := 0) h0
    rw [degree_zero] at h3
    rw [← h3]
    exact windingNumber_congr fun x _ => toSubmodule_of_mem x.2
  rw [rowWinding_zeroField H hΩ hb hΦ hΦe hΦ0, rowWinding_zeroField H hΩ hb .id
    (fun _ _ _ => rfl) hid0, h2, sub_eq_iff_eq_add'] at h1
  rw [h1]
  congr 1
  simp only [orbitCoeff_zeroModel]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun K => ∃ x ∈ frontier Ω, isotropyGroup σ x = K)
    fun K _ hK => ?_]
  · rw [Finset.sum_subtype (p := fun K => ∃ x ∈ frontier Ω, isotropyGroup σ x = K) _ (by simp)]
    exact Fintype.sum_congr _ _ fun K => by rw [dite_eq_left K.2]
  · by_contra h3
    exact hK (by rw [dite_eq_right h3, zero_mul])

end Formula

variable (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
  (hΩi : ∀ g, ∀ x ∈ Ω, σ g x ∈ Ω) (hΦ : IsCompactField Φ (closure Ω))
  (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (σ g x) = σ g (Φ x)) (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0)

include hΩ hb h0 hΩi hΦ hΦe hΦ0

/-- **Congruence on the fixed spaces.** The winding numbers on the vectors fixed by `H` and by `G`
agree modulo every common divisor `d` of the numbers `|(G / K)^H|` of points of `G / K` fixed by
`H`, for the isotropy groups `K ≠ G` of points of the frontier. -/
theorem dvd_fixedWinding_sub [Finite G] {d : ℤ}
    (hd : ∀ x ∈ frontier Ω, isotropyGroup σ x ≠ ⊤ →
      d ∣ Nat.card (MulAction.fixedPoints H (G ⧸ isotropyGroup σ x))) :
    d ∣ fixedWinding σ H Φ Ω - fixedWinding σ ⊤ Φ Ω := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  obtain ⟨b, hb0, h⟩ := exists_fixedWinding_eq_sum hΩ hb h0 hΩi hΦ hΦe hΦ0
  rw [h, h, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun K _ => ?_
  rw [← mul_sub]
  by_cases hbK : b K = 0
  · rw [hbK, zero_mul]; exact dvd_zero _
  obtain ⟨x, hx, rfl⟩ := hb0 K hbK
  refine Dvd.dvd.mul_left ?_ _
  by_cases hT : isotropyGroup σ x = ⊤
  · have hs : Subsingleton (G ⧸ isotropyGroup σ x) := by
      rw [hT]; exact QuotientGroup.subsingleton_quotient_top
    have h1 (M : Subgroup G) : MulAction.fixedPoints M (G ⧸ isotropyGroup σ x) = univ :=
      eq_univ_of_forall fun q a => Subsingleton.elim _ _
    rw [h1, h1, sub_self]
    exact dvd_zero _
  · have h1 : MulAction.fixedPoints (⊤ : Subgroup G) (G ⧸ isotropyGroup σ x) = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => hT (eq_top_iff.2 fun g _ => ?_)
      have h2 := (smul_coset_eq_iff q _).1 (hq ⟨q.out * g * q.out⁻¹, Subgroup.mem_top _⟩)
      rwa [mul_assoc q.out, inv_mul_cancel_left, inv_mul_cancel_right] at h2
    rw [h1]
    simpa using hd x hx hT

/-- **Comparison with the fixed points of the group.** The winding numbers of `Φ` and of its
restriction to the vectors fixed by `G` agree modulo every common divisor `d` of the indices
`|G / K|`, for the isotropy groups `K ≠ G` of points of the frontier. -/
theorem dvd_windingNumber_sub_fixedWinding_top [Finite G] {d : ℤ}
    (hd : ∀ x ∈ frontier Ω, isotropyGroup σ x ≠ ⊤ → d ∣ (isotropyGroup σ x).index) :
    d ∣ windingNumber Φ Ω - fixedWinding σ ⊤ Φ Ω := by
  rw [← fixedWinding_bot σ hΩ hb (hΦ.mono frontier_subset_closure) hΦ0]
  refine dvd_fixedWinding_sub ⊥ hΩ hb h0 hΩi hΦ hΦe hΦ0 fun x hx hT => ?_
  have h1 : MulAction.fixedPoints (⊥ : Subgroup G) (G ⧸ isotropyGroup σ x) = univ :=
    eq_univ_of_forall fun q a => by
      rw [Subsingleton.elim a 1, one_smul]
  rw [h1, Nat.card_congr (Equiv.Set.univ _)]
  exact hd x hx hT

end TopComb.LeraySchauder
