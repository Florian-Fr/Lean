module

public import TopComb.LeraySchauder.FixedWinding
public import TopComb.LeraySchauder.IsolatedZeros
public import TopComb.TransformationGroups.NonprincipalConnected
import TopComb.LeraySchauder.Degree
import TopComb.TransformationGroups.DenseChains
import Mathlib.GroupTheory.PGroup

/-!
# Winding numbers of equivariant fields for tori and for finite normalizer quotients

A group `G` acts by linear isometries on an inner product space `E` of arbitrary dimension, and `Φ`
is an equivariant compact vector field on a bounded invariant open neighbourhood of zero, without
zeros on the frontier.

* `TopComb.LeraySchauder.dvd_windingNumber_sub_of_isPGroup`: `γ(Φ) ≡ γ(Φ^G) mod p` for a finite
  `p`-group;
* `TopComb.LeraySchauder.exists_fixedWinding_eq_of_monotone`: along an increasing sequence of
  subgroups the winding numbers on the fixed spaces are eventually those of the common fixed space;
* `TopComb.LeraySchauder.windingNumber_eq_fixedWinding_of_isTorus`: `γ(Φ) = γ(Φ^T)` for a torus `T`;
* `TopComb.LeraySchauder.dvd_fixedWinding_sub_relIndex`: `γ(Φ^H)` and `γ(Φ^G)` agree modulo every
  common divisor of the numbers `[N(H) : N(H) ∩ K]`, for the isotropy groups `K ⊇ H`, `K ≠ G`, of
  points of the frontier, if `N(H) / H` is finite.

The torus is approximated by finite `p`-groups for every prime `p`. The statements are used in
Theorem 4.2 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps* (1996), for compact Lie groups.
-/

@[expose] public section

noncomputable section

open Set Metric Module Filter TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Ω : Set E} {Φ : E → E}

/-- The winding number on a fixed space depends only on the space. -/
theorem fixedWinding_congr {G' : Type*} [Group G'] {σ' : G' →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup G}
    {H' : Subgroup G'} (h : fixedVec σ H = fixedVec σ' H') :
    fixedWinding σ H Φ Ω = fixedWinding σ' H' Φ Ω := by
  have key (F F' : Submodule ℝ E) (h : F = F') :
      windingNumber (fun x : F => toSubmodule F (Φ x)) ((↑) ⁻¹' Ω) =
        windingNumber (fun x : F' => toSubmodule F' (Φ x)) ((↑) ⁻¹' Ω) := by
    subst h
    rfl
  exact key _ _ h

theorem fixedVec_comp_subtype_top (H : Subgroup G) :
    fixedVec (σ.comp H.subtype) ⊤ = fixedVec σ H :=
  Submodule.ext fun _ => ⟨fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _), fun h g _ => h g g.2⟩

section Region

variable (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
  (hΩi : ∀ g, ∀ x ∈ Ω, σ g x ∈ Ω) (hΦ : IsCompactField Φ (closure Ω))
  (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (σ g x) = σ g (Φ x)) (hΦ0 : ∀ x ∈ frontier Ω, Φ x ≠ 0)

include hΩ hb h0 hΩi hΦ hΦe hΦ0

/-- For a finite `p`-group the winding number of `Φ` and that of its restriction to the fixed
vectors agree modulo `p`. -/
theorem dvd_windingNumber_sub_of_isPGroup [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) :
    (p : ℤ) ∣ windingNumber Φ Ω - fixedWinding σ ⊤ Φ Ω := by
  refine dvd_windingNumber_sub_fixedWinding_top hΩ hb h0 hΩi hΦ hΦe hΦ0 fun x _ hx => ?_
  obtain ⟨n, hn⟩ := hG.index (isotropyGroup σ x)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hx (Subgroup.index_eq_one.1 (by rw [hn, pow_zero]))
  rw [hn]
  exact_mod_cast dvd_pow_self p hn0

omit h0 hΩi in
/-- **Increasing sequences of subgroups.** Let `P n` be an increasing sequence of subgroups, and let
the vectors fixed by all `P n` be the vectors fixed by `H`. For some `n` the winding numbers of an
equivariant field on the vectors fixed by `P n` and by `H` agree. -/
theorem exists_fixedWinding_eq_of_monotone {P : ℕ → Subgroup G} (hP : Monotone P) {H : Subgroup G}
    (hH : ∀ x, x ∈ fixedVec σ H ↔ ∀ n, x ∈ fixedVec σ (P n)) :
    ∃ n, fixedWinding σ (P n) Φ Ω = fixedWinding σ H Φ Ω := by
  classical
  let A : E → E := fun x => x - Φ x
  have hA : IsCompactMapOn A (closure Ω) := hΦ
  obtain ⟨C, hC, hmC⟩ := hA.2
  obtain ⟨m, hm, hle⟩ := (hΦ.mono frontier_subset_closure).exists_pos_forall_le_norm
    isClosed_frontier hΦ0
  let F := fixedVec σ H
  have hF : IsClosed (F : Set E) := isClosed_fixedVec H
  -- an approximation with values in a finite-dimensional space of vectors fixed by `H`
  obtain ⟨Q, hQ, R, hR, hRm⟩ := exists_schauderProjection (E := F)
    (K := ((↑) : F → E) ⁻¹' C) (hF.isClosedEmbedding_subtypeVal.isCompact_preimage hC) (half_pos hm)
  have hRc : ContinuousOn (fun y => R (toSubmodule F y)) (C ∩ F) := by
    refine hR.comp (Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (continuousOn_id.congr fun y hy => coe_toSubmodule_of_mem hy.2)) fun y hy => ?_
    change (toSubmodule F y : E) ∈ C
    rw [coe_toSubmodule_of_mem hy.2]
    exact hy.1
  obtain ⟨S, hS⟩ := exists_continuous_eqOn (hC.isClosed.inter hF) hRc
  have hSm (y : E) (hyC : y ∈ C) (hyF : y ∈ F) : ‖((S y : F) : E) - y‖ < m := by
    rw [hS ⟨hyC, hyF⟩]
    have h1 := hRm (toSubmodule F y) (by
      change (toSubmodule F y : E) ∈ C
      rwa [coe_toSubmodule_of_mem hyF])
    have h2 : ‖((R (toSubmodule F y) : F) : E) - (toSubmodule F y : E)‖ ≤ m / 2 := h1
    rw [coe_toSubmodule_of_mem hyF] at h2
    exact h2.trans_lt (half_lt_self hm)
  -- the common value
  have key (M : Subgroup G) (hFM : F ≤ fixedVec σ M)
      (hM : ∀ y ∈ C, y ∈ fixedVec σ M → ‖((S y : F) : E) - y‖ < m) :
      fixedWinding σ M Φ Ω = brouwerDegree (fun q : Q => q - S (A ((q : F) : E)))
        {q : Q | ((q : F) : E) ∈ Ω} 0 := by
    let j : Q →ₗᵢ[ℝ] fixedVec σ M :=
      { toFun := fun q => ⟨((q : F) : E), hFM (q : F).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun _ => rfl }
    have hcl : MapsTo ((↑) : fixedVec σ M → E) (closure ((↑) ⁻¹' Ω)) (closure Ω) :=
      continuous_subtype_val.closure_preimage_subset Ω
    refine windingNumber_eq_traceDegree (hΩ.preimage continuous_subtype_val)
      (isBounded_preimage_coe hb) j (G := fun x => S (A x))
      (S.continuous.comp_continuousOn (hA.1.comp continuous_subtype_val.continuousOn hcl))
      fun x hx => ?_
    have hx' := continuous_subtype_val.frontier_preimage_subset Ω hx
    have hxc := frontier_subset_closure hx'
    have hΦx : Φ x ∈ fixedVec σ M := fun g hg => by rw [← hΦe g _ hxc, x.2 g hg]
    rw [toSubmodule_of_mem hΦx]
    exact (hM (A x) (hmC hxc) ((fixedVec σ M).sub_mem x.2 hΦx)).trans_le (hle x hx')
  -- compactness
  let D : ℕ → Set E := fun n => C ∩ (fixedVec σ (P n) ∩ {y | m ≤ ‖((S y : F) : E) - y‖})
  have hDc (n : ℕ) : IsClosed (D n) := hC.isClosed.inter ((isClosed_fixedVec _).inter
    (isClosed_le continuous_const (by fun_prop)))
  obtain ⟨n, hn⟩ : ∃ n, D n = ∅ := by
    by_contra! h
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
      (fun n y hy => ⟨hy.1, fun g hg => hy.2.1 g (hP n.le_succ hg), hy.2.2⟩) h
      (hC.inter_right ((isClosed_fixedVec _).inter
        (isClosed_le continuous_const (by fun_prop)))) hDc
    rw [mem_iInter] at hy
    exact (hSm y (hy 0).1 ((hH y).2 fun n => (hy n).2.1)).not_ge (hy 0).2.2
  refine ⟨n, (key (P n) (fun x hx => (hH x).1 hx n) fun y hyC hyM => ?_).trans
    (key H le_rfl hSm).symm⟩
  by_contra h
  exact notMem_empty y (hn ▸ ⟨hyC, hyM, not_lt.1 h⟩)

omit hΩi hΦe in
private theorem windingNumber_eq_of_pi_circle {k : ℕ}
    {σ : (Fin k → Circle) →* (E ≃ₗᵢ[ℝ] E)} (hσ : ∀ x, Continuous fun g => σ g x)
    (hΩi : ∀ g, ∀ x ∈ Ω, σ g x ∈ Ω) (hΦe : ∀ g, ∀ x ∈ closure Ω, Φ (σ g x) = σ g (Φ x)) :
    windingNumber Φ Ω = fixedWinding σ ⊤ Φ Ω := by
  obtain ⟨p, hlt, hp⟩ :=
    Nat.exists_infinite_primes ((windingNumber Φ Ω - fixedWinding σ ⊤ Φ Ω).natAbs + 1)
  obtain ⟨P, hPm, hPd, hPf, hPp⟩ := exists_dense_pGroup_chain_torus k hp
  obtain ⟨n, hn⟩ := exists_fixedWinding_eq_of_monotone hΩ hb hΦ hΦe hΦ0 hPm (H := ⊤)
    fun x => by
      refine ⟨fun h n g _ => h g (Subgroup.mem_top g), fun h g _ => ?_⟩
      have hc : IsClosed {g | σ g x = x} := isClosed_eq (hσ x) continuous_const
      have h1 : closure (⋃ i, (P i : Set (Fin k → Circle))) ⊆ {g | σ g x = x} :=
        closure_minimal (iUnion_subset fun i g hg => h i g hg) hc
      exact h1 (hPd g)
  have := hPf n
  have := Fact.mk hp
  have h1 := dvd_windingNumber_sub_of_isPGroup (σ := σ.comp (P n).subtype) hΩ hb h0
    (fun g => hΩi g) hΦ (fun g => hΦe g) hΦ0 (hPp n)
  rw [fixedWinding_congr (fixedVec_comp_subtype_top (P n)), hn] at h1
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by simpa using hlt))

/-- **Tori.** Let a torus `T` in a compact Lie group act continuously. The winding number of an
equivariant field is the winding number of its restriction to the vectors fixed by `T`. -/
theorem windingNumber_eq_fixedWinding_of_isTorus [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hσ : ∀ x, Continuous fun g => σ g x)
    {T : Subgroup G} (hT : TauCeti.Lie.IsTorus T) :
    windingNumber Φ Ω = fixedWinding σ T Φ Ω := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hc := hT.isMulCommutative
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT.isConnected
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hT.isClosed)
  let f : (Fin k → Circle) →* G := T.subtype.comp e.symm.toMulEquiv.toMonoidHom
  have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
  rw [windingNumber_eq_of_pi_circle (σ := σ.comp f) hΩ hb h0 hΦ hΦ0
    (fun x => (hσ x).comp hf) (fun g => hΩi (f g)) fun g => hΦe (f g)]
  refine fixedWinding_congr (Submodule.ext fun x => ⟨fun h g hg => ?_, fun h g _ => ?_⟩)
  · have h1 := h (e ⟨g, hg⟩) (Subgroup.mem_top _)
    have h2 : f (e ⟨g, hg⟩) = g := congrArg Subtype.val (e.symm_apply_apply ⟨g, hg⟩)
    change σ (f (e ⟨g, hg⟩)) x = x at h1
    rwa [h2] at h1
  · exact h _ (e.symm g).2

omit h0 hΩi in
/-- The restriction to the vectors fixed by `N(H) / H` in the vectors fixed by `H`. -/
theorem fixedWinding_weylRep (H : Subgroup G) :
    fixedWinding (weylRep σ H) ⊤ (fun x : fixedVec σ H => toSubmodule (fixedVec σ H) (Φ x))
      ((↑) ⁻¹' Ω) = fixedWinding σ (Subgroup.normalizer (H : Set G)) Φ Ω := by
  let N := Subgroup.normalizer (H : Set G)
  have hHN : H ≤ N := Subgroup.le_normalizer
  have hle : fixedVec σ N ≤ fixedVec σ H := fun x hx g hg => hx g (hHN hg)
  let e : fixedVec σ N ≃ₗᵢ[ℝ] fixedVec (weylRep σ H) ⊤ :=
    { toFun := fun x => ⟨⟨x, hle x.2⟩, fun q _ => QuotientGroup.induction_on q fun g =>
        Subtype.ext (x.2 g g.2)⟩
      invFun := fun x => ⟨((x : fixedVec σ H) : E), fun g hg => congrArg Subtype.val
        (x.2 (QuotientGroup.mk ⟨g, hg⟩) (Subgroup.mem_top _))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  refine Eq.trans ?_ (windingNumber_conj e (hΩ.preimage continuous_subtype_val)
    (isBounded_preimage_coe hb) ((isCompactField_fixedVec N hΦ hΦe).mono frontier_subset_closure)
    (toSubmodule_ne_zero N hΦe hΦ0))
  have hset : e '' ((↑) ⁻¹' Ω) = ((↑) : fixedVec (weylRep σ H) ⊤ → fixedVec σ H) ⁻¹'
      ((↑) ⁻¹' Ω) := e.toEquiv.image_eq_preimage_symm _
  rw [hset]
  refine windingNumber_congr fun x hx => Subtype.ext (Subtype.ext ?_)
  have hx1 : ((x : fixedVec σ H) : E) ∈ closure Ω := frontier_subset_closure
    ((continuous_subtype_val.comp continuous_subtype_val).frontier_preimage_subset Ω hx)
  have h1 : Φ ((x : fixedVec σ H) : E) ∈ fixedVec σ N := fun g hg => by
    rw [← hΦe g _ hx1]
    exact congrArg Φ ((e.symm x).2 g hg)
  have h2 : toSubmodule (fixedVec σ H) (Φ ((x : fixedVec σ H) : E)) =
      ⟨Φ ((x : fixedVec σ H) : E), hle h1⟩ := toSubmodule_of_mem (hle h1)
  have h3 : toSubmodule (fixedVec σ H) (Φ ((x : fixedVec σ H) : E)) ∈
      fixedVec (weylRep σ H) ⊤ := by
    rw [h2]
    exact fun q _ => QuotientGroup.induction_on q fun g => Subtype.ext (h1 g g.2)
  change ((toSubmodule (fixedVec (weylRep σ H) ⊤)
    (toSubmodule (fixedVec σ H) (Φ ((x : fixedVec σ H) : E))) : fixedVec σ H) : E) =
      toSubmodule (fixedVec σ N) (Φ ((x : fixedVec σ H) : E))
  rw [coe_toSubmodule_of_mem h3, h2, coe_toSubmodule_of_mem h1]

/-- **Congruence for a subgroup with finite Weyl group.** Let `N(H) / H` be finite. The winding
numbers on the vectors fixed by `H` and by `G` agree modulo every common divisor `d` of the numbers
`|N(H, K)| = [N(H) : N(H) ∩ K]`, for the isotropy groups `K ≠ G` of points of the frontier that
contain `H`. The group `G` can be infinite. -/
theorem dvd_fixedWinding_sub_relIndex (H : Subgroup G)
    (hH : H.relIndex (Subgroup.normalizer (H : Set G)) ≠ 0) {d : ℤ}
    (hd : ∀ x ∈ frontier Ω, H ≤ isotropyGroup σ x → isotropyGroup σ x ≠ ⊤ →
      d ∣ (isotropyGroup σ x).relIndex (Subgroup.normalizer (H : Set G))) :
    d ∣ fixedWinding σ H Φ Ω - fixedWinding σ ⊤ Φ Ω := by
  let N := Subgroup.normalizer (H : Set G)
  have : Finite (N ⧸ H.subgroupOf N) := Nat.finite_of_card_ne_zero hH
  -- the finite group `N(H) / H`
  have h1 : d ∣ fixedWinding σ H Φ Ω - fixedWinding σ N Φ Ω := by
    rw [← fixedWinding_weylRep hΩ hb hΦ hΦe hΦ0 H]
    refine dvd_windingNumber_sub_fixedWinding_top (σ := weylRep σ H)
      (hΩ.preimage continuous_subtype_val) (isBounded_preimage_coe hb) h0
      (fun q x hx => QuotientGroup.induction_on q fun g => hΩi g _ hx)
      (isCompactField_fixedVec H hΦ hΦe) (fun q x hx => QuotientGroup.induction_on q fun g => ?_)
      (toSubmodule_ne_zero H hΦe hΦ0) fun x hx hT => ?_
    · have hx1 := continuous_subtype_val.frontier_preimage_subset Ω hx
      have h2 : (isotropyGroup (weylRep σ H) x).comap (QuotientGroup.mk' _) =
          (isotropyGroup σ (x : E)).subgroupOf N := Subgroup.ext fun g => Subtype.ext_iff
      have h3 : (isotropyGroup (weylRep σ H) x).index = (isotropyGroup σ (x : E)).relIndex N := by
        rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), h2]
        rfl
      rw [h3]
      refine hd _ hx1 x.2 fun h4 => hT (Subgroup.index_eq_one.1 ?_)
      rw [h3, h4, Subgroup.relIndex_top_left]
    · have hx1 := continuous_subtype_val.closure_preimage_subset Ω hx
      have h2 : Φ x ∈ fixedVec σ H := fun a ha => by rw [← hΦe a _ hx1, x.2 a ha]
      refine Subtype.ext ?_
      change (toSubmodule (fixedVec σ H) (Φ (σ g x)) : E) = σ g (toSubmodule (fixedVec σ H) (Φ x))
      rw [hΦe g _ hx1, coe_toSubmodule_of_mem h2,
        coe_toSubmodule_of_mem (apply_mem_fixedVec_of_mem_normalizer σ H g.2 h2)]
  by_cases hc : ∃ x ∈ frontier Ω, N ≤ isotropyGroup σ x ∧ isotropyGroup σ x ≠ ⊤
  · obtain ⟨x, hx, hN, hT⟩ := hc
    have h2 := hd x hx (Subgroup.le_normalizer.trans hN) hT
    rw [Subgroup.relIndex_eq_one.2 hN, Nat.cast_one] at h2
    exact h2.trans (one_dvd _)
  · push Not at hc
    rwa [fixedWinding_congr (H := N) (σ' := σ) (H' := ⊤) (Φ := Φ) (Ω := Ω)
      (le_antisymm (fun x hx => ?_)
      fun x hx g _ => hx g (Subgroup.mem_top g))] at h1
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    -- the ray through `x`
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s • x ∈ Ω := nhdsWithin_le_nhds
      ((show Continuous fun s : ℝ => s • x by fun_prop).continuousAt.preimage_mem_nhds
        (hΩ.mem_nhds (by rwa [zero_smul])))
    obtain ⟨s, hs, hs0⟩ := (h2.and self_mem_nhdsWithin).exists
    have hs0' : s ≠ 0 := ne_of_gt hs0
    obtain ⟨y, hy, hyx⟩ := exists_mem_frontier_isotropyGroup_eq (σ := σ) hΩ hb hs
      (smul_ne_zero hs0' hx0)
    have h3 : isotropyGroup σ (s • x) = isotropyGroup σ x := Subgroup.ext fun g => by
      change σ g (s • x) = s • x ↔ σ g x = x
      rw [map_smul]
      exact (smul_right_injective E hs0').eq_iff
    have h4 := hc y hy (by rw [hyx, h3]; exact fun g hg => hx g hg)
    rw [hyx, h3] at h4
    exact fun g _ => (h4.ge (Subgroup.mem_top g) : g ∈ isotropyGroup σ x)

end Region

end TopComb.LeraySchauder
