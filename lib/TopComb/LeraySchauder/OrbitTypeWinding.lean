module

public import TopComb.LeraySchauder.OrbitTypeProduct
public import TopComb.LeraySchauder.WindingNumber
import TopComb.LeraySchauder.Degree
import TopComb.LeraySchauder.NearbySubspace
import TopComb.LeraySchauder.OrbitTypeComparison

/-!
# Winding numbers of equivariant fields with several orbit types

A finite group `G` acts by linear isometries on an inner product space `E` of arbitrary dimension
and on two Euclidean spaces `V` and `W`. A compact map `A : V × E → W × E` gives the field
`(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))` from `V × E` to `W × E`. If the field is equivariant, it has a
restriction to the vectors fixed by a subgroup `H`, and an isomorphism `L` of `V^H` and `W^H` gives
the winding number `TopComb.LeraySchauder.rowWinding` of this restriction.

* `TopComb.LeraySchauder.exists_rowWinding_sub_eq_sum`: the difference of the winding numbers of two
  equivariant fields on a region is `∑ b i * (D i).orbitCoeff L`, with integers `b i` that do not
  depend on `H`;
* `TopComb.LeraySchauder.nonempty_isotropyModel_of_mem_regionTypes`: the isotropy models exist;
* `TopComb.LeraySchauder.dvd_windingNumber_prod_sub`: the winding numbers on `V × E` agree modulo
  every common divisor of the indices `|G / K|`, for the orbit types with `dim V^K = dim W^K`.

The compact maps are approximated by maps into `W × Q` for a finite-dimensional invariant subspace
`Q` of `E`. The orthogonal projection to `Q` is equivariant, and the isotropy models on `V × Q` are
stabilizations of those on `V`. The setting is that of Remark 4.1 of A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps* (1996).
-/

@[expose] public section

noncomputable section

open Set Metric Module Filter TauCeti TopComb.OrbitDegree
open scoped Topology RealInnerProductSpace

namespace TopComb.LeraySchauder

section ToSubmodule

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- A vector of the subspace `F` as an element of `F`, and zero for the other vectors. -/
def toSubmodule (F : Submodule ℝ E) (x : E) : F := if h : x ∈ F then ⟨x, h⟩ else 0

theorem toSubmodule_of_mem {F : Submodule ℝ E} {x : E} (h : x ∈ F) : toSubmodule F x = ⟨x, h⟩ :=
  dite_eq_left h

theorem coe_toSubmodule_of_mem {F : Submodule ℝ E} {x : E} (h : x ∈ F) :
    (toSubmodule F x : E) = x := by rw [toSubmodule_of_mem h]

/-- A compact map with values in a closed subspace is compact as a map to this subspace. -/
theorem IsCompactMapOn.toSubmodule {F : Submodule ℝ E} (hF : IsClosed (F : Set E)) {A : X → E}
    {s : Set X} (hA : IsCompactMapOn A s) (h : ∀ x ∈ s, A x ∈ F) :
    IsCompactMapOn (fun x => toSubmodule F (A x)) s := by
  obtain ⟨K, hK, hm⟩ := hA.2
  refine ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (hA.1.congr fun x hx => coe_toSubmodule_of_mem (h x hx)), Subtype.val ⁻¹' K,
    hF.isClosedEmbedding_subtypeVal.isCompact_preimage hK, fun x hx => ?_⟩
  change (LeraySchauder.toSubmodule F (A x) : E) ∈ K
  rw [coe_toSubmodule_of_mem (h x hx)]
  exact hm hx

end ToSubmodule

section Invariant

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Q : Submodule ℝ E}

theorem isClosed_fixedVec (H : Subgroup G) : IsClosed (fixedVec σ H : Set E) := by
  have h : (fixedVec σ H : Set E) = ⋂ g ∈ H, {x | σ g x = x} := by
    ext x
    simp only [mem_iInter]
    rfl
  rw [h]
  exact isClosed_biInter fun g _ => isClosed_eq (σ g).continuous continuous_id

/-- The action on an invariant subspace. -/
def subRep (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q) : G →* (Q ≃ₗᵢ[ℝ] Q) where
  toFun g :=
    { toFun := fun x => ⟨σ g x, hQ g x x.2⟩
      invFun := fun x => ⟨σ g⁻¹ x, hQ g⁻¹ x x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun _ => Subtype.ext (rep_inv_apply_self g _)
      right_inv := fun _ => Subtype.ext (rep_apply_inv_self g _)
      norm_map' := fun x => (σ g).norm_map x }
  map_one' := LinearIsometryEquiv.ext fun x => Subtype.ext (by
    change σ 1 (x : E) = x
    rw [map_one]; rfl)
  map_mul' g h := LinearIsometryEquiv.ext fun x => Subtype.ext (rep_mul_apply g h (x : E))

@[simp] theorem coe_subRep_apply (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q) (g : G) (x : Q) :
    (subRep hQ g x : E) = σ g x := rfl

/-- The orthogonal projection to an invariant subspace is equivariant. -/
theorem orthogonalProjectionOnto_rep [FiniteDimensional ℝ Q] (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q) (g : G)
    (y : E) : Q.orthogonalProjectionOnto (σ g y) = subRep hQ g (Q.orthogonalProjectionOnto y) := by
  refine Subtype.ext ?_
  refine Q.eq_starProjection_of_mem_of_inner_eq_zero (hQ g _ (Subtype.property _)) fun w hw => ?_
  change ⟪σ g y - σ g (Q.starProjection y), w⟫ = 0
  rw [← map_sub, ← rep_apply_inv_self (ρ := σ) g w, LinearIsometryEquiv.inner_map_map]
  exact Submodule.inner_left_of_mem_orthogonal (hQ g⁻¹ w hw)
    (Q.sub_starProjection_mem_orthogonal y)

/-- **Invariant approximation.** For a finite group the points of a compact set are uniformly close
to their orthogonal projections to a finite-dimensional invariant subspace. -/
theorem exists_invariant_projection [Finite G] (σ : G →* (E ≃ₗᵢ[ℝ] E)) {C : Set E}
    (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Submodule ℝ E) (_ : FiniteDimensional ℝ Q), (∀ g, ∀ x ∈ Q, σ g x ∈ Q) ∧
      ∀ y ∈ C, ‖(Q.orthogonalProjectionOnto y : E) - y‖ < ε := by
  obtain ⟨Q₁, hQ₁, P, -, hP⟩ := exists_schauderProjection hC (half_pos hε)
  have hc (g : G) : IsCompactOperator (fun x => σ g x - σ g x) := by
    simp only [sub_self]
    exact isCompactOperator_zero
  obtain ⟨Q, hQ, hle, hi, -⟩ := exists_invariant_finiteDimensional σ σ hc Q₁ one_pos
  refine ⟨Q, hQ, fun g x hx => hi g ▸ ⟨x, hx, rfl⟩, fun y hy => ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_trans ?_ (hP y hy)
  have h1 := Q.dist_starProjection_eq_infDist y
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm _ y]
  exact h1.trans_le (infDist_le_dist_of_mem (hle (P y).2))

end Invariant

section LowerBound

variable {V W E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup E]
  [ProperSpace V]

/-- Let `A` be compact on a closed bounded set and let the field `(A₁ (t, x, y), y - A₂ (t, x, y))`
have no zeros there. The norm of the field is bounded from below. -/
theorem exists_pos_forall_le_norm_field {S : Set (ℝ × (V × E))} (hS : IsClosed S)
    (hb : Bornology.IsBounded S) {A : ℝ × (V × E) → W × E} (hA : IsCompactMapOn A S)
    (h0 : ∀ p ∈ S, ((A p).1, p.2.2 - (A p).2) ≠ 0) :
    ∃ m > 0, ∀ p ∈ S, m ≤ ‖((A p).1, p.2.2 - (A p).2)‖ := by
  by_contra! h
  obtain ⟨K, hK, hm⟩ := hA.2
  choose p hp hlt using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hC : IsCompact (closure ((fun q : ℝ × (V × E) => (q.1, q.2.1)) '' S)) := by
    refine Bornology.IsBounded.isCompact_closure ?_
    exact ((LipschitzWith.prod_fst.isBounded_image hb).prod (LipschitzWith.prod_fst.isBounded_image
      (LipschitzWith.prod_snd.isBounded_image hb))).subset (by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, ⟨q.2, ⟨q, hq, rfl⟩, rfl⟩⟩)
  obtain ⟨⟨⟨t, v⟩, w, y⟩, -, φ, hφ, hlim⟩ := (hC.prod hK).tendsto_subseq
    (x := fun n => (((p n).1, (p n).2.1), A (p n))) fun n =>
      ⟨subset_closure ⟨p n, hp n, rfl⟩, hm (hp n)⟩
  have h1 : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 t) :=
    ((continuous_fst.comp continuous_fst).tendsto _).comp hlim
  have h2 : Tendsto (fun n => (p (φ n)).2.1) atTop (𝓝 v) :=
    ((continuous_snd.comp continuous_fst).tendsto _).comp hlim
  have h3 : Tendsto (fun n => A (p (φ n))) atTop (𝓝 (w, y)) :=
    (continuous_snd.tendsto _).comp hlim
  have h4 : Tendsto (fun n => ((A (p n)).1, (p n).2.2 - (A (p n)).2)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h5 := h4.comp hφ.tendsto_atTop
  have h6 : Tendsto (fun n => (p (φ n)).2.2) atTop (𝓝 y) := by
    have := ((continuous_snd.tendsto _).comp h5).add ((continuous_snd.tendsto _).comp h3)
    simpa [Function.comp_def] using this
  have h7 : Tendsto (fun n => p (φ n)) atTop (𝓝 (t, v, y)) := h1.prodMk_nhds (h2.prodMk_nhds h6)
  have h8 : (t, v, y) ∈ S := hS.mem_of_tendsto h7 (Eventually.of_forall fun n => hp _)
  have h9 : Tendsto (fun n => A (p (φ n))) atTop (𝓝 (A (t, v, y))) :=
    (hA.1 _ h8).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h7, Eventually.of_forall fun n => hp _⟩)
  have h10 := tendsto_nhds_unique h9 h3
  refine h0 _ h8 ?_
  rw [h10]
  refine Prod.ext ?_ (sub_self y)
  have a1 : Tendsto (fun n => (A (p (φ n))).1) atTop (𝓝 w) := (continuous_fst.tendsto _).comp h3
  have a2 : Tendsto (fun n => (A (p (φ n))).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp h5
  exact tendsto_nhds_unique a1 a2

end LowerBound

variable {G V W E : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup G}

variable (σ) in
/-- The restriction of the field `(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))` to the vectors fixed by `H`,
with the isomorphism `L` of `V^H` and `W^H`. -/
def rowField (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) (A : V × E → W × E)
    (p : fixedVec τ H × fixedVec σ H) : fixedVec τ H × fixedVec σ H :=
  (L.symm (toSubmodule _ (A (p.1, p.2)).1), p.2 - toSubmodule _ (A (p.1, p.2)).2)

variable (σ) in
/-- **The winding number on the vectors fixed by `H`** of the field
`(x, y) ↦ (A₁ (x, y), y - A₂ (x, y))` from `V × E` to `W × E`, on the frontier of `Ω`. The spaces of
fixed vectors of `V` and `W` are identified by `L`. -/
def rowWinding (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) (A : V × E → W × E) (Ω : Set (V × E)) : ℤ :=
  windingNumber (rowField σ L A) {p | ((p.1 : V), (p.2 : E)) ∈ Ω}

/-- The finite-dimensional approximation of a field. -/
def projectedField (Q : Submodule ℝ E) [FiniteDimensional ℝ Q] (A : V × E → W × E)
    (x : WithLp 2 (V × Q)) : WithLp 2 (W × Q) :=
  WithLp.toLp 2 ((A (x.fst, x.snd)).1, x.snd - Q.orthogonalProjectionOnto (A (x.fst, x.snd)).2)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **Finite-dimensional reduction.** Let the projection to the invariant subspace `Q` move the
values of `A₂` by less than the norm of the field on the frontier. The winding number on the vectors
fixed by `H` is the degree of the approximation on the vectors of `V × Q` fixed by `H`. -/
theorem rowWinding_eq_rowDegree {Ω : Set (V × E)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {A : V × E → W × E} (hA : IsCompactMapOn A (closure Ω))
    (hAe : ∀ g, ∀ p ∈ closure Ω, A (τ g p.1, σ g p.2) = (ρ g (A p).1, σ g (A p).2)) {m : ℝ}
    (hm : ∀ p ∈ frontier Ω, m ≤ ‖((A p).1, p.2 - (A p).2)‖) {Q : Submodule ℝ E}
    [FiniteDimensional ℝ Q] (hQ : ∀ g, ∀ x ∈ Q, σ g x ∈ Q)
    (hQm : ∀ p ∈ closure Ω, ‖(Q.orthogonalProjectionOnto (A p).2 : E) - (A p).2‖ < m)
    (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) :
    rowWinding σ L A Ω = rowDegree (prodFixed (subRep hQ) L) (projectedField Q A)
      {x | (x.fst, (x.snd : E)) ∈ Ω} := by
  let κ : fixedVec τ H × fixedVec σ H → V × E := fun p => (p.1, p.2)
  have hκ : Continuous κ := by fun_prop
  let S : Set (fixedVec τ H × fixedVec σ H) := κ ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage hκ
  have hbS : Bornology.IsBounded S := by
    refine (isBounded_iff_forall_norm_le.2 ?_)
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    exact ⟨R, fun p hp => hR _ hp⟩
  have hcl : MapsTo κ (closure S) (closure Ω) := hκ.closure_preimage_subset Ω
  have hfr : MapsTo κ (frontier S) (frontier Ω) := hκ.frontier_preimage_subset Ω
  let P := Q.orthogonalProjectionOnto
  have hm1 (p) (hp : p ∈ closure S) : (A (κ p)).1 ∈ fixedVec ρ H := fun g hg => by
    have h1 := hAe g _ (hcl hp)
    rw [show (τ g (κ p).1, σ g (κ p).2) = κ p from Prod.ext (p.1.2 g hg) (p.2.2 g hg)] at h1
    exact (congrArg Prod.fst h1).symm
  have hm2 (p) (hp : p ∈ closure S) : (A (κ p)).2 ∈ fixedVec σ H := fun g hg => by
    have h1 := hAe g _ (hcl hp)
    rw [show (τ g (κ p).1, σ g (κ p).2) = κ p from Prod.ext (p.1.2 g hg) (p.2.2 g hg)] at h1
    exact (congrArg Prod.snd h1).symm
  have hm3 (p) (hp : p ∈ closure S) : P (A (κ p)).2 ∈ fixedVec (subRep hQ) H := fun g hg => by
    rw [← orthogonalProjectionOnto_rep hQ, hm2 p hp g hg]
  -- the compact parts of the two fields
  have hAκ : IsCompactMapOn (fun p => A (κ p)) (closure S) := hA.comp hκ.continuousOn hcl
  have hc1 : IsCompactMapOn (fun p => L.symm (toSubmodule (fixedVec ρ H) (A (κ p)).1))
      (closure S) :=
    ((hAκ.continuous_comp continuous_fst).toSubmodule (isClosed_fixedVec H) hm1).continuous_comp
      L.symm.continuous
  have hc2 : IsCompactMapOn (fun p => toSubmodule (fixedVec σ H) (A (κ p)).2) (closure S) :=
    (hAκ.continuous_comp continuous_snd).toSubmodule (isClosed_fixedVec H) hm2
  have hc3 : IsCompactMapOn (fun p => toSubmodule (fixedVec (subRep hQ) H) (P (A (κ p)).2))
      (closure S) := (hAκ.continuous_comp (P.continuous.comp continuous_snd)).toSubmodule
    (isClosed_fixedVec H) hm3
  have hc0 : IsCompactMapOn (Prod.fst : fixedVec τ H × fixedVec σ H → fixedVec τ H)
      (closure S) := by
    have : ProperSpace (fixedVec τ H) := FiniteDimensional.proper ℝ _
    exact ⟨continuousOn_fst, _,
      (LipschitzWith.prod_fst.isBounded_image hbS.closure).isCompact_closure,
      fun p hp => subset_closure ⟨p, hp, rfl⟩⟩
  let j : fixedVec τ H × fixedVec (subRep hQ) H →ₗᵢ[ℝ] fixedVec τ H × fixedVec σ H :=
    { toFun := fun q => (q.1, ⟨((q.2 : Q) : E), fun g hg => congrArg Subtype.val (q.2.2 g hg)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun q => rfl }
  let B : fixedVec τ H × fixedVec σ H → fixedVec τ H × fixedVec (subRep hQ) H := fun p =>
    (p.1 - L.symm (toSubmodule (fixedVec ρ H) (A (κ p)).1),
      toSubmodule (fixedVec (subRep hQ) H) (P (A (κ p)).2))
  have hB : IsCompactMapOn B (closure S) := (hc0.sub hc1).prodMk hc3
  -- the linear homotopy
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p) (hp : p ∈ frontier S) :
      (1 - t) • rowField σ L A p + t • (p - j (B p)) ≠ 0 := by
    intro h
    have hp' := frontier_subset_closure hp
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := congrArg Subtype.val (Prod.ext_iff.1 h).2
    replace h1 : (1 - t) • L.symm (toSubmodule (fixedVec ρ H) (A (κ p)).1) +
      t • (p.1 - (p.1 - L.symm (toSubmodule (fixedVec ρ H) (A (κ p)).1))) = 0 := h1
    replace h2 : (1 - t) • ((p.2 : E) - toSubmodule (fixedVec σ H) (A (κ p)).2) +
      t • ((p.2 : E) - ((toSubmodule (fixedVec (subRep hQ) H) (P (A (κ p)).2) : Q) : E)) = 0 := h2
    rw [sub_sub_cancel, ← add_smul, sub_add_cancel, one_smul, map_eq_zero_iff _ L.symm.injective,
      toSubmodule_of_mem (hm1 p hp')] at h1
    replace h1 : (A (κ p)).1 = 0 := congrArg Subtype.val h1
    rw [coe_toSubmodule_of_mem (hm2 p hp'), coe_toSubmodule_of_mem (hm3 p hp')] at h2
    have h3 : (p.2 : E) - (A (κ p)).2 = t • ((P (A (κ p)).2 : E) - (A (κ p)).2) := by
      rw [← sub_eq_zero, ← h2]; module
    have h4 := hm _ (hfr hp)
    rw [show ‖((A (κ p)).1, (κ p).2 - (A (κ p)).2)‖ = ‖(p.2 : E) - (A (κ p)).2‖ by
      rw [h1, Prod.norm_def, norm_zero]
      exact max_eq_right (norm_nonneg _), h3, norm_smul, Real.norm_of_nonneg ht.1] at h4
    exact (h4.trans (mul_le_of_le_one_left (norm_nonneg _) ht.2)).not_gt (hQm _ (hcl hp'))
  have hjB (p) (hp : p ∈ frontier S) : p - j (B p) ≠ 0 := by
    have := hseg 1 ⟨zero_le_one, le_rfl⟩ p hp
    rwa [sub_self, zero_smul, one_smul, zero_add] at this
  have e1 : rowWinding σ L A Ω = windingNumber (fun p => p - j (B p)) S := by
    refine windingNumber_eq_of_segment hS hbS ?_ ?_ hseg
    · refine ((hc0.sub hc1).prodMk hc2 |>.mono frontier_subset_closure).congr fun p _ => ?_
      exact Prod.ext rfl (sub_sub_cancel _ _)
    · exact ((hB.continuous_comp j.continuous).mono frontier_subset_closure).congr fun p _ =>
        sub_sub_cancel _ _
  have hfj : MapsTo j (frontier (j ⁻¹' S)) (frontier S) := j.continuous.frontier_preimage_subset S
  have hcj : MapsTo j (closure (j ⁻¹' S)) (closure S) := j.continuous.closure_preimage_subset S
  rw [e1, windingNumber_id_sub_linearIsometry hS hbS j (hB.mono frontier_subset_closure)
      fun p hp => sub_ne_zero.1 (hjB p hp),
    windingNumber_eq_brouwerDegree (Φ := fun y => y - B (j y)) (hS.preimage j.continuous)
      (isBounded_preimage_linearIsometry j hbS)
      (continuousOn_id.sub (hB.1.comp j.continuous.continuousOn hcj)) fun q hq h =>
        hjB _ (hfj hq) (by rw [← map_sub, h, map_zero])]
  refine (rowDegree_prod_eq L (U := {x : WithLp 2 (V × Q) | (x.fst, (x.snd : E)) ∈ Ω})
    fun q hq => ?_).symm
  have hq' : j q ∈ closure S := subset_closure hq
  refine withLp_prod_ext ?_ ?_
  · change (A (κ (j q))).1 = L (q.1 - (q.1 - L.symm (toSubmodule (fixedVec ρ H) (A (κ (j q))).1)))
    rw [sub_sub_cancel, L.apply_symm_apply, coe_toSubmodule_of_mem (hm1 _ hq')]
  · change (q.2 : Q) - P (A (κ (j q))).2 =
      q.2 - (toSubmodule (fixedVec (subRep hQ) H) (P (A (κ (j q))).2) : Q)
    rw [coe_toSubmodule_of_mem (hm3 _ hq')]

/-- **Relative degree formula for winding numbers.** A finite group acts on the Euclidean spaces `V`
and `W` and on the inner product space `E`. Let the compact maps `A` and `A'` give equivariant
fields from `V × E` to `W × E` on the closure of the bounded invariant open set `Ω`, without zeros
on the frontier, and let the compact map `Λ` give an equivariant homotopy between them without zeros
on `N ∩ frontier Ω`. Let `dim V^K ≤ dim W^K` for all isotropy groups `K` of points of `Ω \ N`, and
let `D i` be isotropy models for groups that represent all orbit types in `Ω \ N` for which equality
holds. There are integers `b i` such that for all subgroups `H` with `dim V^H = dim W^H` the
difference of the winding numbers on the vectors fixed by `H` is `∑ i, b i * (D i).orbitCoeff`. -/
theorem exists_rowWinding_sub_eq_sum [Finite G] {ι : Type*} [Fintype ι] {K : ι → Subgroup G}
    (D : ∀ i, IsotropyModel τ ρ (K i)) {Ω N : Set (V × E)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ p ∈ Ω, (τ g p.1, σ g p.2) ∈ Ω) (hN : IsClosed N)
    (hNi : ∀ g, ∀ p ∈ N, (τ g p.1, σ g p.2) ∈ N)
    (hd : ∀ p ∈ Ω, p ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
      finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))
    (hK : ∀ p ∈ Ω, p ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) =
      finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) →
        ∃ i, ∃ g : G, isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 =
          (K i).map (MulAut.conj g).toMonoidHom) {A A' : V × E → W × E}
    (hA : IsCompactMapOn A (closure Ω)) (hA' : IsCompactMapOn A' (closure Ω))
    (hAe : ∀ g, ∀ p ∈ closure Ω, A (τ g p.1, σ g p.2) = (ρ g (A p).1, σ g (A p).2))
    (hAe' : ∀ g, ∀ p ∈ closure Ω, A' (τ g p.1, σ g p.2) = (ρ g (A' p).1, σ g (A' p).2))
    (hA0 : ∀ p ∈ frontier Ω, ((A p).1, p.2 - (A p).2) ≠ 0)
    (hA0' : ∀ p ∈ frontier Ω, ((A' p).1, p.2 - (A' p).2) ≠ 0) {Λ : ℝ × (V × E) → W × E}
    (hΛ : IsCompactMapOn Λ (Icc 0 1 ×ˢ (N ∩ frontier Ω)))
    (hΛe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N ∩ frontier Ω,
      Λ (t, τ g p.1, σ g p.2) = (ρ g (Λ (t, p)).1, σ g (Λ (t, p)).2))
    (hΛ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N ∩ frontier Ω, ((Λ (t, p)).1, p.2 - (Λ (t, p)).2) ≠ 0)
    (hΛA : ∀ p ∈ N ∩ frontier Ω, Λ (0, p) = A p)
    (hΛA' : ∀ p ∈ N ∩ frontier Ω, Λ (1, p) = A' p) :
    ∃ b : ι → ℤ, ∀ (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H),
      rowWinding σ L A Ω - rowWinding σ L A' Ω = ∑ i, b i * (D i).orbitCoeff L := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  -- a common lower bound
  have hbf : Bornology.IsBounded (Icc (0 : ℝ) 1 ×ˢ frontier Ω) :=
    (isBounded_Icc 0 1).prod (hb.closure.subset frontier_subset_closure)
  have hsnd : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ frontier Ω) (closure Ω) := fun p hp =>
    frontier_subset_closure hp.2
  obtain ⟨m₁, hm₁, h₁⟩ := exists_pos_forall_le_norm_field (A := fun p => A p.2)
    (isClosed_Icc.prod isClosed_frontier) hbf (hA.comp continuousOn_snd hsnd)
    fun p hp => hA0 _ hp.2
  obtain ⟨m₂, hm₂, h₂⟩ := exists_pos_forall_le_norm_field (A := fun p => A' p.2)
    (isClosed_Icc.prod isClosed_frontier) hbf (hA'.comp continuousOn_snd hsnd)
    fun p hp => hA0' _ hp.2
  obtain ⟨m₃, hm₃, h₃⟩ := exists_pos_forall_le_norm_field
    (isClosed_Icc.prod (hN.inter isClosed_frontier))
    (hbf.subset (prod_mono_right inter_subset_right)) hΛ fun p hp => hΛ0 _ hp.1 _ hp.2
  let m := min m₁ (min m₂ m₃)
  have hm : 0 < m := lt_min hm₁ (lt_min hm₂ hm₃)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the invariant subspace
  obtain ⟨C₁, hC₁, k₁⟩ := hA.2
  obtain ⟨C₂, hC₂, k₂⟩ := hA'.2
  obtain ⟨C₃, hC₃, k₃⟩ := hΛ.2
  obtain ⟨Q, hQf, hQ, hQm⟩ := exists_invariant_projection σ
    (((hC₁.union hC₂).union hC₃).image continuous_snd) hm
  have q₁ (p) (hp : p ∈ closure Ω) : ‖(Q.orthogonalProjectionOnto (A p).2 : E) - (A p).2‖ < m :=
    hQm _ ⟨_, Or.inl (Or.inl (k₁ hp)), rfl⟩
  have q₂ (p) (hp : p ∈ closure Ω) : ‖(Q.orthogonalProjectionOnto (A' p).2 : E) - (A' p).2‖ < m :=
    hQm _ ⟨_, Or.inl (Or.inr (k₂ hp)), rfl⟩
  have q₃ (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (N ∩ frontier Ω)) :
      ‖(Q.orthogonalProjectionOnto (Λ p).2 : E) - (Λ p).2‖ < m := hQm _ ⟨_, Or.inr (k₃ hp), rfl⟩
  -- the finite-dimensional problem
  let κ : WithLp 2 (V × Q) → V × E := fun x => (x.fst, x.snd)
  have hκ : Continuous κ := continuous_withLp_fst.prodMk
    (continuous_subtype_val.comp continuous_withLp_snd)
  have hcl : MapsTo κ (closure (κ ⁻¹' Ω)) (closure Ω) := hκ.closure_preimage_subset Ω
  have hfr : MapsTo κ (frontier (κ ⁻¹' Ω)) (frontier Ω) := hκ.frontier_preimage_subset Ω
  have hbU : Bornology.IsBounded (κ ⁻¹' Ω) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    refine isBounded_iff_forall_norm_le.2 ⟨2 * R, fun x hx => ?_⟩
    have h1 := hR _ hx
    have h2 : ‖x.fst‖ ≤ R := (le_max_left _ _).trans h1
    have h3 : ‖x.snd‖ ≤ R := (le_max_right _ _).trans h1
    have h4 := WithLp.prod_norm_sq_eq_of_L2 x
    refine abs_le_of_sq_le_sq' ?_ (by linarith [norm_nonneg x.fst]) |>.2
    nlinarith [norm_nonneg x.fst, norm_nonneg x.snd]
  have hne (a : W × E) (y : Q) (h1 : m ≤ ‖(a.1, (y : E) - a.2)‖)
      (h2 : ‖(Q.orthogonalProjectionOnto a.2 : E) - a.2‖ < m) :
      WithLp.toLp 2 (a.1, y - Q.orthogonalProjectionOnto a.2) ≠ 0 := by
    intro h
    have h3 := Prod.ext_iff.1 (WithLp.toLp_injective 2 (h.trans (WithLp.toLp_zero 2).symm))
    have h4 : a.1 = 0 := h3.1
    have h5 : y = Q.orthogonalProjectionOnto a.2 := sub_eq_zero.1 h3.2
    rw [h4, h5, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h1
    exact h1.not_gt h2
  have hcont {X : Type _} [TopologicalSpace X] {s : Set X} {a : X → W × E} {y : X → Q}
      (ha : ContinuousOn a s) (hy : ContinuousOn y s) : ContinuousOn
        (fun x => WithLp.toLp 2 ((a x).1, y x - Q.orthogonalProjectionOnto (a x).2)) s :=
    continuousOn_toLp_prod (continuous_fst.comp_continuousOn ha) (hy.sub
      (Q.orthogonalProjectionOnto.continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn ha)))
  have hequiv (g : G) (a a' : W × E) (y : Q) (h : a' = (ρ g a.1, σ g a.2)) :
      WithLp.toLp 2 (a'.1, subRep hQ g y - Q.orthogonalProjectionOnto a'.2) =
        prodRep ρ (subRep hQ) g (WithLp.toLp 2 (a.1, y - Q.orthogonalProjectionOnto a.2)) := by
    subst h
    refine withLp_prod_ext rfl ?_
    change subRep hQ g y - Q.orthogonalProjectionOnto (σ g a.2) =
      subRep hQ g (y - Q.orthogonalProjectionOnto a.2)
    rw [orthogonalProjectionOnto_rep hQ, map_sub]
  obtain ⟨b, hbd⟩ := exists_rowDegree_sub_eq_sum (τ := prodRep τ (subRep hQ))
    (ρ := prodRep ρ (subRep hQ)) (fun i => (D i).prodModel (subRep hQ)) (U := κ ⁻¹' Ω)
    (N := κ ⁻¹' N) (hΩ.preimage hκ) hbU (fun g x hx => hΩi g _ hx) (hN.preimage hκ)
    (fun g x hx => hNi g _ hx) (fun x hx hxN => by
      rw [finrank_fixedVec_prodRep, finrank_fixedVec_prodRep, isotropyGroup_prodRep]
      have h1 : isotropyGroup (subRep hQ) x.snd = isotropyGroup σ (x.snd : E) :=
        Subgroup.ext fun g => Subtype.ext_iff
      rw [h1]
      exact Nat.add_le_add_right (hd _ hx hxN) _) (fun x hx hxN h => by
      rw [finrank_fixedVec_prodRep, finrank_fixedVec_prodRep, isotropyGroup_prodRep] at h
      have h1 : isotropyGroup (subRep hQ) x.snd = isotropyGroup σ (x.snd : E) :=
        Subgroup.ext fun g => Subtype.ext_iff
      rw [h1] at h
      rw [isotropyGroup_prodRep, h1]
      exact hK _ hx hxN (Nat.add_right_cancel h))
    (Φ := projectedField Q A) (Ψ := projectedField Q A')
    (hcont (hA.1.comp hκ.continuousOn hcl) continuous_withLp_snd.continuousOn)
    (hcont (hA'.1.comp hκ.continuousOn hcl) continuous_withLp_snd.continuousOn)
    (fun g x hx => hequiv g _ _ _ (hAe g _ (hcl hx)))
    (fun g x hx => hequiv g _ _ _ (hAe' g _ (hcl hx)))
    (fun x hx => hne _ _ ((min_le_left _ _).trans (h₁ (0, κ x) ⟨hz, hfr hx⟩))
      (q₁ _ (frontier_subset_closure (hfr hx))))
    (fun x hx => hne _ _ (((min_le_right _ _).trans (min_le_left _ _)).trans
      (h₂ (0, κ x) ⟨hz, hfr hx⟩)) (q₂ _ (frontier_subset_closure (hfr hx))))
    (Λ := fun p => WithLp.toLp 2 ((Λ (p.1, κ p.2)).1,
      p.2.snd - Q.orthogonalProjectionOnto (Λ (p.1, κ p.2)).2))
    (hcont (a := fun p : ℝ × WithLp 2 (V × Q) => Λ (p.1, κ p.2))
      (hΛ.1.comp (continuous_fst.prodMk (hκ.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, hp.2.1, hfr hp.2.2⟩)
      (continuous_withLp_snd.comp continuous_snd).continuousOn)
    (fun g t ht x hx => hequiv g _ _ _ (hΛe g t ht _ ⟨hx.1, hfr hx.2⟩))
    (fun t ht x hx => hne _ _ (((min_le_right _ _).trans (min_le_right _ _)).trans
      (h₃ (t, κ x) ⟨ht, hx.1, hfr hx.2⟩)) (q₃ _ ⟨ht, hx.1, hfr hx.2⟩))
    (fun x hx => by
      change WithLp.toLp 2 ((Λ (0, κ x)).1, x.snd - Q.orthogonalProjectionOnto (Λ (0, κ x)).2) = _
      rw [hΛA _ ⟨hx.1, hfr hx.2⟩]
      rfl)
    (fun x hx => by
      change WithLp.toLp 2 ((Λ (1, κ x)).1, x.snd - Q.orthogonalProjectionOnto (Λ (1, κ x)).2) = _
      rw [hΛA' _ ⟨hx.1, hfr hx.2⟩]
      rfl)
  refine ⟨b, fun H L => ?_⟩
  have h1 := hbd H (prodFixed (subRep hQ) L)
  simp only [IsotropyModel.orbitCoeff_prodModel] at h1
  rw [← h1, rowWinding_eq_rowDegree hΩ hb hA hAe (fun p hp => (min_le_left _ _).trans
      (h₁ (0, p) ⟨hz, hp⟩)) hQ q₁ L,
    rowWinding_eq_rowDegree hΩ hb hA' hAe' (fun p hp => ((min_le_right _ _).trans
      (min_le_left _ _)).trans (h₂ (0, p) ⟨hz, hp⟩)) hQ q₂ L]
  rfl

variable (τ ρ σ) in
/-- The isotropy groups `K` of points of `Ω \ N` with `dim V^K = dim W^K`. -/
def regionTypes (Ω N : Set (V × E)) : Set (Subgroup G) :=
  {K | ∃ p ∈ Ω, p ∉ N ∧ isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 = K ∧
    finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K)}

omit [FiniteDimensional ℝ V] in
/-- Near a point `(x, y)` the isotropy groups of the points `(x + s t, y)`, for small `s > 0`, are
the isotropy groups of `t` in the isotropy group of `(x, y)`. -/
theorem exists_isotropyGroup_add_smul_eq [Finite G] {O : Set (V × E)} (hO : IsOpen O) {p : V × E}
    (hp : p ∈ O) (t : V) : ∃ s : ℝ, (p.1 + s • t, p.2) ∈ O ∧
      isotropyGroup τ (p.1 + s • t) ⊓ isotropyGroup σ p.2 =
        isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2 ⊓ isotropyGroup τ t := by
  have hc : Continuous fun s : ℝ => (p.1 + s • t, p.2) := by fun_prop
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (p.1 + s • t, p.2) ∈ O := by
    refine nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_))
    rwa [zero_smul, add_zero]
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ g, τ g p.1 ≠ p.1 → τ g (p.1 + s • t) ≠ p.1 + s • t := by
    rw [eventually_all]
    intro g
    by_cases hg : τ g p.1 = p.1
    · exact Eventually.of_forall fun _ h => (h hg).elim
    · have h3 : IsOpen {s : ℝ | τ g (p.1 + s • t) ≠ p.1 + s • t} :=
        isOpen_ne_fun ((τ g).continuous.comp (by fun_prop)) (by fun_prop)
      have h4 : (0 : ℝ) ∈ {s : ℝ | τ g (p.1 + s • t) ≠ p.1 + s • t} := by
        rw [mem_ofPred_eq, zero_smul, add_zero]
        exact hg
      filter_upwards [nhdsWithin_le_nhds (h3.mem_nhds h4)] with s hs _
      exact hs
  obtain ⟨s, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨s, h3, ?_⟩
  ext g
  constructor
  · rintro ⟨h7, h8⟩
    have h9 : τ g p.1 = p.1 := by
      by_contra h9
      exact h4 g h9 h7
    refine ⟨⟨h9, h8⟩, ?_⟩
    have h10 : τ g (p.1 + s • t) = p.1 + s • t := h7
    rw [map_add, map_smul, h9] at h10
    exact smul_right_injective _ (ne_of_gt (show 0 < s from h5)) (add_left_cancel h10)
  · rintro ⟨⟨h7, h8⟩, h9⟩
    refine ⟨?_, h8⟩
    change τ g (p.1 + s • t) = p.1 + s • t
    rw [map_add, map_smul, show τ g p.1 = p.1 from h7, show τ g t = t from h9]

/-- **Existence of the models.** Let `dim V^K ≤ dim W^K` for all isotropy groups `K` of points of
`Ω \ N`. There are isotropy models for the groups for which equality holds. The dimensions at points
near a given one are those needed for the construction of the model in the normal directions. -/
theorem nonempty_isotropyModel_of_mem_regionTypes [Finite G] {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {Ω N : Set (V × E)}
    (hΩ : IsOpen Ω) (hN : IsClosed N)
    (hd : ∀ p ∈ Ω, p ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
      finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2))) {K : Subgroup G}
    (hK : K ∈ regionTypes τ ρ σ Ω N) : Nonempty (IsotropyModel τ ρ K) := by
  obtain ⟨p, hp, hpN, h1, he⟩ := hK
  refine exists_isotropyModel τ ρ K he fun t => ?_
  obtain ⟨M, h2, h3⟩ : ∃ M : Subgroup G, M = K ⊓ isotropyGroup τ t ∧
      finrank ℝ (fixedVec τ M) ≤ finrank ℝ (fixedVec ρ M) := by
    obtain ⟨s, h2, h3⟩ := exists_isotropyGroup_add_smul_eq (τ := τ) (σ := σ) (hΩ.sdiff hN)
      (p := p) ⟨hp, hpN⟩ t
    exact ⟨_, h3.trans (congrArg (· ⊓ isotropyGroup τ t) h1), hd (p.1 + s • t, p.2) h2.1 h2.2⟩
  subst h2
  exact h3

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- All vectors are fixed by the trivial group. -/
theorem mem_fixedVec_bot (v : V) : v ∈ fixedVec τ (⊥ : Subgroup G) := fun g hg => by
  rw [Subgroup.mem_bot.1 hg, map_one]; rfl

omit [FiniteDimensional ℝ V] in
variable (τ) in
/-- The isometry of a representation with the space of vectors fixed by the trivial group. -/
def fixedVecBot : V ≃ₗᵢ[ℝ] fixedVec τ (⊥ : Subgroup G) where
  toFun v := ⟨v, mem_fixedVec_bot v⟩
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

variable (τ ρ) in
/-- An isomorphism of `V` and `W` as an isomorphism of the vectors fixed by the trivial group. -/
def botEquiv (T : V ≃L[ℝ] W) : fixedVec τ (⊥ : Subgroup G) ≃L[ℝ] fixedVec ρ (⊥ : Subgroup G) :=
  (fixedVecBot τ).symm.toContinuousLinearEquiv.trans
    (T.trans (fixedVecBot ρ).toContinuousLinearEquiv)

omit [FiniteDimensional ℝ W] in
/-- For the trivial group the winding number is that of the field on `V × E`. -/
theorem rowWinding_bot (T : V ≃L[ℝ] W) {A : V × E → W × E} {Ω : Set (V × E)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hA : IsCompactMapOn A (closure Ω))
    (hA0 : ∀ p ∈ frontier Ω, ((A p).1, p.2 - (A p).2) ≠ 0) :
    rowWinding σ (botEquiv τ ρ T) A Ω =
      windingNumber (fun p => (T.symm (A p).1, p.2 - (A p).2)) Ω := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let e : V × E ≃ₗᵢ[ℝ] fixedVec τ (⊥ : Subgroup G) × fixedVec σ (⊥ : Subgroup G) :=
    { toLinearEquiv := (fixedVecBot τ).toLinearEquiv.prodCongr (fixedVecBot σ).toLinearEquiv
      norm_map' := fun _ => rfl }
  have hc : IsCompactField (fun p => (T.symm (A p).1, p.2 - (A p).2)) (frontier Ω) := by
    have h1 : IsCompactMapOn (Prod.fst : V × E → V) (closure Ω) :=
      ⟨continuousOn_fst, _, (LipschitzWith.prod_fst.isBounded_image hb.closure).isCompact_closure,
        fun p hp => subset_closure ⟨p, hp, rfl⟩⟩
    refine ((h1.sub ((hA.continuous_comp continuous_fst).continuous_comp
      T.symm.continuous)).prodMk (hA.continuous_comp continuous_snd) |>.mono
        frontier_subset_closure).congr fun p _ => ?_
    exact Prod.ext rfl (sub_sub_cancel _ _)
  rw [← windingNumber_conj e hΩ hb hc fun p hp h => hA0 p hp (Prod.ext
    ((map_eq_zero_iff _ T.symm.injective).1 (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)]
  have hset : e '' Ω = {p : fixedVec τ (⊥ : Subgroup G) × fixedVec σ (⊥ : Subgroup G) |
      ((p.1 : V), (p.2 : E)) ∈ Ω} := e.toEquiv.image_eq_preimage_symm Ω
  rw [hset]
  refine windingNumber_congr fun p _ => Prod.ext ?_ ?_
  · change (botEquiv τ ρ T).symm (toSubmodule _ (A (p.1, p.2)).1) = fixedVecBot τ (T.symm _)
    rw [toSubmodule_of_mem (mem_fixedVec_bot _)]
    rfl
  · change p.2 - toSubmodule _ (A (p.1, p.2)).2 = fixedVecBot σ ((p.2 : E) - _)
    rw [toSubmodule_of_mem (mem_fixedVec_bot _)]
    rfl

/-- **Congruence of winding numbers.** Let two equivariant fields from `V × E` to `W × E` be
equivariantly homotopic on `N`, as in `exists_rowWinding_sub_eq_sum`, let `dim V^K ≤ dim W^K` for
the isotropy groups `K` of the points of `Ω \ N`, and identify `V` and `W` by the linear isomorphism
`T`, not necessarily equivariant. The winding numbers are congruent modulo every common divisor `d`
of the indices `|G / K|` of the isotropy groups of points of `Ω \ N` with `dim V^K = dim W^K`. -/
theorem dvd_windingNumber_prod_sub [Finite G] {V W : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {Ω N : Set (V × E)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩi : ∀ g, ∀ p ∈ Ω, (τ g p.1, σ g p.2) ∈ Ω)
    (hN : IsClosed N) (hNi : ∀ g, ∀ p ∈ N, (τ g p.1, σ g p.2) ∈ N)
    (hd : ∀ p ∈ Ω, p ∉ N → finrank ℝ (fixedVec τ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)) ≤
      finrank ℝ (fixedVec ρ (isotropyGroup τ p.1 ⊓ isotropyGroup σ p.2)))
    {A A' : V × E → W × E}
    (hA : IsCompactMapOn A (closure Ω)) (hA' : IsCompactMapOn A' (closure Ω))
    (hAe : ∀ g, ∀ p ∈ closure Ω, A (τ g p.1, σ g p.2) = (ρ g (A p).1, σ g (A p).2))
    (hAe' : ∀ g, ∀ p ∈ closure Ω, A' (τ g p.1, σ g p.2) = (ρ g (A' p).1, σ g (A' p).2))
    (hA0 : ∀ p ∈ frontier Ω, ((A p).1, p.2 - (A p).2) ≠ 0)
    (hA0' : ∀ p ∈ frontier Ω, ((A' p).1, p.2 - (A' p).2) ≠ 0) {Λ : ℝ × (V × E) → W × E}
    (hΛ : IsCompactMapOn Λ (Icc 0 1 ×ˢ (N ∩ frontier Ω)))
    (hΛe : ∀ g, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N ∩ frontier Ω,
      Λ (t, τ g p.1, σ g p.2) = (ρ g (Λ (t, p)).1, σ g (Λ (t, p)).2))
    (hΛ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ N ∩ frontier Ω, ((Λ (t, p)).1, p.2 - (Λ (t, p)).2) ≠ 0)
    (hΛA : ∀ p ∈ N ∩ frontier Ω, Λ (0, p) = A p)
    (hΛA' : ∀ p ∈ N ∩ frontier Ω, Λ (1, p) = A' p) (T : V ≃L[ℝ] W) {d : ℤ}
    (hdvd : ∀ K ∈ regionTypes τ ρ σ Ω N, d ∣ K.index) :
    d ∣ windingNumber (fun p => (T.symm (A p).1, p.2 - (A p).2)) Ω -
      windingNumber (fun p => (T.symm (A' p).1, p.2 - (A' p).2)) Ω := by
  classical
  have := Fintype.ofFinite (regionTypes τ ρ σ Ω N)
  obtain ⟨b, h⟩ := exists_rowWinding_sub_eq_sum (ι := regionTypes τ ρ σ Ω N)
    (fun K => (nonempty_isotropyModel_of_mem_regionTypes hΩ hN hd K.2).some) hΩ hb hΩi hN hNi hd
    (fun p hp hpN he => ⟨⟨_, p, hp, hpN, rfl, he⟩, 1, (map_conj_one _).symm⟩) hA hA' hAe hAe' hA0
    hA0' hΛ hΛe hΛ0 hΛA hΛA'
  rw [← rowWinding_bot (τ := τ) (ρ := ρ) (σ := σ) T hΩ hb hA hA0,
    ← rowWinding_bot (τ := τ) (ρ := ρ) (σ := σ) T hΩ hb hA' hA0', h]
  exact Finset.dvd_sum fun K _ =>
    Dvd.dvd.mul_left ((hdvd K K.2).trans (IsotropyModel.dvd_orbitCoeff_bot _ _)) _

end TopComb.LeraySchauder
