module

public import TopComb.Arrangement.ConeModel
public import TopComb.Arrangement.TripleFiveLemma
public import Mathlib.Data.Fintype.Order

/-!
# The Čech cohomology of a union of subspaces

Let `A` be a flat system in `V` indexed by a finite partially ordered set `L` with a largest
element whose subspace is `V` (`TopComb.FlatSystem`), and let `f` be the map from the model of `A`
to the one-point compactification `V⁺` (`TopComb.FlatSystem.toOnePoint`). For every lower set `G`
of `L`, with the union `U_G` of the subspaces `W a`, `a ∈ G`, the map `f` induces isomorphisms

`Ȟⁿ(V⁺, U_G ∪ {∞}; M) → Ȟⁿ(model, part G; M)`

(`TopComb.FlatSystem.bijective_cohomologyMap_part`). For the lower set of all `a ≤ K` the group on
the right only sees the ball of `W K`, since the pieces over the elements `x < K` can be pushed to
the vertex of `K` in the sphere of the model (`TopComb.FlatSystem.subsingleton_lowerPiece`). The
general case follows by adding the elements of `G` one after the other: if `K` is maximal in `G`,
then `(U_G, U_{G ∖ K})` is by excision the pair `(W K, U_{< K})`, and the same holds in the model.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint unitInterval

namespace TopComb.FlatSystem

open Cech

variable {L V : Type} [PartialOrder L] [Fintype L] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (A : FlatSystem L V) [TopologicalSpace L] [DiscreteTopology L]
  {R : Type} [CommRing R] (M : ModuleCat.{0} R)

instance : CompactSpace A.model := isCompact_iff_compactSpace.1 A.isCompact_model

/-! ### The ball over an element -/

section Ball

variable (K : L)

omit [Fintype L] [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] in
/-- A vector of the subspace with the index `K`, together with the function `0`, satisfies the
conditions of the model. -/
theorem isConePoint_zero (v : A.space K) : A.IsConePoint K v 0 :=
  ⟨v.2, fun _ => le_rfl, fun _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩

/-- The unit ball of `W K` in the model: `v ↦ (K, v, 0)`. -/
def ballMap (v : Metric.closedBall (0 : A.space K) 1) : A.model :=
  ⟨(K, v.1, 0), A.isConePoint_zero K v.1, by
    have h := mem_closedBall_zero_iff.1 v.2
    simpa [size] using h⟩

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] in
/-- The size of the image of a vector of the unit ball is its norm. -/
theorem size_ballMap (v : Metric.closedBall (0 : A.space K) 1) :
    size (A.ballMap K v).1 = ‖v.1‖ := by
  simp [size, ballMap]

/-- The unit ball of a subspace is a closed subset of the model. -/
theorem isClosedEmbedding_ballMap : IsClosedEmbedding (A.ballMap K) := by
  have := FiniteDimensional.proper_real (A.space K)
  refine Continuous.isClosedEmbedding ?_ fun v w h => ?_
  · unfold ballMap
    fun_prop
  · have h₁ : ((v.1 : A.space K) : V) = (w.1 : A.space K) := congrArg (fun p => p.1.2.1) h
    exact Subtype.ext (Subtype.ext h₁)

/-- The sphere in the unit ball of `W K`. -/
def ballSphere : Set (Metric.closedBall (0 : A.space K) 1) := {v | ‖v.1‖ = 1}

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] in
/-- The points of the unit ball that are mapped to the sphere of the model are the points of the
unit sphere. -/
theorem preimage_ballMap_sphere : A.ballMap K ⁻¹' A.sphere = A.ballSphere K := by
  ext v
  exact (A.size_ballMap K v).congr_left

/-- The unit ball of `W K` modulo its sphere is the one-point compactification of `W K`. -/
theorem bijective_cohomologyInMap_ball (n : ℕ)
    (h₁ : univ ⊆ (A.toOnePoint ∘ A.ballMap K) ⁻¹' A.unionPart (Iic K))
    (h₂ : A.ballSphere K ⊆ (A.toOnePoint ∘ A.ballMap K) ⁻¹' A.unionPart ∅) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n
      (A.continuous_toOnePoint.comp (A.isClosedEmbedding_ballMap K).continuous)
      (punit_equivariant _) (subset_univ (A.ballSphere K)) (A.unionPart_mono (empty_subset _))
      h₁ h₂).hom := by
  have := FiniteDimensional.proper_real (A.space K)
  have hval : ∀ v : Metric.closedBall (0 : A.space K) 1, ‖v.1‖ ≠ 1 →
      A.toOnePoint (A.ballMap K v) = (((1 - ‖v.1‖)⁻¹ • v.1 : A.space K) : V) := by
    intro v hv
    rw [toOnePoint_of_ne (by rwa [size_ballMap]), size_ballMap]
    simp [combination, ballMap]
  have hinf : ∀ v : Metric.closedBall (0 : A.space K) 1, ‖v.1‖ = 1 →
      A.toOnePoint (A.ballMap K v) = ∞ := fun v hv =>
    toOnePoint_of_eq (by rwa [size_ballMap])
  have hsurj : ∀ v : V, v ∈ A.space K → ∃ w : Metric.closedBall (0 : A.space K) 1,
      A.toOnePoint (A.ballMap K w) = v := by
    intro v hv
    have hpos : 0 < 1 + ‖v‖ := by positivity
    have hn : ‖(1 + ‖v‖)⁻¹ • (⟨v, hv⟩ : A.space K)‖ = 1 - (1 + ‖v‖)⁻¹ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, ← Submodule.norm_coe]
      field_simp
      ring
    have hlt : 1 - (1 + ‖v‖)⁻¹ < 1 := sub_lt_self 1 (inv_pos.2 hpos)
    refine ⟨⟨(1 + ‖v‖)⁻¹ • (⟨v, hv⟩ : A.space K), mem_closedBall_zero_iff.2 (hn.trans_le hlt.le)⟩,
      (hval _ (hn.trans_lt hlt).ne).trans ?_⟩
    refine congrArg ((↑) : V → OnePoint V) ?_
    change (((1 - ‖(1 + ‖v‖)⁻¹ • (⟨v, hv⟩ : A.space K)‖)⁻¹ •
      (1 + ‖v‖)⁻¹ • (⟨v, hv⟩ : A.space K) : A.space K) : V) = v
    rw [hn, sub_sub_cancel, inv_inv, smul_inv_smul₀ hpos.ne']
  have hpre : (A.toOnePoint ∘ A.ballMap K) ⁻¹' A.unionPart ∅ = A.ballSphere K := by
    ext v
    rw [mem_preimage, unionPart_empty, mem_singleton_iff]
    refine ⟨fun h => ?_, hinf v⟩
    by_contra hv
    exact OnePoint.coe_ne_infty _ ((hval v hv).symm.trans h)
  have hc := A.continuous_toOnePoint.comp (A.isClosedEmbedding_ballMap K).continuous
  have hYmem : ∀ v : V, (v : OnePoint V) ∈ A.unionPart (Iic K) → v ∈ A.space K := fun v hv => by
    obtain ⟨a, ha, hva⟩ := A.coe_mem_unionPart.1 hv
    exact A.mono ha hva
  by_cases hne : (A.ballSphere K).Nonempty
  · have hY : IsClosed (A.unionPart (Iic K)) := A.isClosed_unionPart _
    have : CompactSpace (A.unionPart (Iic K)) := isCompact_iff_compactSpace.1 hY.isCompact
    let q : Metric.closedBall (0 : A.space K) 1 → A.unionPart (Iic K) :=
      fun v => ⟨A.toOnePoint (A.ballMap K v), h₁ (mem_univ v)⟩
    have hq : Continuous q := hc.subtype_mk _
    have hqs : Function.Surjective q := by
      rintro ⟨z, hz⟩
      induction z using OnePoint.rec with
      | infty => exact ⟨hne.some, Subtype.ext (hinf _ hne.some_mem)⟩
      | coe v =>
        obtain ⟨w, hw⟩ := hsurj v (hYmem v hz)
        exact ⟨w, Subtype.ext hw⟩
    have hinj : InjOn q (A.ballSphere K)ᶜ := by
      intro v hv w hw h
      have h' : A.toOnePoint (A.ballMap K v) = A.toOnePoint (A.ballMap K w) :=
        congrArg Subtype.val h
      rw [hval v hv, hval w hw] at h'
      have h' := Subtype.ext (OnePoint.coe_injective h')
      have hlt : ∀ u : Metric.closedBall (0 : A.space K) 1, ‖u.1‖ ≠ 1 → 0 < 1 - ‖u.1‖ :=
        fun u hu => sub_pos.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 u.2) hu)
      have hv' := hlt v hv
      have hw' := hlt w hw
      have hn := congrArg norm h'
      rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hv'.le,
        Real.norm_of_nonneg hw'.le, inv_mul_eq_div, inv_mul_eq_div,
        div_eq_div_iff hv'.ne' hw'.ne'] at hn
      have hn' : ‖v.1‖ = ‖w.1‖ := by linarith
      rw [hn'] at h'
      exact Subtype.ext (smul_right_injective _ (inv_ne_zero hw'.ne') h')
    have hb := bijective_cohomologyMap_of_relHomeomorph M n hq hqs
      (B := Subtype.val ⁻¹' A.unionPart ∅) hpre hinj
    rw [← bijective_cohomologyInMap_univ_iff] at hb
    have hv := bijective_cohomologyInMap_of_isClosedEmbedding M n hY.isClosedEmbedding_subtypeVal
      Subtype.range_coe (A.unionPart_mono (empty_subset (Iic K))) rfl
    rw [cohomologyInMap_comp_eq (f := q) (g := Subtype.val) (A' := univ)
      (B' := Subtype.val ⁻¹' A.unionPart ∅) (A'' := A.unionPart (Iic K)) hq (punit_equivariant _)
      continuous_subtype_val (punit_equivariant _) _ _ (fun _ => rfl) _
      (subset_univ (Subtype.val ⁻¹' A.unionPart ∅)) _ (fun _ _ => trivial) hpre.ge
      (fun y _ => y.2) (fun _ h => h), ModuleCat.hom_comp, LinearMap.coe_comp]
    exact hb.comp hv
  · have hzero : ∀ v : A.space K, v = 0 := fun v => by
      by_contra hv
      have h : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      exact hne ⟨⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.2 h.le⟩, h⟩
    have hsub : Subsingleton (Metric.closedBall (0 : A.space K) 1) :=
      ⟨fun v w => Subtype.ext ((hzero v).trans (hzero w).symm)⟩
    refine bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M n
      (hc.isClosedEmbedding (Function.injective_of_subsingleton _)) (A.isClosed_unionPart _)
      _ (fun _ ⟨v, hv⟩ => hv ▸ h₁ (mem_univ v)) (fun z hz => ?_) hpre
    induction z using OnePoint.rec with
    | infty => exact Or.inr (A.infty_mem_unionPart _)
    | coe v => exact Or.inl (hsurj v (hYmem v hz))

end Ball

/-! ### The pieces over the smaller elements -/

section LowerPiece

variable (K : L)

/-- The points `(x, v, s)` of the model with `x < K` and the support of `s` below `K`. -/
def lowerPiece : Set A.model := {p | p.1.1 < K ∧ ∀ a, p.1.2.2 a ≠ 0 → a ≤ K}

omit [FiniteDimensional ℝ V] in
/-- The lower piece is a closed subset of the model. -/
theorem isClosed_lowerPiece : IsClosed (A.lowerPiece K) := by
  have h : A.lowerPiece K = {p | p.1.1 ∈ Iio K} ∩ ⋂ a ∈ (Iic K)ᶜ, {p | p.1.2.2 a = 0} := by
    ext p
    simp only [lowerPiece, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact and_congr Iff.rfl (forall_congr' fun a => not_imp_comm)
  rw [h]
  refine ((isClosed_discrete (Iio K)).preimage
    (continuous_fst.comp continuous_subtype_val)).inter
      (isClosed_biInter fun a _ => isClosed_eq ?_ continuous_const)
  exact (continuous_apply a).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

open Classical in
/-- The point `(x, (1 - t) v, (1 - t) s + t e_K)`. -/
def push (t : ℝ) (p : L × V × (L → ℝ)) : L × V × (L → ℝ) :=
  (p.1, (1 - t) • p.2.1, (1 - t) • p.2.2 + t • Pi.single K 1)

variable {A K}

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] [PartialOrder L] in
/-- The size changes affinely under the deformation: it is `(1 - t) * size p + t` at the time `t`.
-/
theorem size_push (t : ℝ) (p : L × V × (L → ℝ)) (ht : t ≤ 1) :
    size (push K t p) = (1 - t) * size p + t := by
  simp only [size, push, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht), Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single',
    Finset.mem_univ, ite_true]
  simp
  ring

omit [PartialOrder L] [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L]
  [Fintype L] in
/-- A coordinate that is not zero at the time `t` is not zero at the beginning, or it is the
coordinate with the index `K`. -/
theorem push_ne_zero {t : ℝ} {p : L × V × (L → ℝ)} {a : L} (h : (push K t p).2.2 a ≠ 0) :
    p.2.2 a ≠ 0 ∨ a = K := by
  by_contra! hc
  exact h (by simp [push, hc.1, hc.2])

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] in
/-- The deformation of the lower piece stays in the model. -/
theorem push_mem_model {t : I} {p : A.model} (hp : p ∈ A.lowerPiece K) :
    push K t p.1 ∈ A.model := by
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  refine ⟨⟨Submodule.smul_mem _ _ p.2.1.mem, fun a => ?_, fun a ha => ?_, fun a b ha hb => ?_⟩, ?_⟩
  · refine add_nonneg (mul_nonneg ht (p.2.1.nonneg a)) (mul_nonneg t.2.1 ?_)
    classical
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  · rcases push_ne_zero ha with ha | rfl
    · exact p.2.1.lt a ha
    · exact hp.1
  · rcases push_ne_zero ha with ha | ha <;> rcases push_ne_zero hb with hb | hb
    · exact p.2.1.chain a b ha hb
    · exact Or.inl (hb ▸ hp.2 a ha)
    · exact Or.inr (ha ▸ hp.2 b hb)
    · exact Or.inl (ha.trans hb.symm).le
  · rw [size_push _ _ t.2.2]
    have := mul_le_mul_of_nonneg_left p.2.2 ht
    linarith

omit [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L] in
/-- The deformation of the lower piece stays in the lower piece. -/
theorem push_mem_lowerPiece {t : I} {p : A.model} (hp : p ∈ A.lowerPiece K) :
    (⟨push K t p.1, push_mem_model hp⟩ : A.model) ∈ A.lowerPiece K :=
  ⟨hp.1, fun a ha => (push_ne_zero ha).elim (hp.2 a) fun h => h.le⟩

variable (A K)

/-- **The pieces over the elements `x < K` can be pushed to the vertex of `K`**, so their
cohomology relative to the sphere vanishes. -/
theorem subsingleton_lowerPiece (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} (A.lowerPiece K) (Subtype.val ⁻¹' A.sphere) M n) := by
  have : CompactSpace (A.lowerPiece K) :=
    isCompact_iff_compactSpace.1 (A.isClosed_lowerPiece K).isCompact
  have hcont : Continuous fun q : I × A.lowerPiece K => push K (q.1 : ℝ) q.2.1.1 := by
    unfold push
    fun_prop
  let F : C(I × A.lowerPiece K, A.lowerPiece K) :=
    ⟨fun q => ⟨⟨push K q.1 q.2.1.1, push_mem_model q.2.2⟩, push_mem_lowerPiece q.2.2⟩,
      (hcont.subtype_mk _).subtype_mk _⟩
  let r : C(A.lowerPiece K, A.lowerPiece K) := ⟨fun q => F (1, q), by fun_prop⟩
  refine subsingleton_cohomology_of_homotopy (r := r)
    { toContinuousMap := F
      map_zero_left := fun q => ?_
      map_one_left := fun q => rfl } (fun q => ?_) (fun t q hq => ?_) .rel M n
  · refine Subtype.ext (Subtype.ext ?_)
    change push K ((0 : I) : ℝ) q.1.1 = q.1.1
    simp [push]
  · change size (push K ((1 : I) : ℝ) q.1.1) = 1
    rw [size_push _ _ (1 : I).2.2]
    simp
  · change size (push K (t : ℝ) q.1.1) = 1
    rw [size_push _ _ t.2.2, show size q.1.1 = 1 from hq]
    ring

end LowerPiece

/-! ### The induction -/

section Induction

/-- The map to the one-point compactification induces isomorphisms relative to the lower set of all
elements `≤ K` and the sphere. -/
theorem bijective_cohomologyInMap_Iic (K : L) (n : ℕ) :
    Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M n A.continuous_toOnePoint
      (punit_equivariant _) (A.part_mono (empty_subset (Iic K)))
      (A.unionPart_mono (empty_subset (Iic K))) (A.mapsTo_part _) (A.mapsTo_part _)).hom := by
  have hcl := A.isClosedEmbedding_ballMap K
  set S' : Set A.model := range (A.ballMap K) ∪ A.part ∅ with hS'
  have hBS' : A.part ∅ ⊆ S' := subset_union_right
  have hS'P : S' ⊆ A.part (Iic K) := by
    refine union_subset ?_ (A.part_mono (empty_subset _))
    rintro _ ⟨v, rfl⟩
    exact Or.inr ⟨le_rfl, fun a ha => (ha rfl).elim⟩
  have hsph := A.preimage_ballMap_sphere K
  rw [← A.part_empty] at hsph
  -- the relative groups of the part over `Iic K` and of the union of the ball and the sphere
  have h₁ : ∀ m, Subsingleton (cohomologyIn PUnit.{1} A.model hS'P M m) := fun m => by
    have h := A.subsingleton_lowerPiece M K m
    have hb := bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M m
      (A.isClosed_lowerPiece K).isClosedEmbedding_subtypeVal
      (hcl.isClosed_range.union (A.isClosed_part ∅)) hS'P (B' := Subtype.val ⁻¹' A.sphere)
      ?_ ?_ ?_
    · have := isIso_cohomologyToIn_univ PUnit.{1} .rel M m
        (Subtype.val ⁻¹' A.sphere : Set (A.lowerPiece K))
      have h' := ((ConcreteCategory.isIso_iff_bijective _).1 this).surjective.subsingleton
      exact hb.injective.subsingleton
    · rw [Subtype.range_coe]
      exact fun p hp => Or.inr ⟨hp.1.le, hp.2⟩
    · rintro p (hp | ⟨hp, hs⟩)
      · exact Or.inr (Or.inr (Or.inl hp))
      · by_cases hK : p.1.1 = K
        · refine Or.inr (Or.inl ⟨⟨⟨p.1.2.1, hK ▸ p.2.1.mem⟩, ?_⟩, ?_⟩)
          · rw [mem_closedBall_zero_iff, ← Submodule.norm_coe]
            exact le_trans (le_add_of_nonneg_right
              (Finset.sum_nonneg fun a _ => p.2.1.nonneg a)) p.2.2
          · refine Subtype.ext (Prod.ext hK.symm (Prod.ext rfl (funext fun a => ?_)))
            by_contra ha
            exact (p.2.1.lt a (Ne.symm ha)).not_ge (hK ▸ hs a (Ne.symm ha))
        · refine Or.inl ⟨⟨p, lt_of_le_of_ne hp hK, hs⟩, rfl⟩
    · ext p
      refine ⟨?_, fun h => Or.inr (A.part_empty.ge h)⟩
      rintro (⟨v, hv⟩ | h)
      · exact absurd (congrArg (fun p : A.model => p.1.1) hv) p.2.1.ne'
      · exact A.part_empty.le h
  -- hence the part over `Iic K` can be replaced by the union of the ball and the sphere
  have h₂ := bijective_cohomologyMap_of_subsingleton_in M hS'P h₁
  have h₃ : ∀ m, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M m continuous_id
      (punit_equivariant _) (show A.part ∅ ⊆ id ⁻¹' A.part ∅ from subset_rfl)).hom := fun m => by
    rw [cohomologyMap_id]
    exact Function.bijective_id
  have h₄ := bijective_cohomologyInMap_of_bijective M continuous_id hBS'
    (A.part_mono (empty_subset (Iic K))) hS'P subset_rfl h₂ h₃ n
  have h₅ := bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M n hcl (A.isClosed_part ∅)
    hBS' subset_union_left subset_rfl hsph
  have h₆ : univ ⊆ A.ballMap K ⁻¹' A.part (Iic K) := fun v _ => hS'P (Or.inl ⟨v, rfl⟩)
  have h₇ := A.bijective_cohomologyInMap_ball M K n (h₆.trans (preimage_mono (A.mapsTo_part _)))
    (hsph.ge.trans (preimage_mono (A.mapsTo_part _)))
  have e₁ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := A.ballMap K) (g := id) (h := A.ballMap K) hcl.continuous (punit_equivariant _)
    continuous_id (punit_equivariant _) hcl.continuous (punit_equivariant _) (fun _ => rfl)
    (subset_univ (A.ballSphere K)) hBS' (A.part_mono (empty_subset (Iic K)))
    (fun v _ => Or.inl ⟨v, rfl⟩) hsph.ge hS'P subset_rfl h₆ hsph.ge
  have e₂ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := A.ballMap K) (g := A.toOnePoint) hcl.continuous (punit_equivariant _)
    A.continuous_toOnePoint (punit_equivariant _)
    (A.continuous_toOnePoint.comp hcl.continuous) (punit_equivariant _) (fun _ => rfl)
    (subset_univ (A.ballSphere K)) (A.part_mono (empty_subset (Iic K)))
    (A.unionPart_mono (empty_subset (Iic K))) h₆ hsph.ge (A.mapsTo_part _) (A.mapsTo_part _)
    (h₆.trans (preimage_mono (A.mapsTo_part _)))
    (hsph.ge.trans (preimage_mono (A.mapsTo_part _)))
  rw [e₂, ModuleCat.hom_comp, LinearMap.coe_comp, e₁, ModuleCat.hom_comp, LinearMap.coe_comp]
    at h₇
  exact (Function.Bijective.of_comp_iff' (h₅.comp h₄) _).1 h₇

variable [OrderTop L]

/-- **The Čech cohomology of a union of subspaces and of the model**: for a flat system with a
largest element whose subspace is `V`, and a lower set `G`, the map from the model to the one-point
compactification of `V` induces isomorphisms relative to the union of the subspaces `W a`, `a ∈ G`,
and the part of the model over `G`. -/
theorem bijective_cohomologyMap_part (htop : A.space ⊤ = ⊤) {G : Set L} (hG : IsLowerSet G)
    (n : ℕ) : Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M n A.continuous_toOnePoint
      (punit_equivariant _) (A.mapsTo_part G)).hom := by
  -- the empty lower set
  have h₀ : ∀ m, Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M m
      A.continuous_toOnePoint (punit_equivariant _) (A.mapsTo_part ∅)).hom := fun m => by
    have key : ∀ {S B : Set A.model} {T C : Set (OnePoint V)} (_ : S = univ) (_ : T = univ)
        (h₁ : B ⊆ S) (h₂ : C ⊆ T) (h₃ : S ⊆ A.toOnePoint ⁻¹' T) (h₄ : B ⊆ A.toOnePoint ⁻¹' C),
        Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M m A.continuous_toOnePoint
          (punit_equivariant _) h₁ h₂ h₃ h₄).hom → Function.Bijective (cohomologyMap
            (G := PUnit.{1}) .rel M m A.continuous_toOnePoint (punit_equivariant _) h₄).hom := by
      rintro S B T C rfl rfl h₁ h₂ h₃ h₄ h
      exact (bijective_cohomologyInMap_univ_iff M _ _ m).1 h
    refine key ?_ ?_ _ _ _ _ (A.bijective_cohomologyInMap_Iic M ⊤ m)
    · exact eq_univ_of_forall fun p => Or.inr ⟨le_top, fun a _ => le_top⟩
    · refine eq_univ_of_forall fun z v _ => ⟨⊤, le_rfl, ?_⟩
      rw [htop]
      trivial
  have hIic : ∀ (K : L) (m : ℕ), Function.Bijective (cohomologyMap (G := PUnit.{1}) .rel M m
      A.continuous_toOnePoint (punit_equivariant _) (A.mapsTo_part (Iic K))).hom := fun K =>
    bijective_cohomologyMap_of_bijective_in M A.continuous_toOnePoint
      (A.part_mono (empty_subset (Iic K))) (A.unionPart_mono (empty_subset (Iic K)))
      (A.mapsTo_part _) (A.mapsTo_part _) h₀ (A.bijective_cohomologyInMap_Iic M K)
  induction hc : G.ncard using Nat.strong_induction_on generalizing G n with
  | _ c ih =>
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact h₀ n
    obtain ⟨K, hK, hmax⟩ := (toFinite G).exists_maximal hne
    have hKG : ∀ {a}, a ∈ G → K ≤ a → a = K := fun ha h => (hmax ha h).antisymm h
    set F := G \ {K}
    have hF : IsLowerSet F := fun a b hba ha =>
      ⟨hG hba ha.1, fun hb => ha.2 (hKG ha.1 (hb ▸ hba))⟩
    have hFG : F ⊆ G := sdiff_subset
    have hFc : F.ncard < c := hc ▸ ncard_sdiff_singleton_lt_of_mem hK
    have hIF : Iio K ⊆ F := fun a ha => ⟨hG (le_of_lt ha) hK, ne_of_lt ha⟩
    have hIc : (Iio K).ncard < c := (ncard_le_ncard hIF).trans_lt hFc
    have hIG : Iic K ⊆ G := fun a ha => hG ha hK
    have h₁ := bijective_cohomologyInMap_of_bijective M A.continuous_toOnePoint
      (A.part_mono Iio_subset_Iic_self) (A.unionPart_mono Iio_subset_Iic_self)
      (A.mapsTo_part (Iic K)) (A.mapsTo_part (Iio K)) (hIic K)
      (fun m => ih _ hIc (IsLowerSet.Iio K) m rfl)
    refine bijective_cohomologyMap_of_bijective_in M A.continuous_toOnePoint
      (A.part_mono hFG) (A.unionPart_mono hFG) (A.mapsTo_part G) (A.mapsTo_part F)
      (fun m => ih _ hFc hF m rfl) (fun m => ?_) n
    have h₂ := bijective_cohomologyInMap_excision M m (A.isClosed_unionPart (Iic K))
      (A.isClosed_unionPart F) (A.unionPart_mono hFG) (A.unionPart_mono Iio_subset_Iic_self)
      (A.unionPart_mono hIG) (A.unionPart_mono hIF) ?_ ?_
    · have h₃ := bijective_cohomologyInMap_excision M m (A.isClosed_part (Iic K))
        (A.isClosed_part F) (A.part_mono hFG) (A.part_mono Iio_subset_Iic_self)
        (A.part_mono hIG) (A.part_mono hIF) ?_ ?_
      · have hm := (A.mapsTo_part (Iic K)).trans (preimage_mono (A.unionPart_mono hIG))
        have hm' := (A.mapsTo_part (Iio K)).trans (preimage_mono (A.unionPart_mono hIF))
        have e₁ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := m)
          (f := A.toOnePoint) (g := id) (h := A.toOnePoint) A.continuous_toOnePoint
          (punit_equivariant _) continuous_id (punit_equivariant _) A.continuous_toOnePoint
          (punit_equivariant _) (fun _ => rfl) (A.part_mono Iio_subset_Iic_self)
          (A.unionPart_mono Iio_subset_Iic_self) (A.unionPart_mono hFG) (A.mapsTo_part (Iic K))
          (A.mapsTo_part (Iio K)) (A.unionPart_mono hIG) (A.unionPart_mono hIF) hm hm'
        have e₂ := cohomologyInMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := m)
          (f := id) (g := A.toOnePoint) (h := A.toOnePoint) continuous_id (punit_equivariant _)
          A.continuous_toOnePoint (punit_equivariant _) A.continuous_toOnePoint
          (punit_equivariant _) (fun _ => rfl) (A.part_mono Iio_subset_Iic_self)
          (A.part_mono hFG) (A.unionPart_mono hFG) (A.part_mono hIG) (A.part_mono hIF)
          (A.mapsTo_part G) (A.mapsTo_part F) hm hm'
        have h₄ := (h₁ m).comp h₂
        rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp, ← e₁, e₂, ModuleCat.hom_comp,
          LinearMap.coe_comp] at h₄
        exact (Function.Bijective.of_comp_iff' h₃ _).1 h₄
      · rintro p (hp | ⟨hp, hs⟩)
        · exact Or.inl (Or.inl hp)
        by_cases h : p.1.1 = K ∨ p.1.2.2 K ≠ 0
        · refine Or.inl (Or.inr ?_)
          rcases h with h | h
          · exact ⟨h.le, fun a ha => (hKG (hs a ha) (h ▸ (p.2.1.lt a ha).le)).le⟩
          · exact ⟨(p.2.1.lt K h).le, fun a ha => (p.2.1.chain a K ha h).elim id
              fun hKa => (hKG (hs a ha) hKa).le⟩
        · push Not at h
          exact Or.inr (Or.inr ⟨⟨hp, h.1⟩, fun a ha => ⟨hs a ha, fun haK => ha (haK ▸ h.2)⟩⟩)
      · rintro p ⟨hp | ⟨hp, hs⟩, hp' | ⟨hp', hs'⟩⟩
        · exact Or.inl hp
        · exact Or.inl hp
        · exact Or.inl hp'
        · exact Or.inr ⟨lt_of_le_of_ne hp hp'.2, fun a ha =>
            lt_of_le_of_ne (hs a ha) (hs' a ha).2⟩
    · intro z hz
      induction z using OnePoint.rec with
      | infty => exact Or.inl (A.infty_mem_unionPart _)
      | coe v =>
        obtain ⟨a, ha, hv⟩ := A.coe_mem_unionPart.1 hz
        by_cases haK : a = K
        · exact Or.inl (A.coe_mem_unionPart.2 ⟨a, haK.le, hv⟩)
        · exact Or.inr (A.coe_mem_unionPart.2 ⟨a, ⟨ha, haK⟩, hv⟩)
    · rintro z ⟨hz, hz'⟩
      induction z using OnePoint.rec with
      | infty => exact A.infty_mem_unionPart _
      | coe v =>
        obtain ⟨a, ha, hv⟩ := A.coe_mem_unionPart.1 hz
        obtain ⟨b, hb, hv'⟩ := A.coe_mem_unionPart.1 hz'
        obtain ⟨c, hca, hcb, hvc⟩ := A.exists_mem_inf hv hv'
        refine A.coe_mem_unionPart.2 ⟨c, lt_of_le_of_ne (hca.trans ha) ?_, hvc⟩
        rintro rfl
        exact hb.2 (hKG hb.1 hcb)

end Induction

end TopComb.FlatSystem
