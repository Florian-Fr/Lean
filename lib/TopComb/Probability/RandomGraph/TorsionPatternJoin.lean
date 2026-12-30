module

public import TopComb.Probability.RandomGraph.TorsionPatternCriterion
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum

/-!
# Joins of ridge patterns with a simplex

The join of a ridge pattern of dimension `e` with a simplex on `c` further labels is a ridge pattern
of dimension `c + e`: the new labels are added to every facet and to every interior ridge. If the
new labels come first in the order, then the block of the boundary matrix changes by the common sign
`(-1)^c`. Hence the kernels over the integers and modulo `ℓ` do not change.

* `RidgePattern.join`: the join;
* `RidgePattern.join_integralKernelTrivial`, `RidgePattern.join_isModularKernel`: the kernels;
* `card_support_bd_joinChain_le`: if a chain `x` has `s` simplices in its support and its boundary
  has `b`, then the boundary of the join of `x` with the simplex has at most `c s + b`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.LinialMeshulam

variable {Λ : Type} (c : ℕ)

/-- The labels of a join: `c` new labels, followed by the given ones. -/
abbrev JoinLabels (c : ℕ) (Λ : Type) : Type := Fin c ⊕ₗ Λ

/-- The join of a set of labels with the simplex on the `c` new labels. -/
def joinFace (s : Finset Λ) : Finset (JoinLabels c Λ) :=
  ((univ : Finset (Fin c)).disjSum s).map toLex.toEmbedding

theorem inl_mem_joinFace (s : Finset Λ) (i : Fin c) : toLex (Sum.inl i) ∈ joinFace c s := by
  simp [joinFace]

theorem inr_mem_joinFace {s : Finset Λ} {v : Λ} : toLex (Sum.inr v) ∈ joinFace c s ↔ v ∈ s := by
  simp [joinFace]

theorem mem_joinFace_cases {s : Finset Λ} {x : JoinLabels c Λ} (h : x ∈ joinFace c s) :
    (∃ i : Fin c, x = toLex (Sum.inl i)) ∨ ∃ v ∈ s, x = toLex (Sum.inr v) := by
  obtain ⟨y, rfl⟩ := toLex.surjective x
  rcases y with i | v
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨v, (inr_mem_joinFace c).1 h, rfl⟩

theorem card_joinFace (s : Finset Λ) : #(joinFace c s) = c + #s := by simp [joinFace]

theorem joinFace_subset_iff {s t : Finset Λ} : joinFace c s ⊆ joinFace c t ↔ s ⊆ t := by
  rw [joinFace, joinFace, Finset.map_subset_map]
  constructor
  · intro h v hv
    exact Finset.inr_mem_disjSum.1 (h (Finset.inr_mem_disjSum.2 hv))
  · exact fun h => Finset.disjSum_mono Finset.Subset.rfl h

theorem joinFace_injective : Function.Injective (joinFace c : Finset Λ → _) := fun _ _ h =>
  Finset.Subset.antisymm ((joinFace_subset_iff c).1 h.le) ((joinFace_subset_iff c).1 h.ge)

section Chains

variable [LinearOrder Λ] {R : Type} [CommRing R]

theorem joinFace_erase_inr (s : Finset Λ) (v : Λ) :
    (joinFace c s).erase (toLex (Sum.inr v)) = joinFace c (s.erase v) := by
  ext x
  obtain ⟨y, rfl⟩ := toLex.surjective x
  rcases y with i | w
  · simp [inl_mem_joinFace, Finset.mem_erase]
  · simp [inr_mem_joinFace, Finset.mem_erase]

theorem joinFace_erase_inl_ne (s t : Finset Λ) (i : Fin c) :
    (joinFace c s).erase (toLex (Sum.inl i)) ≠ joinFace c t := fun h =>
  Finset.notMem_erase (toLex (Sum.inl i)) (joinFace c s) (h ▸ inl_mem_joinFace c t i)

theorem sgn_joinFace (s : Finset Λ) (v : Λ) :
    sgn R (joinFace c s) (toLex (Sum.inr v)) = (-1) ^ c * sgn R s v := by
  have h : (joinFace c s).filter (· < toLex (Sum.inr v)) = joinFace c (s.filter (· < v)) := by
    ext x
    obtain ⟨y, rfl⟩ := toLex.surjective x
    rcases y with i | w
    · simp [inl_mem_joinFace, Finset.mem_filter, Sum.Lex.toLex_lt_toLex]
    · simp [inr_mem_joinFace, Finset.mem_filter, Sum.Lex.toLex_lt_toLex]
  rw [sgn, sgn, pos, pos, h, card_joinFace, pow_add]

/-- The coefficients of the boundary of a join at joins. -/
theorem bdFace_joinFace (s t : Finset Λ) :
    bdFace R (joinFace c s) (joinFace c t) = (-1) ^ c * bdFace R s t := by
  rw [bdFace_apply, bdFace_apply, joinFace, Finset.sum_map, Finset.sum_disjSum, ← joinFace,
    Finset.mul_sum]
  have h1 : ∑ i : Fin c, (if (joinFace c s).erase (toLex (Sum.inl i)) = joinFace c t then
      sgn R (joinFace c s) (toLex (Sum.inl i)) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (joinFace_erase_inl_ne c s t i)
  refine (congrArg₂ (· + ·) h1 (Finset.sum_congr rfl fun v _ => ?_)).trans (zero_add _)
  change (if (joinFace c s).erase (toLex (Sum.inr v)) = joinFace c t then
      sgn R (joinFace c s) (toLex (Sum.inr v)) else 0) = _
  rw [joinFace_erase_inr, sgn_joinFace]
  by_cases h : s.erase v = t
  · rw [ite_eq_left (congrArg _ h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h (joinFace_injective c h'), ite_eq_right h, mul_zero]

/-- The boundary of a chain whose support is contained in a given finite family of simplices. -/
theorem bd_apply_of_supported {ι : Type*} [Fintype ι] {T : ι → Finset Λ}
    (hT : Function.Injective T) (x : Finset Λ →₀ R) (hx : ∀ s, x s ≠ 0 → ∃ i, T i = s)
    (t : Finset Λ) : bd R x t = ∑ i, x (T i) * bdFace R (T i) t := by
  classical
  have h1 : x.support ⊆ univ.map ⟨T, hT⟩ := by
    intro s hs
    obtain ⟨i, rfl⟩ := hx s (Finsupp.mem_support_iff.1 hs)
    exact Finset.mem_map_of_mem ⟨T, hT⟩ (mem_univ i)
  rw [bd, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset x h1 (fun s a => a • bdFace R s) (fun _ _ => zero_smul _ _),
    Finset.sum_map, Finsupp.finsetSum_apply]
  rfl

/-- The join of a chain with the simplex on the new labels. -/
def joinChain (x : Finset Λ →₀ R) : Finset (JoinLabels c Λ) →₀ R :=
  Finsupp.embDomain ⟨joinFace c, joinFace_injective c⟩ x

omit [LinearOrder Λ] in
theorem joinChain_apply (x : Finset Λ →₀ R) (s : Finset Λ) : joinChain c x (joinFace c s) = x s :=
  Finsupp.embDomain_apply_self ⟨joinFace c, joinFace_injective c⟩ x s

omit [LinearOrder Λ] in
theorem exists_of_joinChain_ne_zero {x : Finset Λ →₀ R} {θ : Finset (JoinLabels c Λ)}
    (h : joinChain c x θ ≠ 0) : ∃ s, x s ≠ 0 ∧ joinFace c s = θ := by
  by_cases hθ : θ ∈ Set.range (joinFace c : Finset Λ → _)
  · obtain ⟨s, rfl⟩ := hθ
    exact ⟨s, by rwa [joinChain_apply] at h, rfl⟩
  · exact (h (Finsupp.embDomain_of_notMem_range ⟨joinFace c, joinFace_injective c⟩ x θ hθ)).elim

theorem bd_joinChain (x : Finset Λ →₀ R) :
    bd R (joinChain c x) = ∑ s ∈ x.support, x s • bdFace R (joinFace c s) := by
  rw [bd, Finsupp.linearCombination_apply, joinChain, Finsupp.sum_embDomain]
  rfl

/-- The boundary of the join of a chain, at joins. -/
theorem bd_joinChain_apply (x : Finset Λ →₀ R) (t : Finset Λ) :
    bd R (joinChain c x) (joinFace c t) = (-1) ^ c * bd R x t := by
  rw [bd_joinChain, bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, bdFace_joinFace, smul_eq_mul, smul_eq_mul]
  ring

/-- The number of simplices in the boundary of the join of a chain. -/
theorem card_support_bd_joinChain_le (x : Finset Λ →₀ R) :
    #(bd R (joinChain c x)).support ≤ c * #x.support + #(bd R x).support := by
  classical
  let A := ((univ : Finset (Fin c)) ×ˢ x.support).image
    fun y => (joinFace c y.2).erase (toLex (Sum.inl y.1))
  let B := (bd R x).support.image (joinFace c)
  have hsub : (bd R (joinChain c x)).support ⊆ A ∪ B := by
    intro θ hθ
    have h1 := Finsupp.mem_support_iff.1 hθ
    rw [bd_joinChain, Finsupp.finsetSum_apply] at h1
    obtain ⟨s, hs, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [Finsupp.smul_apply, bdFace_apply] at h2
    obtain ⟨v, hv, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul h2)
    have h4 : (joinFace c s).erase v = θ := by
      by_contra h
      exact h3 (ite_eq_right h)
    rcases mem_joinFace_cases c hv with ⟨i, rfl⟩ | ⟨w, _, rfl⟩
    · exact Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(i, s), Finset.mem_product.2 ⟨mem_univ _, hs⟩, h4⟩)
    · rw [joinFace_erase_inr] at h4
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.erase w, ?_, h4⟩)
      rw [Finsupp.mem_support_iff]
      intro h5
      apply Finsupp.mem_support_iff.1 hθ
      rw [← h4, bd_joinChain_apply, h5, mul_zero]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans ?_) Finset.card_image_le))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

end Chains

namespace RidgePattern

variable {e : ℕ}

/-- The join of a ridge pattern with the simplex on `c` new labels. -/
def join (P : RidgePattern Λ e) (c : ℕ) : RidgePattern (JoinLabels c Λ) (c + e) where
  facets := P.facets.map ⟨joinFace c, joinFace_injective c⟩
  ridges := P.ridges.map ⟨joinFace c, joinFace_injective c⟩
  card_facets := by
    intro T hT
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hT
    exact (card_joinFace c s).trans (by rw [P.card_facets s hs, add_assoc])
  card_ridges := by
    intro T hT
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hT
    exact (card_joinFace c s).trans (by rw [P.card_ridges s hs])
  exists_ridge := by
    intro T hT
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hT
    obtain ⟨r, hr, h⟩ := P.exists_ridge s hs
    exact ⟨_, Finset.mem_map_of_mem _ hr, (joinFace_subset_iff c).2 h⟩

theorem mem_join_facets (P : RidgePattern Λ e) {T : Finset (JoinLabels c Λ)} :
    T ∈ (P.join c).facets ↔ ∃ s ∈ P.facets, joinFace c s = T := Finset.mem_map

theorem mem_join_ridges (P : RidgePattern Λ e) {T : Finset (JoinLabels c Λ)} :
    T ∈ (P.join c).ridges ↔ ∃ s ∈ P.ridges, joinFace c s = T := Finset.mem_map

theorem card_join_facets (P : RidgePattern Λ e) : #(P.join c).facets = #P.facets :=
  Finset.card_map _

theorem card_join_ridges (P : RidgePattern Λ e) : #(P.join c).ridges = #P.ridges :=
  Finset.card_map _

variable [LinearOrder Λ]

private theorem neg_one_pow_mul_eq_zero {R : Type} [CommRing R] {x : R} (h : (-1) ^ c * x = 0) :
    x = 0 := by
  have h1 := congrArg ((-1 : R) ^ c * ·) h
  rwa [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_zero] at h1

theorem join_integralKernelTrivial {P : RidgePattern Λ e} (hP : P.IntegralKernelTrivial) :
    (P.join c).IntegralKernelTrivial := by
  intro x hx hr
  let y : Finset Λ →₀ ℤ := x.comapDomain (joinFace c) (joinFace_injective c).injOn
  have hy (s : Finset Λ) : y s = x (joinFace c s) := rfl
  have hxy : joinChain c y = x := by
    ext θ
    by_cases hθ : ∃ s, joinFace c s = θ
    · obtain ⟨s, rfl⟩ := hθ
      rw [joinChain_apply, hy]
    · have h1 : joinChain c y θ = 0 := by
        by_contra h
        obtain ⟨s, _, hs⟩ := exists_of_joinChain_ne_zero c h
        exact hθ ⟨s, hs⟩
      have h2 : x θ = 0 := by
        by_contra h
        obtain ⟨s, _, hs⟩ := (P.mem_join_facets c).1 (hx θ h)
        exact hθ ⟨s, hs⟩
      rw [h1, h2]
  have h0 : y = 0 := by
    refine hP y (fun s hs => ?_) fun r hrP => ?_
    · obtain ⟨t, ht, h⟩ := (P.mem_join_facets c).1 (hx _ hs)
      exact joinFace_injective c h ▸ ht
    · have h := hr _ ((P.mem_join_ridges c).2 ⟨r, hrP, rfl⟩)
      rw [← hxy, bd_joinChain_apply] at h
      exact neg_one_pow_mul_eq_zero c h
  rw [← hxy, h0]
  ext θ
  by_contra h
  obtain ⟨s, hs, _⟩ := exists_of_joinChain_ne_zero c h
  exact hs rfl

theorem join_isModularKernel {P : RidgePattern Λ e} {ℓ : ℕ} {z : Finset Λ →₀ ZMod ℓ}
    (hz : P.IsModularKernel z) : (P.join c).IsModularKernel (joinChain c z) where
  supported := by
    intro T hT
    obtain ⟨s, hs, h⟩ := exists_of_joinChain_ne_zero c hT
    exact (P.mem_join_facets c).2 ⟨s, hz.supported s hs, h⟩
  ne_zero := by
    intro h
    apply hz.ne_zero
    ext s
    rw [← joinChain_apply c z s, h]
    rfl
  bd_eq_zero := by
    intro T hT
    obtain ⟨r, hr, rfl⟩ := (P.mem_join_ridges c).1 hT
    rw [bd_joinChain_apply, hz.bd_eq_zero r hr, mul_zero]

/-- If any nonempty family of `k` facets covers at least `k` labels, then any nonempty family of `k`
facets of the join covers at least `k + c` labels. -/
theorem join_cover {P : RidgePattern Λ e}
    (hP : ∀ K ⊆ P.facets, K.Nonempty → #K ≤ #(K.biUnion id)) :
    ∀ K ⊆ (P.join c).facets, K.Nonempty → #K + c ≤ #(K.biUnion id) := by
  intro K hK hne
  let K₀ := P.facets.filter fun s => joinFace c s ∈ K
  have hK₀ : K = K₀.map ⟨joinFace c, joinFace_injective c⟩ := by
    ext T
    rw [Finset.mem_map]
    constructor
    · intro hT
      obtain ⟨s, hs, rfl⟩ := (P.mem_join_facets c).1 (hK hT)
      exact ⟨s, mem_filter.2 ⟨hs, hT⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact (mem_filter.1 hs).2
  have hne₀ : K₀.Nonempty := by rw [hK₀, Finset.map_nonempty] at hne; exact hne
  have h1 : joinFace c (K₀.biUnion id) ⊆ K.biUnion id := by
    intro x hx
    rw [hK₀]
    rcases mem_joinFace_cases c hx with ⟨i, rfl⟩ | ⟨v, hv, rfl⟩
    · obtain ⟨s, hs⟩ := hne₀
      exact mem_biUnion.2 ⟨_, Finset.mem_map_of_mem _ hs, inl_mem_joinFace c s i⟩
    · obtain ⟨s, hs, hvs⟩ := mem_biUnion.1 hv
      exact mem_biUnion.2 ⟨_, Finset.mem_map_of_mem _ hs, (inr_mem_joinFace c).2 hvs⟩
  have h2 := hP K₀ (Finset.filter_subset _ _) hne₀
  have h3 := Finset.card_le_card h1
  rw [card_joinFace] at h3
  have h4 : #K = #K₀ := by rw [hK₀, Finset.card_map]
  omega

end RidgePattern

end TopComb.LinialMeshulam
