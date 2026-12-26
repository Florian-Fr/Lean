module

public import TopComb.FaceRingLocalCohomology.Depth

/-!
# Restrictions of the links of a complex to complements

Let `S` be a family of finite sets, closed under subsets, whose members have at most `D` elements,
and suppose that the reduced homology of the link of each `σ ∈ S` vanishes on the chains with fewer
than `D - |σ|` vertices. For the faces of a complex this is the condition of G. A. Reisner. For
finite sets `σ`, `U` let `t(σ, U)` be the dimension of the homology of the faces of the link of `σ`
that are disjoint from `U`, on the chains with `D - |σ| - |U|` vertices. By the formula of M.
Hochster the sum of the numbers `t(∅, U)` is the type of the face ring.

* `TopComb.FaceRingLocalCohomology.avoidRank`: the number `t(σ, U)`.
* `TopComb.FaceRingLocalCohomology.avoidRank_insert_le`:
  `t(σ ∪ v, U) ≤ t(σ, U) + t(σ, U ∪ v)`.
* `TopComb.FaceRingLocalCohomology.exists_avoidRank_pos`: the sum of the numbers `t(∅, U)` is not
  zero.
* `TopComb.FaceRingLocalCohomology.IsSphereLike`: the links have the homology of spheres.
* `TopComb.FaceRingLocalCohomology.exists_isSphereLike_of_sum_eq_one`: if the sum of the numbers
  `t(∅, U)` is `1`, there is `T ∈ S` such that `σ ∪ T ∈ S` for all `σ ∈ S`, and the links of `S`
  that contain `T` have the homology of spheres.
* `TopComb.FaceRingLocalCohomology.IsSphereLike.acyc_linkAvoiding`: if the links have the homology
  of spheres, `t(σ, U) = 0` for all `U ≠ ∅`.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRing TopComb.Leray

namespace TopComb.FaceRingLocalCohomology

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {S : Set (Finset ι)} {D : ℕ}

/-! ### The part of a chain at a vertex -/

variable (k) in
/-- The part `c₁` of a chain `c₀ + v * c₁`, where `v` does not occur in `c₀` and `c₁`. -/
def linkPart (v : ι) : (Finset ι →₀ k) →ₗ[k] (Finset ι →₀ k) :=
  Finsupp.linearCombination k fun s =>
    if v ∈ s then sgn k s v • Finsupp.single (s.erase v) 1 else 0

theorem linkPart_of_avoids {v : ι} {c : Finset ι →₀ k} (h : Avoids k v c) : linkPart k v c = 0 := by
  rw [linkPart, Finsupp.linearCombination_apply]
  refine sum_eq_zero fun s hs => ?_
  dsimp only
  rw [ite_eq_right (h s (Finsupp.mem_support_iff.mp hs)), smul_zero]

theorem linkPart_apply (v : ι) (c : Finset ι →₀ k) {t : Finset ι} (ht : v ∉ t) :
    linkPart k v c t = sgn k (insert v t) v * c (insert v t) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, Finsupp.add_apply, h, h', Finsupp.add_apply, mul_add]
  | single s a =>
    rw [linkPart, Finsupp.linearCombination_single]
    by_cases hs : v ∈ s
    · rw [ite_eq_left hs, Finsupp.smul_apply, Finsupp.smul_apply]
      by_cases hst : s = insert v t
      · subst hst
        rw [erase_insert ht, Finsupp.single_eq_same, Finsupp.single_eq_same]
        simp only [smul_eq_mul, mul_one]
        ring
      · rw [Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne (Ne.symm hst)]
        · simp
        · rintro rfl
          exact hst (insert_erase hs).symm
    · rw [ite_eq_right hs, smul_zero, Finsupp.single_eq_of_ne, mul_zero, Finsupp.zero_apply]
      rintro rfl
      exact hs (mem_insert_self v t)

theorem avoids_linkPart (v : ι) (c : Finset ι →₀ k) : Avoids k v (linkPart k v c) := by
  intro t ht hv
  apply ht
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' =>
    rw [map_add, Finsupp.add_apply]
    by_cases h1 : linkPart k v c t = 0
    · by_cases h2 : linkPart k v c' t = 0
      · rw [h1, h2, add_zero]
      · rw [h1, h' h2, add_zero]
    · by_cases h2 : linkPart k v c' t = 0
      · rw [h h1, h2, add_zero]
      · rw [h h1, h' h2, add_zero]
  | single s a =>
    rw [linkPart, Finsupp.linearCombination_single]
    split_ifs with hs
    · rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero, smul_zero]
      rintro rfl
      exact notMem_erase v s hv
    · rw [smul_zero, Finsupp.zero_apply]

theorem linkPart_add_cone {v : ι} {c₀ c₁ : Finset ι →₀ k} (h₀ : Avoids k v c₀)
    (h₁ : Avoids k v c₁) : linkPart k v (c₀ + cone k v c₁) = c₁ := by
  rw [map_add, linkPart_of_avoids h₀, zero_add]
  ext t
  by_cases ht : v ∈ t
  · rw [not_not.mp fun h => avoids_linkPart v (cone k v c₁) t h ht, not_not.mp fun h => h₁ t h ht]
  · rw [linkPart_apply v _ ht, cone_apply_insert k ht, ← mul_assoc, sgn_sq, one_mul]

/-! ### An inequality from the exact sequence of a vertex -/

/-- From the exact sequence `H̃_n(S) → H̃_{n-1}(link v) → H̃_{n-1}(S - v)` of a vertex `v`. -/
theorem finrank_vertexLink_le [Finite ι] (hS : IsLowerSet S) (v : ι) (n : ℕ) :
    Module.finrank k (homologyOfCard k (vertexLink S v) n) ≤
      Module.finrank k (homologyOfCard k S (n + 1)) +
        Module.finrank k (homologyOfCard k (vertexDeletion S v) n) := by
  have hsub := vertexLink_subset_vertexDeletion (v := v) hS
  have hle : boundariesOfCard k (vertexLink S v) n ≤ boundariesOfCard k (vertexDeletion S v) n :=
    Submodule.map_mono (Finsupp.supported_mono fun s hs => ⟨hsub hs.1, hs.2⟩)
  let g := Submodule.factor hle
  have := finite_homologyOfCard (k := k) (vertexLink S v) n
  have := finite_homologyOfCard (k := k) (vertexDeletion S v) n
  have := finite_homologyOfCard (k := k) S (n + 1)
  -- The map to the homology of the link.
  have hbd : boundariesOfCard k S (n + 1) ≤
      (boundariesOfCard k (vertexLink S v) n).comap (linkPart k v) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y₀, y₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp k hy v
    have a₁ := avoids_of_supp_vertexLink k h₁
    rw [Submodule.mem_comap, bd_add_cone, linkPart_add_cone
      (Avoids.add k (avoids_bd k (avoids_of_supp_vertexDeletion k h₀)) a₁)
      (Avoids.neg k (avoids_bd k a₁))]
    exact Submodule.neg_mem _ ⟨y₁, h₁, rfl⟩
  let f := (Submodule.mapQ _ _ (linkPart k v) hbd).domRestrict
    ((cyclesOfCard k S (n + 1)).map (boundariesOfCard k S (n + 1)).mkQ)
  have h1 := finrank_map_add_finrank_inf_ker
    ((cyclesOfCard k (vertexLink S v) n).map (boundariesOfCard k (vertexLink S v) n).mkQ) g
  have h2 : ((cyclesOfCard k (vertexLink S v) n).map
      (boundariesOfCard k (vertexLink S v) n).mkQ).map g ≤
        (cyclesOfCard k (vertexDeletion S v) n).map
          (boundariesOfCard k (vertexDeletion S v) n).mkQ := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, ⟨supp_mono k hsub hz.1, hz.2⟩, rfl⟩
  have h3 : ((cyclesOfCard k (vertexLink S v) n).map
      (boundariesOfCard k (vertexLink S v) n).mkQ ⊓ LinearMap.ker g : Submodule k _) ≤
        LinearMap.range f := by
    rintro _ ⟨⟨z, hz, rfl⟩, hgz⟩
    obtain ⟨w, hw, hwz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hgz
    have hz0 : bd k z = 0 := hz.2
    refine ⟨⟨_, ⟨-w + cone k v z, ⟨?_, ?_⟩, rfl⟩⟩, ?_⟩
    · exact supp_add k (supp_neg k (supp_mono k vertexDeletion_subset hw))
        (supp_cone_of_vertexLink k hz.1)
    · change bd k _ = 0
      rw [bd_add_cone, hz0, neg_zero, map_zero, map_neg, hwz, add_zero]
      exact neg_add_cancel z
    · change Submodule.Quotient.mk (linkPart k v (-w + cone k v z)) = Submodule.Quotient.mk z
      rw [linkPart_add_cone (Avoids.neg k (avoids_of_supp_vertexDeletion k hw))
        (avoids_of_supp_vertexLink k hz.1)]
  have h4 := Submodule.finrank_mono h2
  have h5 := Submodule.finrank_mono h3
  have h6 := LinearMap.finrank_range_le f
  unfold homologyOfCard
  omega

/-! ### The numbers `t(σ, U)` -/

variable (k S D) in
/-- The dimension of the homology of the faces of the link of `σ` that are disjoint from `U`, on the
chains with `D - |σ| - |U|` vertices. -/
def avoidRank (σ U : Finset ι) : ℕ :=
  Module.finrank k (homologyOfCard k (linkAvoiding S σ U) (D - σ.card - U.card))

theorem avoidRank_insert_le [Finite ι] (hS : IsLowerSet S) {σ U : Finset ι} {v : ι} (hσ : v ∉ σ)
    (hU : v ∉ U) (hc : σ.card + U.card + 1 ≤ D) :
    avoidRank k S D (insert v σ) U ≤ avoidRank k S D σ U + avoidRank k S D σ (insert v U) := by
  have h := finrank_vertexLink_le (k := k) (isLowerSet_linkAvoiding hS σ U) v
    (D - σ.card - U.card - 1)
  rw [vertexLink_linkAvoiding hσ hU, vertexDeletion_linkAvoiding,
    show D - σ.card - U.card - 1 + 1 = D - σ.card - U.card by omega] at h
  rw [avoidRank, avoidRank, avoidRank, card_insert_of_notMem hσ, card_insert_of_notMem hU,
    show D - (σ.card + 1) - U.card = D - σ.card - U.card - 1 by omega,
    show D - σ.card - (U.card + 1) = D - σ.card - U.card - 1 by omega]
  exact h

theorem avoidRank_eq_zero {σ U : Finset ι}
    (h : Acyc k (linkAvoiding S σ U) (D - σ.card - U.card)) : avoidRank k S D σ U = 0 := by
  have := MonomialIdeals.subsingleton_homologyOfCard_iff.mpr h
  exact Module.finrank_zero_of_subsingleton

/-- The homology of the family `{∅}`. -/
theorem finrank_homologyOfCard_singleton_empty :
    Module.finrank k (homologyOfCard k ({∅} : Set (Finset ι)) 0) = 1 := by
  have hb : boundariesOfCard k ({∅} : Set (Finset ι)) 0 = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    have : y = 0 := by
      ext s
      by_contra h
      obtain ⟨h1, h2⟩ := (supp_iff k).mp hy s h
      rw [h1] at h2
      simp at h2
    rw [this, map_zero]
    exact zero_mem _
  have hz : cyclesOfCard k ({∅} : Set (Finset ι)) 0 = Submodule.span k {Finsupp.single ∅ 1} := by
    apply le_antisymm
    · intro z hz
      refine Submodule.mem_span_singleton.mpr ⟨z ∅, ?_⟩
      ext s
      by_cases hs : s = ∅
      · subst hs
        simp
      · have : z s = 0 := by
          by_contra h
          exact hs ((supp_iff k).mp hz.1 s h).1
        simp [this, Finsupp.single_eq_of_ne hs]
    · refine (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨?_, ?_⟩
      · exact Finsupp.single_mem_supported k 1 ⟨rfl, card_empty⟩
      · change bd k _ = 0
        rw [bd_single, bdFace, sum_empty, smul_zero]
  have hinj : Function.Injective (boundariesOfCard k ({∅} : Set (Finset ι)) 0).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hb]
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, hz]
  exact finrank_span_singleton (by simp)

theorem linkAvoiding_eq_singleton_of_maximal {σ : Finset ι} (hσ : Maximal (· ∈ S) σ) :
    linkAvoiding S σ ∅ = {∅} := by
  ext s
  rw [linkAvoiding_empty, Leray.mem_link]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := hσ.2 h2 subset_union_right
    exact disjoint_self_iff_empty _ |>.mp (h1.mono_right (subset_union_left.trans h3))
  · rintro rfl
    exact ⟨disjoint_empty_left _, by simpa using hσ.prop⟩

/-- In a complex whose links have homology only in the top degree, the maximal faces have the same
number of vertices. -/
theorem card_eq_of_maximal (hD : ∀ σ ∈ S, σ.card ≤ D)
    (hac : ∀ σ ∈ S, ∀ j, j + σ.card < D → Acyc k (Leray.link S σ) j) {σ : Finset ι}
    (hσ : Maximal (· ∈ S) σ) : σ.card = D := by
  refine le_antisymm (hD σ hσ.prop) ?_
  by_contra! hlt
  have h1 := MonomialIdeals.subsingleton_homologyOfCard_iff.mpr
    (hac σ hσ.prop 0 (by omega))
  rw [← linkAvoiding_empty, linkAvoiding_eq_singleton_of_maximal hσ] at h1
  have h2 := finrank_homologyOfCard_singleton_empty (ι := ι) (k := k)
  rw [Module.finrank_zero_of_subsingleton] at h2
  omega

theorem avoidRank_of_maximal (hD : ∀ σ ∈ S, σ.card ≤ D)
    (hac : ∀ σ ∈ S, ∀ j, j + σ.card < D → Acyc k (Leray.link S σ) j) {σ : Finset ι}
    (hσ : Maximal (· ∈ S) σ) : avoidRank k S D σ ∅ = 1 := by
  rw [avoidRank, card_eq_of_maximal hD hac hσ, linkAvoiding_eq_singleton_of_maximal hσ, card_empty,
    Nat.sub_self]
  exact finrank_homologyOfCard_singleton_empty

/-- A bound for the numbers `t(∅, U)` by the indicator function of one set `T` gives such a bound
for all links. -/
theorem avoidRank_le_of_forall [Finite ι] (hS : IsLowerSet S) {c : ℕ} {T : Finset ι}
    (h : ∀ U : Finset ι, U.card ≤ D → avoidRank k S D ∅ U ≤ if U = T then c else 0) (σ : Finset ι) :
    ∀ U : Finset ι, Disjoint U σ → σ.card + U.card ≤ D →
      avoidRank k S D σ U ≤ if U = T \ σ then c else 0 := by
  induction σ using Finset.induction_on with
  | empty =>
    intro U _ hc
    rw [sdiff_empty]
    exact h U (by simpa using hc)
  | insert v σ hv ih =>
    intro U hdis hc
    rw [disjoint_insert_right] at hdis
    rw [card_insert_of_notMem hv] at hc
    have h1 := avoidRank_insert_le (k := k) hS hv hdis.1 (D := D) (by omega)
    have h2 := ih U hdis.2 (by omega)
    have h3 := ih (insert v U) (disjoint_insert_left.mpr ⟨hv, hdis.2⟩)
      (by rw [card_insert_of_notMem hdis.1]; omega)
    have h4 : U = T \ σ → v ∉ T → U = T \ insert v σ := by
      rintro rfl hvT
      ext w
      simp only [mem_sdiff, mem_insert]
      exact and_congr_right fun hw => by
        rw [not_or, iff_and_self]
        rintro - rfl
        exact hvT hw
    have h5 : insert v U = T \ σ → U = T \ insert v σ := by
      intro h
      ext w
      have h6 : w ∈ insert v U ↔ w ∈ T \ σ := by rw [h]
      simp only [mem_sdiff, mem_insert, not_or] at h6 ⊢
      by_cases hwv : w = v
      · subst hwv
        simp [hdis.1]
      · simpa [hwv] using h6
    have h7 : U = T \ σ → v ∉ T := by
      rintro rfl hvT
      exact hdis.1 (mem_sdiff.mpr ⟨hvT, hv⟩)
    have h8 : insert v U = T \ σ → v ∈ T := fun h =>
      (mem_sdiff.mp (h ▸ mem_insert_self v U)).1
    refine h1.trans ((Nat.add_le_add h2 h3).trans ?_)
    by_cases h9 : U = T \ σ
    · rw [ite_eq_left h9, ite_eq_right fun h => h7 h9 (h8 h), ite_eq_left (h4 h9 (h7 h9)), add_zero]
    · rw [ite_eq_right h9, zero_add]
      by_cases h10 : insert v U = T \ σ
      · rw [ite_eq_left h10, ite_eq_left (h5 h10)]
      · rw [ite_eq_right h10]
        exact Nat.zero_le _

/-- **The numbers `t(∅, U)` do not all vanish.** -/
theorem exists_avoidRank_pos [Finite ι] (hS : IsLowerSet S) (hne : ∅ ∈ S) (hD : ∀ σ ∈ S, σ.card ≤ D)
    (hac : ∀ σ ∈ S, ∀ j, j + σ.card < D → Acyc k (Leray.link S σ) j) :
    ∃ U : Finset ι, U.card ≤ D ∧ avoidRank k S D ∅ U ≠ 0 := by
  by_contra! h
  obtain ⟨σ, -, hσ⟩ := (Set.toFinite S).exists_le_maximal hne
  have h1 := avoidRank_le_of_forall (c := 0) (T := ∅) hS
    (fun U hU => by rw [h U hU]; exact Nat.zero_le _) σ ∅ (disjoint_empty_left σ)
    (by simpa using hD σ hσ.prop)
  rw [avoidRank_of_maximal hD hac hσ, ite_self] at h1
  omega

/-! ### Links with the homology of spheres -/

variable (k S D) in
/-- The link of each `σ ∈ S` has the homology of a sphere of dimension `D - |σ| - 1`. For the faces
of a complex, including the empty face, this is the definition of a Gorenstein* complex of dimension
`D - 1`; here `D = 0` is allowed, where `S = {∅}`. -/
structure IsSphereLike : Prop where
  isLowerSet : IsLowerSet S
  empty_mem : ∅ ∈ S
  card_le : ∀ σ ∈ S, σ.card ≤ D
  acyc : ∀ σ ∈ S, ∀ j, j + σ.card < D → Acyc k (Leray.link S σ) j
  finrank_cycles : ∀ σ ∈ S, Module.finrank k (cyclesOfCard k (Leray.link S σ) (D - σ.card)) = 1

/-- On the largest number of vertices the homology is the space of the cycles. -/
theorem finrank_homologyOfCard_top {j : ℕ} (h : ∀ σ ∈ S, σ.card ≤ j) :
    Module.finrank k (homologyOfCard k S j) = Module.finrank k (cyclesOfCard k S j) := by
  have hb : boundariesOfCard k S j = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    have : y = 0 := by
      ext s
      by_contra h0
      obtain ⟨h1, h2⟩ := (supp_iff k).mp hy s h0
      have := h s h1
      omega
    rw [this, map_zero]
    exact zero_mem _
  have hinj : Function.Injective (boundariesOfCard k S j).mkQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, hb]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

theorem link_link {σ τ : Finset ι} (h : Disjoint τ σ) :
    Leray.link (Leray.link S σ) τ = Leray.link S (τ ∪ σ) := by
  ext s
  rw [Leray.mem_link, Leray.mem_link, Leray.mem_link, disjoint_union_left, disjoint_union_right,
    union_assoc]
  tauto

theorem card_le_of_mem_link (hD : ∀ σ ∈ S, σ.card ≤ D) {σ τ : Finset ι}
    (hτ : τ ∈ Leray.link S σ) : τ.card ≤ D - σ.card := by
  have := hD _ hτ.2
  rw [card_union_of_disjoint hτ.1] at this
  omega

theorem IsSphereLike.link (h : IsSphereLike k S D) {σ : Finset ι} (hσ : σ ∈ S) :
    IsSphereLike k (Leray.link S σ) (D - σ.card) where
  isLowerSet := Leray.isLowerSet_link h.isLowerSet σ
  empty_mem := ⟨disjoint_empty_left _, by rwa [empty_union]⟩
  card_le _ := card_le_of_mem_link h.card_le
  acyc τ hτ j hj := by
    rw [link_link hτ.1]
    exact h.acyc _ hτ.2 j (by rw [card_union_of_disjoint hτ.1]; omega)
  finrank_cycles τ hτ := by
    rw [link_link hτ.1, ← h.finrank_cycles _ hτ.2, card_union_of_disjoint hτ.1,
      show D - σ.card - τ.card = D - (τ.card + σ.card) by omega]

/-- **Type one.** Let the links of `S` have homology only in the top degree. If the sum of the
numbers `t(∅, U)` is `1`, there is `T ∈ S` such that `σ ∪ T ∈ S` for all `σ ∈ S`, and the link of
`T` is a family whose links have the homology of spheres. -/
theorem exists_isSphereLike_of_sum_eq_one [Fintype ι] (hS : IsLowerSet S) (hne : ∅ ∈ S)
    (hD : ∀ σ ∈ S, σ.card ≤ D) (hac : ∀ σ ∈ S, ∀ j, j + σ.card < D → Acyc k (Leray.link S σ) j)
    (h1 : ∑ U : Finset ι with U.card ≤ D, avoidRank k S D ∅ U = 1) :
    ∃ T ∈ S, (∀ σ ∈ S, σ ∪ T ∈ S) ∧ IsSphereLike k (Leray.link S T) (D - T.card) := by
  -- Only one summand is not zero.
  obtain ⟨T, hTc, hT0⟩ := exists_avoidRank_pos hS hne hD hac
  have hle : ∀ U : Finset ι, U.card ≤ D → avoidRank k S D ∅ U ≤ if U = T then 1 else 0 := by
    intro U hU
    have h2 := sum_erase_add (univ.filter fun U : Finset ι => U.card ≤ D) (avoidRank k S D ∅)
      (mem_filter.mpr ⟨mem_univ T, hTc⟩)
    split_ifs with hUT
    · subst hUT
      omega
    · have hm : U ∈ (univ.filter fun U : Finset ι => U.card ≤ D).erase T :=
        mem_erase.mpr ⟨hUT, mem_filter.mpr ⟨mem_univ U, hU⟩⟩
      have h3 := single_le_sum (f := avoidRank k S D ∅) (fun _ _ => Nat.zero_le _) hm
      omega
  have key := avoidRank_le_of_forall hS hle
  -- All maximal members contain `T`.
  have hmax : ∀ σ, Maximal (· ∈ S) σ → T ⊆ σ := by
    intro σ hσ
    have h2 := key σ ∅ (disjoint_empty_left σ) (by simpa using hD σ hσ.prop)
    rw [avoidRank_of_maximal hD hac hσ] at h2
    split_ifs at h2 with h3
    · exact sdiff_eq_empty_iff_subset.mp h3.symm
    · omega
  have hcone : ∀ σ ∈ S, σ ∪ T ∈ S := fun σ hσ => by
    obtain ⟨ρ, hσρ, hρ⟩ := (Set.toFinite S).exists_le_maximal hσ
    exact hS (union_subset hσρ (hmax ρ hρ)) hρ.prop
  have hTS : T ∈ S := by simpa using hcone ∅ hne
  -- The numbers for the members of `S` that contain `T`.
  have hone : ∀ σ ∈ S, T ⊆ σ → avoidRank k S D σ ∅ = 1 := by
    intro σ hσ hTσ
    have h2 := key σ ∅ (disjoint_empty_left σ) (by simpa using hD σ hσ)
    rw [sdiff_eq_empty_iff_subset.mpr hTσ, ite_eq_left rfl] at h2
    refine le_antisymm h2 (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
    obtain ⟨ρ, hσρ, hρ⟩ := (Set.toFinite S).exists_le_maximal hσ
    -- Then the numbers vanish for all members that contain `σ`.
    have h3 : ∀ A : Finset ι, Disjoint A σ → ∀ U : Finset ι, Disjoint U (A ∪ σ) →
        (A ∪ σ).card + U.card ≤ D → avoidRank k S D (A ∪ σ) U = 0 := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        intro _ U hU hc
        rw [empty_union] at hU hc ⊢
        by_cases hU0 : U = ∅
        · rw [hU0, h0]
        · have h4 := key σ U hU hc
          rw [sdiff_eq_empty_iff_subset.mpr hTσ, ite_eq_right hU0] at h4
          omega
      | insert v A hv ih =>
        intro hA U hU hc
        rw [disjoint_insert_left] at hA
        rw [insert_union] at hU hc ⊢
        rw [disjoint_insert_right] at hU
        have hvA : v ∉ A ∪ σ := by
          rw [mem_union]
          exact not_or.mpr ⟨hv, hA.1⟩
        rw [card_insert_of_notMem hvA] at hc
        have h4 := avoidRank_insert_le (k := k) (D := D) hS hvA hU.1 (by omega)
        rw [ih hA.2 U hU.2 (by omega), ih hA.2 (insert v U)
          (disjoint_insert_left.mpr ⟨hvA, hU.2⟩)
          (by rw [card_insert_of_notMem hU.1]; omega)] at h4
        omega
    have h5 := h3 (ρ \ σ) sdiff_disjoint ∅ (disjoint_empty_left _)
      (by rw [sdiff_union_of_subset hσρ]; simpa using hD ρ hρ.prop)
    rw [sdiff_union_of_subset hσρ, avoidRank_of_maximal hD hac hρ] at h5
    omega
  refine ⟨T, hTS, hcone, ⟨Leray.isLowerSet_link hS T, ⟨disjoint_empty_left _, by rwa [empty_union]⟩,
    fun _ => card_le_of_mem_link hD, fun τ hτ j hj => ?_, fun τ hτ => ?_⟩⟩
  · rw [link_link hτ.1]
    exact hac _ hτ.2 j (by rw [card_union_of_disjoint hτ.1]; omega)
  · have h2 := hone _ hτ.2 subset_union_right
    rw [avoidRank, linkAvoiding_empty, card_empty, Nat.sub_zero, card_union_of_disjoint hτ.1,
      finrank_homologyOfCard_top fun s hs => by
        rw [← card_union_of_disjoint hτ.1]
        exact card_le_of_mem_link hD hs] at h2
    rw [link_link hτ.1, ← h2, show D - T.card - τ.card = D - (τ.card + T.card) by omega]

/-! ### Deletions in spheres -/

/-- **The support of the fundamental cycle.** If the links of `S` have the homology of spheres, each
vertex occurs in every cycle of the top dimension that is not zero. -/
theorem IsSphereLike.exists_mem_of_cycle (h : IsSphereLike k S D) {z : Finset ι →₀ k}
    (hz : z ∈ cyclesOfCard k S D) (hz0 : z ≠ 0) {v : ι} (hv : {v} ∈ S) :
    ∃ s, z s ≠ 0 ∧ v ∈ s := by
  induction D generalizing S z v with
  | zero => exact absurd (h.card_le _ hv) (by simp)
  | succ D ih =>
    obtain ⟨s₀, hs₀⟩ := Finsupp.ne_iff.mp hz0
    obtain ⟨hs₀S, hs₀c⟩ := (supp_iff k).mp hz.1 s₀ hs₀
    obtain ⟨w, hw⟩ : s₀.Nonempty := card_pos.mp (by omega)
    have hwS : {w} ∈ S := h.isLowerSet (singleton_subset_iff.mpr hw) hs₀S
    by_contra! hcon
    have hvw : v ≠ w := fun hvw => hcon s₀ hs₀ (hvw ▸ hw)
    -- The cycle `v - w`.
    let y : Finset ι →₀ k := Finsupp.single {v} 1 - Finsupp.single {w} 1
    have hyc : y ∈ cyclesOfCard k S 1 := by
      refine ⟨Submodule.sub_mem _ (Finsupp.single_mem_supported k 1 ⟨hv, card_singleton v⟩)
        (Finsupp.single_mem_supported k 1 ⟨hwS, card_singleton w⟩), ?_⟩
      change bd k _ = 0
      rw [map_sub, bd_single_one, bd_single_one, bdFace, bdFace, sum_singleton,
        sum_singleton]
      simp [sgn, pos, filter_singleton]
    have hyv : y {v} = 1 := by
      have : ({w} : Finset ι) ≠ {v} := fun h => hvw (singleton_injective h).symm
      simp [y, Finsupp.single_eq_of_ne this.symm]
    rcases D with _ | D
    · -- In dimension zero the space of the cycles has dimension one.
      have h1 := h.finrank_cycles ∅ h.empty_mem
      rw [Leray.link_empty, card_empty] at h1
      obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨z, hz⟩ : cyclesOfCard k S 1)
        fun h0 => hz0 (congrArg Subtype.val h0)).mp h1 ⟨y, hyc⟩
      have h2 := DFunLike.congr_fun (congrArg Subtype.val ha) {v}
      have h3 : z {v} = 0 := by
        by_contra h0
        exact hcon _ h0 (mem_singleton_self v)
      change a * z {v} = y {v} at h2
      rw [h3, hyv, mul_zero] at h2
      exact zero_ne_one h2
    · -- In higher dimensions the complex is connected.
      have hstep : ∀ a b : ι, a ≠ b → {a, b} ∈ S → (∃ s, z s ≠ 0 ∧ a ∈ s) →
          ∃ s, z s ≠ 0 ∧ b ∈ s := by
        rintro a b hab hS' ⟨s, hs, has⟩
        have haS : {a} ∈ S := h.isLowerSet (by simp) hS'
        obtain ⟨z₀, z₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp k hz.1 a
        have a₀ := avoids_of_supp_vertexDeletion k h₀
        have a₁ := avoids_of_supp_vertexLink k h₁
        have hz₁ := (eq_zero_of_add_cone_eq_zero k
          (Avoids.add k (avoids_bd k a₀) a₁) (Avoids.neg k (avoids_bd k a₁))
          ((bd_add_cone k z₀ z₁).symm.trans hz.2)).2
        have hval : ∀ t, a ∉ t → (z₀ + cone k a z₁) (insert a t) = sgn k (insert a t) a * z₁ t := by
          intro t ht
          rw [Finsupp.add_apply, cone_apply_insert k ht, not_not.mp fun h0 =>
            a₀ _ h0 (mem_insert_self a t), zero_add]
        have hne₁ : z₁ ≠ 0 := by
          rintro rfl
          have := hval (s.erase a) (notMem_erase a s)
          rw [insert_erase has, Finsupp.zero_apply, mul_zero] at this
          exact hs this
        have hlk := h.link haS
        rw [card_singleton, Nat.add_sub_cancel, ← vertexLink_eq_link] at hlk
        obtain ⟨t, ht, hbt⟩ := ih hlk (z := z₁) ⟨h₁, neg_eq_zero.mp hz₁⟩ hne₁ (v := b)
          ⟨by simpa using hab, hS'⟩
        refine ⟨insert a t, ?_, mem_insert_of_mem hbt⟩
        rw [hval t (a₁ t ht)]
        exact mul_ne_zero (fun h0 => by
          have := sgn_sq k (insert a t) a
          rw [h0, mul_zero] at this
          exact zero_ne_one this) ht
      have hac := h.acyc ∅ h.empty_mem 1 (by rw [card_empty]; omega)
      rw [Leray.link_empty] at hac
      obtain ⟨e, he, hey⟩ := hac y hyc.1 hyc.2
      classical
      let φ : Finset ι → k := fun s => if ∃ u, s = {u} ∧ ∃ t, z t ≠ 0 ∧ u ∈ t then 1 else 0
      have hφ : ∀ u, φ {u} = if ∃ t, z t ≠ 0 ∧ u ∈ t then 1 else 0 := fun u =>
        if_congr ⟨fun ⟨u', h1, h2⟩ => singleton_injective h1 ▸ h2, fun h2 => ⟨u, rfl, h2⟩⟩ rfl rfl
      have h1 : Finsupp.linearCombination k φ (bd k e) = 0 := by
        rw [← linearCombination_cobdry (A := k), linearCombination_congr_of_supp (c' := fun _ => 0)
          (fun ρ hρ hc => ?_) he, Finsupp.linearCombination_apply]
        · simp
        · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
          have h2 : φ {a} = φ {b} := by
            rw [hφ, hφ]
            exact if_congr ⟨hstep a b hab hρ, hstep b a hab.symm (pair_comm a b ▸ hρ)⟩ rfl rfl
          have h3 := sgn_mul_sgn_erase k (mem_insert_self a {b})
            (mem_insert_of_mem (mem_singleton_self b)) hab
          have h4 : ({a, b} : Finset ι).erase a = {b} := by
            rw [erase_insert (by simpa using hab)]
          have h5 : ({a, b} : Finset ι).erase b = {a} := by
            rw [pair_comm, erase_insert (by simpa using hab.symm)]
          have h6 : ∀ u : ι, sgn k {u} u = 1 := fun u => by simp [sgn, pos, filter_singleton]
          rw [h4, h5, h6, h6, mul_one, mul_one] at h3
          rw [cobdry_apply, sum_pair hab, h4, h5, h2, ← add_smul, h3, neg_add_cancel, zero_smul]
      rw [hey, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hφ, hφ,
        ite_eq_right (fun ⟨t, ht, hvt⟩ => hcon t ht hvt), ite_eq_left ⟨s₀, hs₀, hw⟩] at h1
      simp at h1

/-- **The deletion of a vertex of a sphere** has no homology on the chains with `D - 1` vertices. -/
theorem IsSphereLike.acyc_vertexDeletion (h : IsSphereLike k S D) (hD : 1 ≤ D) (v : ι) :
    Acyc k (vertexDeletion S v) (D - 1) := by
  have hac := h.acyc ∅ h.empty_mem (D - 1) (by rw [card_empty]; omega)
  rw [Leray.link_empty] at hac
  by_cases hv : {v} ∈ S
  swap
  · rwa [vertexDeletion_eq_self fun s hs hvs =>
      hv (h.isLowerSet (singleton_subset_iff.mpr hvs) hs)]
  intro z hz hbz
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hz hac ⊢
  -- The fundamental cycle.
  have h1 := h.finrank_cycles ∅ h.empty_mem
  rw [Leray.link_empty, card_empty] at h1
  have := Module.nontrivial_of_finrank_pos (h1 ▸ Nat.one_pos)
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : cyclesOfCard k S (n + 1))
  have hw0' : w ≠ 0 := fun h0 => hw0 (Subtype.ext h0)
  obtain ⟨s, hs, hvs⟩ := h.exists_mem_of_cycle hw hw0' hv
  obtain ⟨w₀, w₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp k hw.1 v
  have a₀ := avoids_of_supp_vertexDeletion k h₀
  have a₁ := avoids_of_supp_vertexLink k h₁
  obtain ⟨hw₀, hw₁⟩ := eq_zero_of_add_cone_eq_zero k
    (Avoids.add k (avoids_bd k a₀) a₁) (Avoids.neg k (avoids_bd k a₁))
    ((bd_add_cone k w₀ w₁).symm.trans hw.2)
  have hne₁ : w₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, add_zero] at hs
    exact a₀ s hs hvs
  -- The link has a cycle space of dimension one.
  have hlk := (h.link hv).finrank_cycles ∅ (h.link hv).empty_mem
  rw [Leray.link_empty, card_empty, card_singleton, Nat.add_sub_cancel, Nat.sub_zero,
    ← vertexLink_eq_link] at hlk
  obtain ⟨y, hy, hyz⟩ := hac z (supp_mono k vertexDeletion_subset hz) hbz
  obtain ⟨y₀, y₁, rfl, g₀, g₁⟩ := exists_add_cone_of_supp k hy v
  have b₀ := avoids_of_supp_vertexDeletion k g₀
  have b₁ := avoids_of_supp_vertexLink k g₁
  rw [bd_add_cone] at hyz
  obtain ⟨hy₀, hy₁⟩ := eq_zero_of_add_cone_eq_zero k (v := v) (c₀ := bd k y₀ + y₁ - z)
    (c₁ := -bd k y₁)
    (Avoids.sub k (Avoids.add k (avoids_bd k b₀) b₁) (avoids_of_supp_vertexDeletion k hz))
    (Avoids.neg k (avoids_bd k b₁)) (by
      rw [← sub_eq_zero.2 hyz]
      abel)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨w₁, h₁, neg_eq_zero.mp hw₁⟩ : cyclesOfCard k (vertexLink S v) n)
    fun h0 => hne₁ (congrArg Subtype.val h0)).mp hlk ⟨y₁, g₁, neg_eq_zero.mp hy₁⟩
  have ha' : a • w₁ = y₁ := congrArg Subtype.val ha
  refine ⟨y₀ - a • w₀, supp_sub k g₀ (Submodule.smul_mem _ a h₀), ?_⟩
  rw [map_sub, map_smul, eq_neg_of_add_eq_zero_left hw₀, smul_neg, ha', sub_neg_eq_add]
  exact sub_eq_zero.mp hy₀

/-- **The numbers `t(σ, U)` of a sphere** vanish for `U ≠ ∅`. -/
theorem IsSphereLike.acyc_linkAvoiding (h : IsSphereLike k S D) {U : Finset ι} (hU : U.Nonempty) :
    ∀ σ : Finset ι, σ.card + U.card ≤ D →
      Acyc k (linkAvoiding S σ U) (D - σ.card - U.card) := by
  have hbelow := fun U σ j => FaceRingLocalCohomology.acyc_linkAvoiding (R := k) h.isLowerSet h.acyc
    U σ j
  induction hU using Finset.Nonempty.cons_induction with
  | singleton v =>
    intro σ hc
    rw [card_singleton] at hc ⊢
    by_cases hvσ : v ∈ σ
    · rw [← insert_empty_eq, linkAvoiding_insert_of_mem hvσ]
      exact hbelow ∅ σ _ (by rw [card_empty]; omega)
    · rw [← insert_empty_eq, ← vertexDeletion_linkAvoiding, linkAvoiding_empty]
      by_cases hσ : σ ∈ S
      · exact (h.link hσ).acyc_vertexDeletion (by omega) v
      · rw [Leray.link_eq_empty h.isLowerSet hσ, vertexDeletion_eq_self fun s hs => absurd hs
          (Set.notMem_empty s)]
        exact acyc_empty _
  | cons v U hv hU ih =>
    intro σ hc
    rw [cons_eq_insert] at hc ⊢
    rw [card_insert_of_notMem hv] at hc ⊢
    by_cases hvσ : v ∈ σ
    · rw [linkAvoiding_insert_of_mem hvσ]
      exact hbelow U σ _ (by omega)
    · rw [← vertexDeletion_linkAvoiding]
      refine Leray.acyc_vertexDeletion (isLowerSet_linkAvoiding h.isLowerSet σ U)
        (hbelow U σ _ (by omega)) ?_
      rw [vertexLink_linkAvoiding hvσ hv]
      have h1 := ih (insert v σ) (by rw [card_insert_of_notMem hvσ]; omega)
      rwa [card_insert_of_notMem hvσ, show D - (σ.card + 1) - U.card = D - σ.card - (U.card + 1) by
        omega] at h1

end TopComb.FaceRingLocalCohomology
