module

public import TopComb.FaceRingLocalCohomology.Gorenstein

/-!
# Homology balls and spheres as families of finite sets

Let `k` be a field and let `S` be a finite family of finite sets, closed under subsets, that
contains the empty set, such as the faces of a complex together with the empty set. The condition
`TopComb.FaceRingLocalCohomology.IsSphereLike k S D` says that the link of each member `σ` has the
reduced homology of a sphere of dimension `D - |σ| - 1`; for a complex this is the property
Gorenstein* of dimension `D - 1`.

* `TopComb.GNumbers.apply_ne_zero_of_cycle`: a nonzero cycle on the members with `D` elements is
  nonzero at every member with `D` elements.
* `TopComb.GNumbers.mem_of_subset_of_card_eq`: a sphere that is contained in a sphere of the same
  dimension contains all its largest members.
* `TopComb.GNumbers.IsBallLike k S G D`: the family `S` is a homology ball with `D + 1` elements in
  its largest members and with the boundary `G`.
* `TopComb.GNumbers.IsBallLike.union`: **two balls that meet in their common boundary sphere form a
  sphere.**
* `TopComb.GNumbers.isBallLike_cone`: the cone over a sphere is a ball.
* `TopComb.GNumbers.isBallLike_of_union`: **if a sphere is the union of two families that meet in a
  sphere of dimension one less, both are balls**, provided that each largest member of the
  intersection lies in a larger member of each of the two families.
* `TopComb.GNumbers.isBallLike_deletion`: the deletion of a vertex of a sphere is a ball whose
  boundary is the link of the vertex.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.SetChain TopComb.FaceRingLocalCohomology

namespace TopComb.GNumbers

variable {ι : Type*} [LinearOrder ι] {k : Type*} [Field k] {S S₁ S₂ G : Set (Finset ι)} {D : ℕ}

/-! ### The fundamental cycle -/

/-- **The support of the fundamental cycle.** A nonzero cycle on the largest faces of a sphere is
nonzero at every face with `D` vertices. -/
theorem apply_ne_zero_of_cycle (h : IsSphereLike k S D) {z : Finset ι →₀ k}
    (hz : z ∈ cyclesOfCard k S D) (hz0 : z ≠ 0) {s : Finset ι} (hs : s ∈ S) (hc : #s = D) :
    z s ≠ 0 := by
  induction D generalizing S z s with
  | zero =>
    obtain rfl := card_eq_zero.mp hc
    obtain ⟨t, ht⟩ := Finsupp.ne_iff.mp hz0
    rwa [card_eq_zero.mp ((supp_iff k).mp hz.1 t ht).2] at ht
  | succ D ih =>
    obtain ⟨v, hv⟩ : s.Nonempty := card_pos.mp (by omega)
    have hvS : {v} ∈ S := h.isLowerSet (singleton_subset_iff.mpr hv) hs
    obtain ⟨t, ht, hvt⟩ := h.exists_mem_of_cycle hz hz0 hvS
    obtain ⟨z₀, z₁, rfl, h₀, h₁⟩ := Leray.exists_add_cone_of_supp k hz.1 v
    have a₀ := Leray.avoids_of_supp_vertexDeletion k h₀
    have a₁ := Leray.avoids_of_supp_vertexLink k h₁
    have hz₁ := (Leray.eq_zero_of_add_cone_eq_zero k
      (Leray.Avoids.add k (avoids_bd k a₀) a₁) (Leray.Avoids.neg k (avoids_bd k a₁))
      ((Leray.bd_add_cone k z₀ z₁).symm.trans hz.2)).2
    have hval : ∀ t, v ∉ t → (z₀ + cone k v z₁) (insert v t) = sgn k (insert v t) v * z₁ t := by
      intro t ht
      rw [Finsupp.add_apply, cone_apply_insert k ht, not_not.mp fun h0 =>
        a₀ _ h0 (mem_insert_self v t), zero_add]
    have hne₁ : z₁ ≠ 0 := by
      rintro rfl
      have := hval (t.erase v) (notMem_erase v t)
      rw [insert_erase hvt, Finsupp.zero_apply, mul_zero] at this
      exact ht this
    have hlk := h.link hvS
    rw [card_singleton, Nat.add_sub_cancel, ← Leray.vertexLink_eq_link] at hlk
    have h2 := ih hlk (z := z₁) ⟨h₁, neg_eq_zero.mp hz₁⟩ hne₁ (s := s.erase v)
      ⟨notMem_erase v s, by rwa [insert_erase hv]⟩ (by rw [card_erase_of_mem hv, hc]; rfl)
    have h3 := hval (s.erase v) (notMem_erase v s)
    rw [insert_erase hv] at h3
    rw [h3]
    refine mul_ne_zero (fun h0 => ?_) h2
    have := sgn_sq k s v
    rw [h0, mul_zero] at this
    exact zero_ne_one this

/-- A sphere-like family that is contained in a sphere-like family of the same dimension is equal
to it on the largest faces. -/
theorem mem_of_subset_of_card_eq (hG : IsSphereLike k G D) (h : IsSphereLike k S D) (hGS : G ⊆ S)
    {s : Finset ι} (hs : s ∈ S) (hc : #s = D) : s ∈ G := by
  have h1 := hG.finrank_cycles ∅ hG.empty_mem
  rw [Leray.link_empty, card_empty] at h1
  have := Module.nontrivial_of_finrank_pos (h1 ▸ Nat.one_pos)
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : cyclesOfCard k G D)
  have := apply_ne_zero_of_cycle h (z := w) ⟨supp_mono k hGS hw.1, hw.2⟩
    (fun h0 => hw0 (Subtype.ext h0)) hs hc
  exact ((supp_iff k).mp hw.1 s this).1

/-- In a sphere-like family each member lies in a member with `D` vertices. -/
theorem exists_subset_card_eq (hG : IsSphereLike k G D) {s : Finset ι} (hs : s ∈ G) :
    ∃ t ∈ G, s ⊆ t ∧ #t = D := by
  have h1 := hG.finrank_cycles s hs
  have := Module.nontrivial_of_finrank_pos (h1 ▸ Nat.one_pos)
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : cyclesOfCard k (Leray.link G s) (D - #s))
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.mp fun h0 : w = 0 => hw0 (Subtype.ext h0)
  obtain ⟨⟨h2, h3⟩, h4⟩ := (supp_iff k).mp hw.1 t ht
  have := hG.card_le s hs
  exact ⟨t ∪ s, h3, subset_union_right, by rw [card_union_of_disjoint h2]; omega⟩

/-- In a sphere whose largest members have `D + 1` elements, each member with `D` elements is in
exactly two of them. -/
theorem exists_pair_insert [Fintype ι] (h : IsSphereLike k S (D + 1)) {r : Finset ι} (hr : r ∈ S)
    (hc : #r = D) : ∃ v w, v ≠ w ∧ ∀ x, x ∉ r ∧ insert x r ∈ S ↔ x = v ∨ x = w := by
  have hl := h.link hr
  rw [hc, Nat.add_sub_cancel_left] at hl
  have h1 := finrank_cyclesOfCard (k := k) (fun s hs t ht => hl.isLowerSet ht hs) (Set.toFinite _)
    (n := 1) fun j hj => by
      have := hl.acyc ∅ hl.empty_mem j (by simpa using hj)
      rwa [Leray.link_empty] at this
  have h2 := hl.finrank_cycles ∅ hl.empty_mem
  rw [Leray.link_empty, card_empty] at h2
  have h0 : faces (Leray.link S r) 0 = {∅} := by
    ext s
    constructor
    · exact fun hs => card_eq_zero.mp hs.2
    · rintro rfl
      exact ⟨hl.empty_mem, card_empty⟩
  rw [h2, sum_range_succ, sum_range_one, h0, Set.ncard_singleton] at h1
  have h3 : (faces (Leray.link S r) 1).ncard = 2 := by
    push_cast at h1
    omega
  obtain ⟨s, t, hst, h4⟩ := Set.ncard_eq_two.mp h3
  have hs : s ∈ faces (Leray.link S r) 1 := h4 ▸ Set.mem_insert _ _
  have ht : t ∈ faces (Leray.link S r) 1 := h4 ▸ Set.mem_insert_of_mem _ rfl
  obtain ⟨v, rfl⟩ := card_eq_one.mp hs.2
  obtain ⟨w, rfl⟩ := card_eq_one.mp ht.2
  refine ⟨v, w, fun h => hst (h ▸ rfl), fun x => ?_⟩
  have h5 : x ∉ r ∧ insert x r ∈ S ↔ {x} ∈ faces (Leray.link S r) 1 := by
    rw [insert_eq, ← disjoint_singleton_left]
    exact (and_iff_left (card_singleton x)).symm
  rw [h5, h4, Set.mem_insert_iff, Set.mem_singleton_iff, singleton_inj, singleton_inj]

/-! ### Balls -/

variable (k S G D) in
/-- **Homology balls.** The family `S` is closed under subsets, its members have at most `D + 1`
elements, the links of the members of the subfamily `G` have no reduced homology, and the link of
each other member `σ` has the homology of a sphere of dimension `D - |σ|`. The family `G` is the
boundary of the ball. -/
structure IsBallLike : Prop where
  isLowerSet : IsLowerSet S
  subset : G ⊆ S
  card_le : ∀ σ ∈ S, #σ ≤ D + 1
  acyc : ∀ σ ∈ S, ∀ j, j + #σ < D + 1 → Acyc k (Leray.link S σ) j
  acyc_top : ∀ σ ∈ G, Acyc k (Leray.link S σ) (D + 1 - #σ)
  finrank_cycles : ∀ σ ∈ S, σ ∉ G →
    Module.finrank k (cyclesOfCard k (Leray.link S σ) (D + 1 - #σ)) = 1

/-- The link in a union of a set that is in only one of the two families. -/
theorem link_eq_link_of_notMem {S T : Set (Finset ι)} (hT : IsLowerSet T) {σ : Finset ι}
    (hσ : σ ∉ T) : Leray.link (S ∪ T) σ = Leray.link S σ := by
  rw [Leray.link_union, Leray.link_eq_empty hT hσ, Set.union_empty]

/-- If the homology vanishes on the largest members, there are no cycles on them. -/
theorem finrank_cyclesOfCard_eq_zero {S : Set (Finset ι)} {n : ℕ} (h : Acyc k S n)
    (hc : ∀ s ∈ S, #s ≤ n) : Module.finrank k (cyclesOfCard k S n) = 0 := by
  have : cyclesOfCard k S n = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := h z hz.1 hz.2
    have : y = 0 := by
      ext s
      by_contra h0
      obtain ⟨h1, h2⟩ := (supp_iff k).mp hy s h0
      have := hc s h1
      omega
    rw [this, map_zero]
    exact zero_mem _
  rw [this, finrank_bot]

/-- **Two balls with a common boundary form a sphere.** -/
theorem IsBallLike.union [Finite ι] (h₁ : IsBallLike k S₁ G D) (h₂ : IsBallLike k S₂ G D)
    (hG : IsSphereLike k G D) (hinter : S₁ ∩ S₂ = G) : IsSphereLike k (S₁ ∪ S₂) (D + 1) := by
  have key : ∀ σ ∈ G, (∀ j, j + #σ < D + 1 → Acyc k (Leray.link (S₁ ∪ S₂) σ) j) ∧
      Module.finrank k (cyclesOfCard k (Leray.link (S₁ ∪ S₂) σ) (D + 1 - #σ)) = 1 := by
    intro σ hσ
    have hσD := hG.card_le σ hσ
    have hd₁ := Leray.isLowerSet_link h₁.isLowerSet σ
    have hd₂ := Leray.isLowerSet_link h₂.isLowerSet σ
    have hdG := Leray.isLowerSet_link hG.isLowerSet σ
    have hac : ∀ j, j + #σ < D + 1 → Acyc k (Leray.link (S₁ ∪ S₂) σ) j := by
      intro j hj
      rw [Leray.link_union]
      rcases j with _ | j
      · intro z hz hbz
        have h0 : ∅ ∈ Leray.link S₁ σ :=
          ⟨disjoint_empty_left _, by rw [empty_union]; exact h₁.subset hσ⟩
        obtain ⟨y, hy, hyz⟩ := h₁.acyc σ (h₁.subset hσ) 0 hj z ((supp_iff k).mpr fun s hs => by
          obtain ⟨-, hc⟩ := (supp_iff k).mp hz s hs
          exact ⟨card_eq_zero.mp hc ▸ h0, hc⟩) hbz
        exact ⟨y, supp_mono k Set.subset_union_left hy, hyz⟩
      · refine acyc_union k (fun s hs t ht => hd₁ ht hs) (fun s hs t ht => hd₂ ht hs)
          (h₁.acyc σ (h₁.subset hσ) _ hj) (h₂.acyc σ (h₂.subset hσ) _ hj) ?_
        rw [← Leray.link_inter, hinter]
        exact hG.acyc σ hσ j (by omega)
    refine ⟨hac, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, D + 1 - #σ = m + 1 := ⟨D - #σ, by omega⟩
    have hmG : D - #σ = m := by omega
    have e₁ := finrank_cyclesOfCard (k := k) (fun s hs t ht => hd₁ ht hs) (Set.toFinite _)
      (n := m + 1) fun j hj => h₁.acyc σ (h₁.subset hσ) j (by omega)
    have e₂ := finrank_cyclesOfCard (k := k) (fun s hs t ht => hd₂ ht hs) (Set.toFinite _)
      (n := m + 1) fun j hj => h₂.acyc σ (h₂.subset hσ) j (by omega)
    have e₃ := finrank_cyclesOfCard (k := k) (fun s hs t ht => hdG ht hs) (Set.toFinite _)
      (n := m) fun j hj => hG.acyc σ hσ j (by omega)
    have e₄ := finrank_cyclesOfCard (k := k) (S := Leray.link (S₁ ∪ S₂) σ)
      (fun s hs t ht => Leray.isLowerSet_link (h₁.isLowerSet.union h₂.isLowerSet) σ ht hs)
      (Set.toFinite _) (n := m + 1) fun j hj => hac j (by omega)
    have t₁ := finrank_cyclesOfCard_eq_zero (h₁.acyc_top σ hσ)
      (fun s hs => FaceRingLocalCohomology.card_le_of_mem_link h₁.card_le hs)
    have t₂ := finrank_cyclesOfCard_eq_zero (h₂.acyc_top σ hσ)
      (fun s hs => FaceRingLocalCohomology.card_le_of_mem_link h₂.card_le hs)
    have t₃ := hG.finrank_cycles σ hσ
    rw [hm] at t₁ t₂ ⊢
    rw [hmG] at t₃
    rw [t₁] at e₁
    rw [t₂] at e₂
    rw [t₃] at e₃
    have hcount : ∀ i, ((faces (Leray.link (S₁ ∪ S₂) σ) i).ncard : ℤ) =
        (faces (Leray.link S₁ σ) i).ncard + (faces (Leray.link S₂ σ) i).ncard -
          (faces (Leray.link G σ) i).ncard := by
      intro i
      have h3 : faces (Leray.link (S₁ ∪ S₂) σ) i =
          faces (Leray.link S₁ σ) i ∪ faces (Leray.link S₂ σ) i := by
        rw [Leray.link_union]
        exact Set.ext fun s => or_and_right
      have h4 : faces (Leray.link G σ) i =
          faces (Leray.link S₁ σ) i ∩ faces (Leray.link S₂ σ) i := by
        rw [← hinter, Leray.link_inter]
        exact Set.ext fun s => and_and_right
      have := Set.ncard_union_add_ncard_inter (faces (Leray.link S₁ σ) i)
        (faces (Leray.link S₂ σ) i)
      rw [h3, h4]
      omega
    have h0 : faces (Leray.link G σ) (m + 1) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      have := FaceRingLocalCohomology.card_le_of_mem_link hG.card_le hs.1
      have := hs.2
      omega
    simp only [hcount, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at e₄
    rw [← e₁, ← e₂, sum_range_succ, ← e₃, h0] at e₄
    have h5 : ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have h6 : ((Module.finrank k (cyclesOfCard k (Leray.link (S₁ ∪ S₂) σ) (m + 1)) : ℕ) : ℤ)
        = 1 := by
      simp only [Set.ncard_empty, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, pow_succ,
        add_zero, zero_sub] at e₄
      linear_combination (-(-1 : ℤ) ^ m) * e₄ + (1 -
        (Module.finrank k (cyclesOfCard k (Leray.link (S₁ ∪ S₂) σ) (m + 1)) : ℤ)) * h5
    exact_mod_cast h6
  have hone : ∀ {S T : Set (Finset ι)}, IsBallLike k S G D → IsLowerSet T → S ∩ T = G →
      ∀ σ ∈ S, σ ∉ G → (∀ j, j + #σ < D + 1 → Acyc k (Leray.link (S ∪ T) σ) j) ∧
        Module.finrank k (cyclesOfCard k (Leray.link (S ∪ T) σ) (D + 1 - #σ)) = 1 := by
    intro S T h hT hST σ hσ hσG
    rw [link_eq_link_of_notMem hT fun h' => hσG (hST ▸ ⟨hσ, h'⟩)]
    exact ⟨h.acyc σ hσ, h.finrank_cycles σ hσ hσG⟩
  have hall : ∀ σ ∈ S₁ ∪ S₂, (∀ j, j + #σ < D + 1 → Acyc k (Leray.link (S₁ ∪ S₂) σ) j) ∧
      Module.finrank k (cyclesOfCard k (Leray.link (S₁ ∪ S₂) σ) (D + 1 - #σ)) = 1 := by
    intro σ hσ
    by_cases hσG : σ ∈ G
    · exact key σ hσG
    rcases hσ with hσ | hσ
    · exact hone h₁ h₂.isLowerSet hinter σ hσ hσG
    · rw [Set.union_comm]
      exact hone h₂ h₁.isLowerSet (by rw [Set.inter_comm, hinter]) σ hσ hσG
  exact ⟨h₁.isLowerSet.union h₂.isLowerSet, .inl (h₁.subset hG.empty_mem),
    fun σ hσ => hσ.elim (h₁.card_le σ) (h₂.card_le σ), fun σ hσ => (hall σ hσ).1,
    fun σ hσ => (hall σ hσ).2⟩

/-- **The cone over a sphere is a ball** whose boundary is the sphere. -/
theorem isBallLike_cone [Finite ι] (hG : IsSphereLike k G D) {v : ι} (hv : ∀ s ∈ G, v ∉ s) :
    IsBallLike k {s | s.erase v ∈ G} G D := by
  have hS : IsLowerSet {s : Finset ι | s.erase v ∈ G} :=
    fun s t hts hs => hG.isLowerSet (erase_subset_erase v hts) hs
  have hac : ∀ σ : Finset ι, v ∉ σ → ∀ j, Acyc k (Leray.link {s | s.erase v ∈ G} σ) j := by
    have := Fintype.ofFinite ι
    intro σ hσ j
    refine acyc_of_cone k (v := v) (S := Leray.link {s | s.erase v ∈ G} σ) (fun s hs => ?_) j
    refine ⟨disjoint_insert_left.mpr ⟨hσ, hs.1⟩, ?_⟩
    have h1 : (s ∪ σ).erase v ∈ G := hs.2
    change (insert v s ∪ σ).erase v ∈ G
    rwa [insert_union, erase_insert_eq_erase]
  have hsub : G ⊆ {s | s.erase v ∈ G} := fun s hs => by
    change s.erase v ∈ G
    rwa [erase_eq_of_notMem (hv s hs)]
  have hlk : ∀ σ : Finset ι, v ∈ σ → Leray.link {s | s.erase v ∈ G} σ =
      Leray.link G (σ.erase v) := by
    intro σ hσ
    ext s
    have h1 : v ∉ s → (s ∪ σ).erase v = s ∪ σ.erase v := fun h => by
      rw [erase_union_distrib, erase_eq_of_notMem h]
    constructor
    · rintro ⟨h2, h3⟩
      have h4 : v ∉ s := fun h => disjoint_left.mp h2 h hσ
      exact ⟨h2.mono_right (erase_subset _ _), h1 h4 ▸ h3⟩
    · rintro ⟨h2, h3⟩
      have h4 : v ∉ s := fun h => hv _ h3 (mem_union_left _ h)
      refine ⟨?_, ?_⟩
      · rw [← insert_erase hσ, disjoint_insert_right]
        exact ⟨h4, h2⟩
      · change (s ∪ σ).erase v ∈ G
        rwa [h1 h4]
  have hcv : ∀ σ : Finset ι, v ∈ σ → #σ = #(σ.erase v) + 1 := fun σ hσ =>
    (card_erase_add_one hσ).symm
  refine ⟨hS, hsub, fun σ hσ => ?_, fun σ hσ j hj => ?_, fun σ hσ => hac σ (hv σ hσ) _,
    fun σ hσ hσG => ?_⟩
  · have := hG.card_le _ hσ
    have := pred_card_le_card_erase (s := σ) (a := v)
    omega
  · by_cases hvσ : v ∈ σ
    · rw [hlk σ hvσ]
      refine hG.acyc _ hσ j ?_
      have := hcv σ hvσ
      omega
    · exact hac σ hvσ j
  · have hvσ : v ∈ σ := by
      by_contra h
      exact hσG (by rwa [Set.mem_ofPred_eq, erase_eq_of_notMem h] at hσ)
    rw [hlk σ hvσ, hcv σ hvσ, Nat.add_sub_add_right]
    exact hG.finrank_cycles _ hσ
/-- Let a sphere be the union of `T₁` and `T₂`, which meet in a sphere of dimension one less, and
suppose that each of them has a largest face that is not in the other. Then `T₁` has no homology. -/
theorem acyc_of_union {T₁ T₂ H : Set (Finset ι)} {n : ℕ} (h : IsSphereLike k (T₁ ∪ T₂) (n + 1))
    (hH : IsSphereLike k H n) (hd₁ : IsLowerSet T₁) (hd₂ : IsLowerSet T₂) (hinter : T₁ ∩ T₂ = H)
    (h₁ : ∃ s ∈ T₁, s ∉ T₂ ∧ #s = n + 1) (h₂ : ∃ s ∈ T₂, s ∉ T₁ ∧ #s = n + 1) {j : ℕ}
    (hj : j ≤ n + 1) : Acyc k T₁ j := by
  classical
  obtain ⟨s₁, hs₁, hs₁', hc₁⟩ := h₁
  obtain ⟨s₂, hs₂, hs₂', hc₂⟩ := h₂
  -- Chains split.
  have hsplit : ∀ i (y : Finset ι →₀ k), supp k (T₁ ∪ T₂) i y →
      ∃ y₁ y₂, y = y₁ + y₂ ∧ supp k T₁ i y₁ ∧ supp k T₂ i y₂ := by
    intro i y hy
    refine ⟨y.filter (· ∈ T₁), y.filter (· ∉ T₁), (Finsupp.filter_add_filter_not _ _).symm,
      (supp_iff k).mpr fun s hs => ?_, (supp_iff k).mpr fun s hs => ?_⟩
    · rw [Finsupp.filter_apply] at hs
      split_ifs at hs with h1
      · exact ⟨h1, ((supp_iff k).mp hy s hs).2⟩
      · exact absurd rfl hs
    · rw [Finsupp.filter_apply] at hs
      split_ifs at hs with h1
      · exact absurd rfl hs
      · obtain ⟨h2, h3⟩ := (supp_iff k).mp hy s hs
        exact ⟨h2.resolve_left h1, h3⟩
  have hbdH : ∀ i (y₁ y₂ : Finset ι →₀ k), supp k T₁ (i + 1) y₁ → supp k T₂ (i + 1) y₂ →
      supp k T₁ i (bd k y₂ + bd k y₁) → supp k H i (bd k y₂) := by
    intro i y₁ y₂ hy₁ hy₂ hb
    have h1 := supp_bd k (fun s hs t ht => hd₁ ht hs) hy₁
    have h2 := supp_bd k (fun s hs t ht => hd₂ ht hs) hy₂
    have h3 := supp_sub k hb h1
    rw [add_sub_cancel_right] at h3
    refine (supp_iff k).mpr fun s hs => ?_
    obtain ⟨h4, h5⟩ := (supp_iff k).mp h2 s hs
    exact ⟨hinter ▸ ⟨((supp_iff k).mp h3 s hs).1, h4⟩, h5⟩
  have hsub : T₁ ⊆ T₁ ∪ T₂ := Set.subset_union_left
  have hsub' : T₂ ⊆ T₁ ∪ T₂ := Set.subset_union_right
  -- Largest cycles.
  have htop : ∀ z : Finset ι →₀ k, supp k (T₁ ∪ T₂) (n + 1) z → bd k z = 0 → (z s₂ = 0 ∨ z s₁ = 0) →
      z = 0 := by
    intro z hz hbz h0
    by_contra hne
    exact h0.elim (apply_ne_zero_of_cycle h ⟨hz, hbz⟩ hne (hsub' hs₂) hc₂)
      (apply_ne_zero_of_cycle h ⟨hz, hbz⟩ hne (hsub hs₁) hc₁)
  have hval : ∀ {T : Set (Finset ι)} {i : ℕ} {z : Finset ι →₀ k} {s : Finset ι}, supp k T i z →
      s ∉ T → z s = 0 := fun hz hs => by
    by_contra h0
    exact hs ((supp_iff k).mp hz _ h0).1
  intro z hz hbz
  rcases hj.lt_or_eq with hj | rfl
  swap
  · exact ⟨0, supp_zero k _ _, by
      rw [map_zero, htop z (supp_mono k hsub hz) hbz (.inl (hval hz hs₂'))]⟩
  have hac := h.acyc ∅ h.empty_mem j (by rwa [card_empty])
  rw [Leray.link_empty] at hac
  obtain ⟨y, hy, rfl⟩ := hac z (supp_mono k hsub hz) hbz
  obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := hsplit _ y hy
  have hb₂ : supp k H j (bd k y₂) := hbdH j y₁ y₂ hy₁ hy₂ (by rwa [add_comm, ← map_add])
  -- It is enough to bound the part in the intersection.
  suffices h5 : ∃ w, supp k T₁ (j + 1) w ∧ bd k w = bd k y₂ by
    obtain ⟨w, hw, hbw⟩ := h5
    exact ⟨y₁ + w, supp_add k hy₁ hw, by rw [map_add, map_add, hbw]⟩
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj' | rfl
  · have hacH := hH.acyc ∅ hH.empty_mem j (by rwa [card_empty])
    rw [Leray.link_empty] at hacH
    obtain ⟨u, hu, hbu⟩ := hacH _ hb₂ (bd_bd k y₂)
    exact ⟨u, supp_mono k (hinter ▸ Set.inter_subset_left) hu, hbu⟩
  · -- The boundary of a part of the fundamental cycle spans the cycles of the intersection.
    have f1 := h.finrank_cycles ∅ h.empty_mem
    rw [Leray.link_empty, card_empty] at f1
    have := Module.nontrivial_of_finrank_pos (f1 ▸ Nat.one_pos)
    obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : cyclesOfCard k (T₁ ∪ T₂) (j + 1))
    have hw0' : w ≠ 0 := fun h0 => hw0 (Subtype.ext h0)
    obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := hsplit _ w hw.1
    have hbw : bd k w₁ + bd k w₂ = 0 := by
      rw [← map_add]
      exact hw.2
    have hbw' : bd k w₂ = -bd k w₁ := eq_neg_of_add_eq_zero_right hbw
    have hb₁ : supp k H j (bd k w₂) := hbdH j w₁ w₂ hw₁ hw₂ (by
      rw [add_comm, hbw]
      exact supp_zero k _ _)
    have hne : bd k w₂ ≠ 0 := by
      intro h0
      have h6 := htop w₂ (supp_mono k hsub' hw₂) h0 (.inr (hval hw₂ hs₁'))
      have h7 := htop w₁ (supp_mono k hsub hw₁) (by
        rw [h0] at hbw
        simpa using hbw) (.inl (hval hw₁ hs₂'))
      exact hw0' (by rw [h6, h7, add_zero])
    have f2 := hH.finrank_cycles ∅ hH.empty_mem
    rw [Leray.link_empty, card_empty] at f2
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero'
      (⟨bd k w₂, hb₁, bd_bd k w₂⟩ : cyclesOfCard k H (j - 0))
      fun h0 => hne (congrArg Subtype.val h0)).mp f2 ⟨bd k y₂, hb₂, bd_bd k y₂⟩
    have ha' : a • bd k w₂ = bd k y₂ := congrArg Subtype.val ha
    refine ⟨-(a • w₁), Submodule.neg_mem _ (Submodule.smul_mem _ _ hw₁), ?_⟩
    rw [← ha', map_neg, map_smul, hbw', smul_neg]

/-- **Halves of a sphere are balls.** Let a sphere be the union of `S₁` and `S₂`, let the
intersection `G` be a sphere of dimension one less, and suppose that each largest member of `G` is
in a larger member of `S₁` and in one of `S₂`. Then `S₁` is a ball with the boundary `G`. -/
theorem isBallLike_of_union (h : IsSphereLike k (S₁ ∪ S₂) (D + 1))
    (hG : IsSphereLike k G D) (hd₁ : IsLowerSet S₁) (hd₂ : IsLowerSet S₂) (hinter : S₁ ∩ S₂ = G)
    (h₁ : ∀ σ ∈ G, #σ = D → ∃ τ ∈ S₁, σ ⊆ τ ∧ #τ = D + 1)
    (h₂ : ∀ σ ∈ G, #σ = D → ∃ τ ∈ S₂, σ ⊆ τ ∧ #τ = D + 1) : IsBallLike k S₁ G D := by
  have hsub : G ⊆ S₁ := hinter ▸ Set.inter_subset_left
  have key : ∀ σ ∈ G, ∀ j ≤ D + 1 - #σ, Acyc k (Leray.link S₁ σ) j := by
    intro σ hσ j hj
    have hσD := hG.card_le σ hσ
    have hex : ∀ {T T' : Set (Finset ι)}, T ∩ T' = G →
        (∀ σ ∈ G, #σ = D → ∃ τ ∈ T, σ ⊆ τ ∧ #τ = D + 1) →
          ∃ s ∈ Leray.link T σ, s ∉ Leray.link T' σ ∧ #s = D - #σ + 1 := by
      intro T T' hT hT'
      obtain ⟨ρ, hρ, hσρ, hc⟩ := exists_subset_card_eq hG hσ
      obtain ⟨τ, hτ, hρτ, hcτ⟩ := hT' ρ hρ hc
      have h3 : τ \ σ ∪ σ = τ := sdiff_union_of_subset (hσρ.trans hρτ)
      refine ⟨τ \ σ, ⟨sdiff_disjoint, by rwa [h3]⟩, fun h4 => ?_, by
        rw [card_sdiff_of_subset (hσρ.trans hρτ)]
        omega⟩
      have h5 : τ ∈ T' := h3 ▸ h4.2
      have := hG.card_le τ (hT ▸ ⟨hτ, h5⟩)
      omega
    have h3 := h.link (σ := σ) (.inl (hsub hσ))
    rw [Leray.link_union, show D + 1 - #σ = D - #σ + 1 by omega] at h3
    exact acyc_of_union h3 (hG.link hσ) (Leray.isLowerSet_link hd₁ σ)
      (Leray.isLowerSet_link hd₂ σ) (by rw [← Leray.link_inter, hinter])
      (hex hinter h₁) (hex (Set.inter_comm S₁ S₂ ▸ hinter) h₂) (by omega)
  refine ⟨hd₁, hsub, fun σ hσ => h.card_le σ (.inl hσ), fun σ hσ j hj => ?_,
    fun σ hσ => key σ hσ _ le_rfl, fun σ hσ hσG => ?_⟩
  · by_cases hσG : σ ∈ G
    · exact key σ hσG j (by omega)
    · rw [← link_eq_link_of_notMem hd₂ fun h' => hσG (hinter ▸ ⟨hσ, h'⟩)]
      exact h.acyc σ (.inl hσ) j hj
  · rw [← link_eq_link_of_notMem hd₂ fun h' => hσG (hinter ▸ ⟨hσ, h'⟩)]
    exact h.finrank_cycles σ (.inl hσ)

/-- **The deletion of a vertex of a sphere** is a ball whose boundary is the link of the vertex. -/
theorem isBallLike_deletion [Fintype ι] (h : IsSphereLike k S (D + 1)) {b : ι} (hb : {b} ∈ S) :
    IsBallLike k {s | s ∈ S ∧ b ∉ s} (Leray.link S {b}) D := by
  have hl := h.link hb
  rw [card_singleton, Nat.add_sub_cancel] at hl
  have hmem : ∀ s, s ∈ Leray.link S {b} ↔ b ∉ s ∧ insert b s ∈ S := fun s => by
    rw [Leray.mem_link, disjoint_singleton_right, union_comm, insert_eq]
  have hunion : {s | s ∈ S ∧ b ∉ s} ∪ {s | s.erase b ∈ Leray.link S {b}} = S := by
    ext s
    constructor
    · rintro (hs | hs)
      · exact hs.1
      · exact h.isLowerSet (subset_insert_iff.mpr Subset.rfl) ((hmem _).mp hs).2
    · intro hs
      by_cases hbs : b ∈ s
      · exact .inr ((hmem _).mpr ⟨notMem_erase b s, by rwa [insert_erase hbs]⟩)
      · exact .inl ⟨hs, hbs⟩
  refine isBallLike_of_union (S₂ := {s | s.erase b ∈ Leray.link S {b}}) (by rwa [hunion]) hl
    (fun s t hts hs => ⟨h.isLowerSet hts hs.1, fun h => hs.2 (hts h)⟩)
    (isBallLike_cone hl fun s hs => ((hmem s).mp hs).1).isLowerSet ?_ (fun σ hσ hc => ?_)
    fun σ hσ hc => ?_
  · ext s
    constructor
    · rintro ⟨⟨-, hs⟩, hs'⟩
      rwa [Set.mem_ofPred_eq, erase_eq_of_notMem hs] at hs'
    · intro hs
      have h1 := (hmem s).mp hs
      refine ⟨⟨h.isLowerSet (subset_insert _ _) h1.2, h1.1⟩, ?_⟩
      rwa [Set.mem_ofPred_eq, erase_eq_of_notMem h1.1]
  · obtain ⟨h1, h2⟩ := (hmem σ).mp hσ
    obtain ⟨v, w, hvw, h3⟩ := exists_pair_insert h (h.isLowerSet (subset_insert _ _) h2) hc
    obtain ⟨x, hxb, hx⟩ : ∃ x, x ≠ b ∧ (x ∉ σ ∧ insert x σ ∈ S) := by
      by_cases hvb : v = b
      · exact ⟨w, fun h4 => hvw (hvb.trans h4.symm), (h3 w).mpr (.inr rfl)⟩
      · exact ⟨v, hvb, (h3 v).mpr (.inl rfl)⟩
    exact ⟨insert x σ, ⟨hx.2, fun h4 => (mem_insert.mp h4).elim (fun h5 => hxb h5.symm) h1⟩,
      subset_insert _ _, by rw [card_insert_of_notMem hx.1, hc]⟩
  · have h1 := ((hmem σ).mp hσ).1
    exact ⟨insert b σ, by rwa [Set.mem_ofPred_eq, erase_insert h1], subset_insert _ _, by
      rw [card_insert_of_notMem h1, hc]⟩

end TopComb.GNumbers
