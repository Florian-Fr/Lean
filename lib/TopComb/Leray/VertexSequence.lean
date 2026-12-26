module

public import TopComb.Simplicial.OrientedChains
public import TopComb.Simplicial.Homology.FlagVanishing

/-!
# The link and the deletion of a vertex

Let `S` be a simplicial complex, given as a family of finite sets closed under subsets, and let `v`
be a vertex. The star of `v` is a cone, and the long exact sequence

`… → H̃ᵢ₊₁(S) → H̃ᵢ(lk v) → H̃ᵢ(S ∖ v) → H̃ᵢ(S) → H̃ᵢ₋₁(lk v) → …`

relates the reduced homology of `S`, of the link `{s | v ∉ s, s ∪ {v} ∈ S}` and of the deletion
`{s ∈ S | v ∉ s}`. This file proves the consequences of its exactness for the vanishing of homology,
directly on the set-indexed chains of `TopComb.SetChain`, with coefficients in any commutative ring.
The predicate `SetChain.Acyc R S n` says that the cycles of `S` with `n` vertices bound; it is the
vanishing of `H̃ₙ₋₁(S; R)`.

* `TopComb.Leray.vertexDeletion`, `TopComb.Leray.vertexLink`;
* `TopComb.Leray.exists_add_cone`: a chain is `c₀ + v * c₁` with `c₀`, `c₁` avoiding `v`;
* `TopComb.Leray.BoundsIn`: cycles of `A` that bound in `B` bound in `A`, that is, `A ⊆ B` induces
  an injective map in reduced homology in one degree;
* `TopComb.Leray.acyc_of_boundsIn`, `TopComb.Leray.boundsIn_of_acyc`: the parts of the sequence
  around the map `H̃ᵢ(lk v) → H̃ᵢ(S ∖ v)`;
* `TopComb.Leray.acyc_vertexLink`, `TopComb.Leray.acyc_vertexDeletion`: the vanishing for the link
  and for the deletion.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-- The faces of `S` that do not contain the vertex `v`. -/
def vertexDeletion (S : Set (Finset α)) (v : α) : Set (Finset α) := {s | s ∈ S ∧ v ∉ s}

/-- The link of the vertex `v`: the sets `s` without `v` such that `s ∪ {v}` is a face. -/
def vertexLink (S : Set (Finset α)) (v : α) : Set (Finset α) := {s | v ∉ s ∧ insert v s ∈ S}

variable {S : Set (Finset α)} {v : α}

omit [LinearOrder α] in
theorem mem_vertexDeletion {s : Finset α} : s ∈ vertexDeletion S v ↔ s ∈ S ∧ v ∉ s := Iff.rfl

omit [LinearOrder α] in
theorem vertexDeletion_subset : vertexDeletion S v ⊆ S := fun _ hs => hs.1

theorem mem_vertexLink {s : Finset α} : s ∈ vertexLink S v ↔ v ∉ s ∧ insert v s ∈ S := Iff.rfl

omit [LinearOrder α] in
theorem isLowerSet_vertexDeletion (hS : IsLowerSet S) : IsLowerSet (vertexDeletion S v) :=
  fun _ _ hba ha => ⟨hS hba ha.1, fun h => ha.2 (hba h)⟩

theorem isLowerSet_vertexLink (hS : IsLowerSet S) : IsLowerSet (vertexLink S v) :=
  fun _ _ hba ha => ⟨fun h => ha.1 (hba h), hS (insert_subset_insert v hba) ha.2⟩

theorem vertexLink_subset_vertexDeletion (hS : IsLowerSet S) :
    vertexLink S v ⊆ vertexDeletion S v :=
  fun s hs => ⟨hS (subset_insert v s) hs.2, hs.1⟩

/-! ### Linear maps on chains -/

omit [LinearOrder α] in
/-- A linear map that sends the faces of `S` with `n` vertices to chains of `T` with `m` vertices
sends the chains of `S` with `n` vertices to chains of `T` with `m` vertices. -/
theorem supp_map {β : Type*} {S : Set (Finset α)} {T : Set (Finset β)} {n m : ℕ}
    {f : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R)}
    (h : ∀ s ∈ S, #s = n → supp R T m (f (single s 1))) {c : Finset α →₀ R} (hc : supp R S n c) :
    supp R T m (f c) := by
  have h1 : (Finsupp.supported R R (faces S n) : Submodule R (Finset α →₀ R)) ≤
      (Finsupp.supported R R (faces T m)).comap f := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs.1 hs.2
  exact h1 hc

omit [LinearOrder α] in
/-- Linear maps that agree on the faces of `S` with `n` vertices agree on the chains of `S` with `n`
vertices. -/
theorem eq_of_supp {S : Set (Finset α)} {n : ℕ} {c : Finset α →₀ R} (hc : supp R S n c)
    {M : Type*} [AddCommGroup M] [Module R M] (f g : (Finset α →₀ R) →ₗ[R] M)
    (h : ∀ s ∈ S, #s = n → f (single s 1) = g (single s 1)) : f c = g c := by
  have h1 : Set.EqOn f g (Submodule.span R ((fun s => single s (1 : R)) '' faces S n)) :=
    LinearMap.eqOn_span fun x hx => by
      obtain ⟨s, hs, rfl⟩ := hx
      exact h s hs.1 hs.2
  refine h1 ?_
  rw [← Finsupp.supported_eq_span_single]
  exact hc

/-! ### Chains and a vertex -/

/-- **Decomposition of a chain with respect to a vertex** `v`: every chain is `c₀ + v * c₁` with
chains `c₀`, `c₁` whose faces do not contain `v`. -/
theorem exists_add_cone (v : α) (c : Finset α →₀ R) :
    ∃ c₀ c₁ : Finset α →₀ R, c = c₀ + cone R v c₁ ∧ (∀ s, c₀ s ≠ 0 → c s ≠ 0 ∧ v ∉ s) ∧
      ∀ s, c₁ s ≠ 0 → c (insert v s) ≠ 0 ∧ v ∉ s := by
  classical
  let c₁ : Finset α →₀ R := Finsupp.onFinset (c.support.image fun s => s.erase v)
    (fun t => if v ∈ t then 0 else sgn R (insert v t) v * c (insert v t)) (by
      intro t ht
      split_ifs at ht with hv
      · exact absurd rfl ht
      · exact mem_image.2 ⟨insert v t, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul ht),
          erase_insert hv⟩)
  have h₁ : ∀ t, c₁ t = if v ∈ t then 0 else sgn R (insert v t) v * c (insert v t) := fun _ => rfl
  refine ⟨c.filter (v ∉ ·), c₁, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · ext s
    rw [Finsupp.add_apply, Finsupp.filter_apply]
    by_cases hv : v ∈ s
    · rw [ite_eq_right (not_not.2 hv), zero_add]
      conv_rhs => rw [← insert_erase hv]
      rw [cone_apply_insert R (notMem_erase v s), h₁, ite_eq_right (notMem_erase v s),
        insert_erase hv, ← mul_assoc, sgn_sq, one_mul]
    · rw [ite_eq_left hv]
      have : cone R v c₁ s = 0 := by
        by_contra h
        obtain ⟨t, -, -, rfl⟩ := exists_of_cone_apply_ne_zero R h
        exact hv (mem_insert_self v t)
      rw [this, add_zero]
  · rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hv
    · exact absurd rfl hs
    · exact ⟨hs, hv⟩
  · rw [h₁] at hs
    split_ifs at hs with hv
    · exact absurd rfl hs
    · exact ⟨right_ne_zero_of_mul hs, hv⟩

/-- The two parts of a chain `c₀ + v * c₁` are determined by it. -/
theorem eq_zero_of_add_cone_eq_zero {c₀ c₁ : Finset α →₀ R} (h₀ : Avoids R v c₀)
    (h₁ : Avoids R v c₁) (h : c₀ + cone R v c₁ = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have key : c₁ = 0 := by
    ext t
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra ht
    have hv := h₁ t ht
    have h2 : c₀ (insert v t) = 0 := by
      by_contra h3
      exact h₀ _ h3 (mem_insert_self v t)
    have h3 := DFunLike.congr_fun h (insert v t)
    rw [Finsupp.add_apply, h2, zero_add, cone_apply_insert R hv, Finsupp.coe_zero,
      Pi.zero_apply] at h3
    apply ht
    rw [← one_mul (c₁ t), ← sgn_sq R (insert v t) v, mul_assoc, h3, mul_zero]
  subst key
  exact ⟨by simpa using h, rfl⟩

omit [LinearOrder α] in
theorem Avoids.add {c c' : Finset α →₀ R} (h : Avoids R v c) (h' : Avoids R v c') :
    Avoids R v (c + c') := by
  intro t ht
  by_cases h1 : c t = 0
  · refine h' t fun h2 => ht ?_
    rw [Finsupp.add_apply, h1, h2, add_zero]
  · exact h t h1

omit [LinearOrder α] in
theorem Avoids.neg {c : Finset α →₀ R} (h : Avoids R v c) : Avoids R v (-c) :=
  fun t ht => h t fun h1 => ht (by rw [Finsupp.neg_apply, h1, neg_zero])

omit [LinearOrder α] in
theorem Avoids.sub {c c' : Finset α →₀ R} (h : Avoids R v c) (h' : Avoids R v c') :
    Avoids R v (c - c') := by
  rw [sub_eq_add_neg]
  exact Avoids.add R h (Avoids.neg R h')

omit [LinearOrder α] in
theorem supp_neg {n : ℕ} {c : Finset α →₀ R} (h : supp R S n c) : supp R S n (-c) :=
  Submodule.neg_mem _ h

omit [LinearOrder α] in
theorem avoids_of_supp_vertexDeletion {n : ℕ} {c : Finset α →₀ R}
    (h : supp R (vertexDeletion S v) n c) : Avoids R v c :=
  fun s hs => ((supp_iff R).1 h s hs).1.2

theorem avoids_of_supp_vertexLink {n : ℕ} {c : Finset α →₀ R}
    (h : supp R (vertexLink S v) n c) : Avoids R v c :=
  fun s hs => ((supp_iff R).1 h s hs).1.1

/-- The cone `v * c` over a chain of the link of `v` is a chain of the complex. -/
theorem supp_cone_of_vertexLink {n : ℕ} {c : Finset α →₀ R} (h : supp R (vertexLink S v) n c) :
    supp R S (n + 1) (cone R v c) := by
  rw [supp_iff] at h ⊢
  intro s hs
  obtain ⟨t, ht, hv, rfl⟩ := exists_of_cone_apply_ne_zero R hs
  exact ⟨(h t ht).1.2, by rw [card_insert_of_notMem hv, (h t ht).2]⟩

/-- The decomposition of a chain of `S`: a chain of the deletion plus the cone over a chain of the
link. -/
theorem exists_add_cone_of_supp {n : ℕ} {c : Finset α →₀ R} (hc : supp R S (n + 1) c) (v : α) :
    ∃ c₀ c₁ : Finset α →₀ R, c = c₀ + cone R v c₁ ∧ supp R (vertexDeletion S v) (n + 1) c₀ ∧
      supp R (vertexLink S v) n c₁ := by
  obtain ⟨c₀, c₁, h, h₀, h₁⟩ := exists_add_cone R v c
  rw [supp_iff] at hc
  refine ⟨c₀, c₁, h, (supp_iff R).2 fun s hs => ?_, (supp_iff R).2 fun s hs => ?_⟩
  · obtain ⟨h2, h3⟩ := h₀ s hs
    exact ⟨⟨(hc s h2).1, h3⟩, (hc s h2).2⟩
  · obtain ⟨h2, h3⟩ := h₁ s hs
    refine ⟨⟨h3, (hc _ h2).1⟩, ?_⟩
    have := (hc _ h2).2
    rw [card_insert_of_notMem h3] at this
    omega

/-- The boundary of `c₀ + v * c₁`. -/
theorem bd_add_cone (c₀ c₁ : Finset α →₀ R) :
    bd R (c₀ + cone R v c₁) = (bd R c₀ + c₁) + cone R v (-bd R c₁) := by
  rw [map_add, bd_cone_eq, map_neg]
  abel

/-! ### The exact sequence -/

variable {R} in
/-- A complex without faces with `n` vertices has no reduced homology in degree `n - 1`. -/
theorem acyc_of_card_ne {n : ℕ} (h : ∀ s ∈ S, #s ≠ n) : Acyc R S n := by
  intro z hz _
  refine ⟨0, supp_zero R _ _, ?_⟩
  ext s
  rw [map_zero]
  by_contra hs
  obtain ⟨h1, h2⟩ := (supp_iff R).1 hz s (Ne.symm hs)
  exact h s h1 h2

/-- Every cycle of `A` with `n` vertices that bounds in `B` bounds in `A`. For complexes `A ⊆ B`
this says that the inclusion is injective on `H̃ₙ₋₁`. -/
def BoundsIn (A B : Set (Finset α)) (n : ℕ) : Prop :=
  ∀ z, supp R A n z → bd R z = 0 → (∃ y, supp R B (n + 1) y ∧ bd R y = z) →
    ∃ y, supp R A (n + 1) y ∧ bd R y = z

variable {R}

theorem Acyc.boundsIn {A : Set (Finset α)} {n : ℕ} (h : Acyc R A n) (B : Set (Finset α)) :
    BoundsIn R A B n := fun z hz hb _ => h z hz hb

theorem BoundsIn.acyc {A B : Set (Finset α)} {n : ℕ} (h : BoundsIn R A B n) (hAB : A ⊆ B)
    (hB : Acyc R B n) : Acyc R A n := fun z hz hb => h z hz hb (hB z (supp_mono R hAB hz) hb)

theorem BoundsIn.mono_right {A B B' : Set (Finset α)} {n : ℕ} (h : BoundsIn R A B' n)
    (hB : B ⊆ B') : BoundsIn R A B n :=
  fun z hz hb ⟨y, hy, hyz⟩ => h z hz hb ⟨y, supp_mono R hB hy, hyz⟩

/-- Two injective maps `A → B → C` compose to an injective map. -/
theorem BoundsIn.trans {A B C : Set (Finset α)} {n : ℕ} (h : BoundsIn R A B n)
    (h' : BoundsIn R B C n) (hAB : A ⊆ B) : BoundsIn R A C n :=
  fun z hz hb hy => h z hz hb (h' z (supp_mono R hAB hz) hb hy)

/-- If the deletion of `v` has no reduced homology in degree `n`, and the link of `v` injects into
the deletion in degree `n - 1`, then `S` has no reduced homology in degree `n`. -/
theorem acyc_of_boundsIn (hS : IsLowerSet S) {n : ℕ} (hdel : Acyc R (vertexDeletion S v) (n + 1))
    (hlk : BoundsIn R (vertexLink S v) (vertexDeletion S v) n) : Acyc R S (n + 1) := by
  intro z hz hbz
  obtain ⟨z₀, z₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp R hz v
  have hD : ∀ s ∈ vertexDeletion S v, ∀ t ⊆ s, t ∈ vertexDeletion S v := fun s hs t ht =>
    isLowerSet_vertexDeletion hS ht hs
  rw [bd_add_cone] at hbz
  obtain ⟨h2, h3⟩ := eq_zero_of_add_cone_eq_zero R
    (Avoids.add R (avoids_bd R (avoids_of_supp_vertexDeletion R h₀))
      (avoids_of_supp_vertexLink R h₁))
    (Avoids.neg R (avoids_bd R (avoids_of_supp_vertexLink R h₁))) hbz
  obtain ⟨w, hw, hwz⟩ := hlk z₁ h₁ (neg_eq_zero.1 h3) ⟨-z₀, supp_neg R h₀, by
    rw [map_neg, neg_eq_iff_add_eq_zero, h2]⟩
  have hw' := supp_mono R (vertexLink_subset_vertexDeletion hS) hw
  obtain ⟨y, hy, hyz⟩ := hdel (z₀ + w) (supp_add R h₀ hw') (by rw [map_add, hwz, h2])
  refine ⟨y - cone R v w, supp_sub R (supp_mono R vertexDeletion_subset hy)
    (supp_cone_of_vertexLink R hw), ?_⟩
  rw [map_sub, hyz, bd_cone_eq, hwz]
  abel

/-- If `S` has no reduced homology in degree `n`, then the link of `v` injects into the deletion of
`v` in degree `n - 1`. -/
theorem boundsIn_of_acyc {n : ℕ} (h : Acyc R S (n + 1)) :
    BoundsIn R (vertexLink S v) (vertexDeletion S v) n := by
  rintro z hz hbz ⟨w, hw, hwz⟩
  obtain ⟨y, hy, hyz⟩ := h (w - cone R v z)
    (supp_sub R (supp_mono R vertexDeletion_subset hw) (supp_cone_of_vertexLink R hz))
    (by rw [map_sub, bd_cone_eq, hbz, map_zero, sub_zero, hwz, sub_self])
  obtain ⟨y₀, y₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp R hy v
  refine ⟨y₁, h₁, ?_⟩
  rw [bd_add_cone] at hyz
  have a₁ := avoids_of_supp_vertexLink R h₁
  have h2 := (eq_zero_of_add_cone_eq_zero R (v := v) (c₀ := bd R y₀ + y₁ - w)
    (c₁ := z - bd R y₁)
    (Avoids.sub R (Avoids.add R (avoids_bd R (avoids_of_supp_vertexDeletion R h₀)) a₁)
      (avoids_of_supp_vertexDeletion R hw))
    (Avoids.sub R (avoids_of_supp_vertexLink R hz) (avoids_bd R a₁)) (by
      rw [map_sub, ← sub_eq_zero.2 hyz, map_neg]
      abel)).2
  exact (sub_eq_zero.1 h2).symm

/-- **The link of a vertex**: if `S` has no reduced homology in degree `n` and the deletion of `v`
has none in degree `n - 1`, then the link of `v` has none in degree `n - 1`. -/
theorem acyc_vertexLink (hS : IsLowerSet S) {n : ℕ} (h : Acyc R S (n + 1))
    (hdel : Acyc R (vertexDeletion S v) n) : Acyc R (vertexLink S v) n :=
  (boundsIn_of_acyc h).acyc (vertexLink_subset_vertexDeletion hS) hdel

/-- **The deletion of a vertex**: if `S` and the link of `v` have no reduced homology in degree
`n - 1`, then the deletion of `v` has none. -/
theorem acyc_vertexDeletion (hS : IsLowerSet S) {n : ℕ} (h : Acyc R S n)
    (hlk : Acyc R (vertexLink S v) n) : Acyc R (vertexDeletion S v) n := by
  intro z hz hbz
  obtain ⟨y, hy, hyz⟩ := h z (supp_mono R vertexDeletion_subset hz) hbz
  obtain ⟨y₀, y₁, rfl, h₀, h₁⟩ := exists_add_cone_of_supp R hy v
  rw [bd_add_cone] at hyz
  have a₁ := avoids_of_supp_vertexLink R h₁
  obtain ⟨h2, h3⟩ := eq_zero_of_add_cone_eq_zero R (v := v) (c₀ := bd R y₀ + y₁ - z)
    (c₁ := -bd R y₁)
    (Avoids.sub R (Avoids.add R (avoids_bd R (avoids_of_supp_vertexDeletion R h₀)) a₁)
      (avoids_of_supp_vertexDeletion R hz))
    (Avoids.neg R (avoids_bd R a₁)) (by
      rw [← sub_eq_zero.2 hyz]
      abel)
  obtain ⟨u, hu, huy⟩ := hlk y₁ h₁ (neg_eq_zero.1 h3)
  exact ⟨y₀ + u, supp_add R h₀ (supp_mono R (vertexLink_subset_vertexDeletion hS) hu), by
    rw [map_add, huy, sub_eq_zero.1 h2]⟩

end TopComb.Leray
