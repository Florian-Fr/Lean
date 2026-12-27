module

public import TopComb.CohenMacaulay.Homology
public import TopComb.Leray.AlexanderDual
public import TopComb.Leray.JoinNumber
public import TopComb.Leray.NonContainment

/-!
# Homology of joins and of their Alexander duals

Let `X` and `Y` be complexes on disjoint sets of vertices, and let `K` be a field. By the Künneth
formula the homology of the join `X * Y` in one degree vanishes if and only if in every pair of
degrees with the corresponding sum the homology of `X` or of `Y` vanishes. This file proves this
statement for the set-indexed chains, and it translates it with Alexander duality to the complex `Z`
of the sets `u` such that the part of `u` in the first vertex set is in `X` or the part in the
second vertex set is in `Y`.

* `TopComb.BoundedIndependence.acyc_blockJoin_iff`: the vanishing for joins on two blocks of
  vertices;
* `TopComb.BoundedIndependence.acyc_iff_of_forall_mem_iff_union`: the same for disjoint sets of
  vertices;
* `TopComb.BoundedIndependence.acyc_induced_iff_of_mem_iff_or`: the vanishing for the complex `Z`;
* `TopComb.BoundedIndependence.lerayNumber_eq_of_mem_iff_or`: **`L(Z) = L(X) + L(Y) + 1`**.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 7.3.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.Leray TopComb.SetChain

namespace TopComb.BoundedIndependence

variable {V : Type*} [LinearOrder V] (K : Type*) [Field K]

/-! ### Joins on two blocks -/

/-- Over a field there is a linear map `h` that raises the number of vertices by one, preserves the
chains of the complex `S`, and satisfies `∂h + h∂ = 1` on the faces with `n` vertices for all `n`
such that the cycles with `n` vertices bound. -/
theorem exists_contraction_of_acyc {S : Set (Finset V)} (hS : IsLowerSet S) :
    ∃ g : (Finset V →₀ K) →ₗ[K] (Finset V →₀ K),
      (∀ s ∈ S, supp K S (#s + 1) (g (single s 1))) ∧
      ∀ s ∈ S, Acyc K S #s → bd K (g (single s 1)) + g (bdFace K s) = single s 1 := by
  obtain ⟨g, hg, hbg⟩ := exists_section K S
  have hS' := isLowerSet_iff_forall_subset.1 hS
  have hsupp : ∀ n c, supp K Set.univ n c → supp K S (n + 1) (g c) := by
    intro n c hc
    exact supp_map K (fun s _ hs => hs ▸ hg s) hc
  -- the chain `s - g (∂ s)` is a cycle
  have hc : ∀ s ∈ S, supp K S #s (single s 1 - g (bd K (single s 1))) ∧
      bd K (single s 1 - g (bd K (single s 1))) = 0 := by
    intro s hs
    have h1 : supp K S #s (single s (1 : K)) := Finsupp.single_mem_supported K _ ⟨hs, rfl⟩
    cases hn : #s with
    | zero =>
      have h2 : bd K (single s (1 : K)) = 0 := by
        rw [card_eq_zero.1 hn, bd_single_one]
        simp [bdFace]
      rw [h2, map_zero, sub_zero]
      exact ⟨hn ▸ h1, h2⟩
    | succ n =>
      rw [hn] at h1
      exact ⟨supp_sub K h1 (hsupp n _ (supp_mono K (Set.subset_univ S) (supp_bd K hS' h1))),
        by rw [map_sub, hbg n _ h1, sub_self]⟩
  refine ⟨g ∘ₗ (LinearMap.id - g ∘ₗ bd K), fun s hs => ?_, fun s hs hA => ?_⟩
  · exact hsupp _ _ (supp_mono K (Set.subset_univ S) (hc s hs).1)
  · obtain ⟨y, hy, hys⟩ := hA _ (hc s hs).1 (hc s hs).2
    have h4 : bd K (g (single s 1 - g (bd K (single s 1)))) =
        single s 1 - g (bd K (single s 1)) := by
      rw [← hys]; exact hbg _ y hy
    rw [← bd_single_one]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, bd_bd, map_zero,
      sub_zero, h4]
    abel

variable {K}

/-- **Vanishing for joins.** Let `X` be a complex with vertices in `A` and `Y` a complex with
vertices in the complement of `A`, where the elements of `A` come first. Over a field, if for all
`m + n = N` the cycles of `X` with `m` vertices or the cycles of `Y` with `n` vertices bound, then
the cycles of the join with `N` vertices bound. -/
theorem acyc_blockJoin_of_forall {X Y : Set (Finset V)} (hX : IsLowerSet X) (hY : IsLowerSet Y)
    {A : Set V} (hA : ∀ a ∈ A, ∀ b ∉ A, a < b) (hXA : ∀ s ∈ X, (s : Set V) ⊆ A)
    (hYA : ∀ t ∈ Y, (t : Set V) ⊆ Aᶜ) {N : ℕ}
    (hN : ∀ m n, m + n = N → Acyc K X m ∨ Acyc K Y n) : Acyc K (blockJoin X Y) N := by
  classical
  obtain ⟨h, hsh, hh⟩ := exists_contraction_of_acyc K hX
  obtain ⟨g, hsg, hg⟩ := exists_contraction_of_acyc K hY
  let P : (Finset V →₀ K) →ₗ[K] (Finset V →₀ K) := LinearMap.id - (bd K ∘ₗ h + h ∘ₗ bd K)
  let H := joinMap K A h LinearMap.id
  let G := joinMap K A (signMap K) g
  let Q := joinMap K A P LinearMap.id
  -- chains of `X` are supported on `A`, chains of `Y` on the complement
  have sX : ∀ {n x}, supp K X n x → ∀ s, x s ≠ 0 → (s : Set V) ⊆ A :=
    fun hx s hs => hXA s ((supp_iff K).1 hx s hs).1
  have sY : ∀ {n x}, supp K Y n x → ∀ s, x s ≠ 0 → (s : Set V) ⊆ Aᶜ :=
    fun hx s hs => hYA s ((supp_iff K).1 hx s hs).1
  have sbd : ∀ {S : Set (Finset V)} {n : ℕ} {x : Finset V →₀ K}, IsLowerSet S → supp K S n x →
      supp K S (n - 1) (bd K x) := by
    intro S n x hS hx
    cases n with
    | zero =>
      have h : bd K x = 0 := eq_of_supp K hx (bd K) 0 fun s _ hs => by
        obtain rfl := card_eq_zero.1 hs
        simp [bd_single_one, bdFace]
      rw [h]
      exact supp_zero K S _
    | succ n => exact supp_bd K (isLowerSet_iff_forall_subset.1 hS) hx
  have hbj : ∀ {m n x y}, supp K X m x → supp K Y n y →
      bd K (bjoin K x y) = bjoin K (bd K x) y + (-1 : K) ^ m • bjoin K x (bd K y) :=
    fun hx hy => bd_bjoin K (fun s hs => ((supp_iff K).1 hx s hs).2)
      fun s t hs ht a ha b hb => hA a (sX hx s hs ha) b (sY hy t ht hb)
  have hmap : ∀ {m n x y} (T T' : (Finset V →₀ K) →ₗ[K] (Finset V →₀ K)), supp K X m x →
      supp K Y n y → joinMap K A T T' (bjoin K x y) = bjoin K (T x) (T' y) :=
    fun T T' hx hy => joinMap_bjoin T T' (sX hx) (sY hy)
  -- the first homotopy
  have e1 : ∀ {m n x y}, supp K X m x → supp K X (m + 1) (h x) → supp K Y n y →
      bd K (H (bjoin K x y)) + H (bd K (bjoin K x y)) = bjoin K x y - bjoin K (P x) y := by
    intro m n x y hx hhx hy
    rw [hmap _ _ hx hy, hbj hx hy, map_add, map_smul, hmap _ _ (sbd hX hx) hy,
      hmap _ _ hx (sbd hY hy), LinearMap.id_apply, hbj hhx hy]
    simp only [LinearMap.id_apply, P, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, map_sub, map_add, pow_succ, mul_neg, mul_one, neg_smul]
    abel
  -- the second homotopy
  have e2 : ∀ {m n x y}, supp K X m x → supp K Y n y → supp K Y (n + 1) (g y) →
      bd K (G (bjoin K x y)) + G (bd K (bjoin K x y)) =
        bjoin K x (bd K (g y) + g (bd K y)) := by
    intro m n x y hx hy hgy
    have q4 : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by rw [← mul_pow]; simp
    rw [hmap _ _ hx hy, hbj hx hy, map_add, map_smul, hmap _ _ (sbd hX hx) hy,
      hmap _ _ hx (sbd hY hy), signMap_eq hx, signMap_bd hX hx, map_smul,
      LinearMap.smul_apply, map_smul, hbj hx hgy]
    simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_add, smul_smul,
      q4, one_smul, map_add]
    abel
  -- the faces of the join
  have hface : ∀ u ∈ blockJoin X Y, #u = N → ∃ s ∈ X, ∃ t ∈ Y, #s + #t = N ∧
      single u (1 : K) = bjoin K (single s 1) (single t 1) := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ hu
    refine ⟨s, hs, t, ht, ?_, by rw [bjoin_single_single, one_mul]⟩
    rw [← hu, card_union_of_disjoint]
    exact disjoint_left.2 fun a ha ha' => hYA t ht ha' (hXA s hs ha)
  have s1 : ∀ {S : Set (Finset V)} {s}, s ∈ S → supp K S #s (single s (1 : K)) :=
    fun hs => Finsupp.single_mem_supported K _ ⟨hs, rfl⟩
  have sP : ∀ s ∈ X, supp K X #s (P (single s 1)) := by
    intro s hs
    refine supp_sub K (s1 hs) (supp_add K ?_ ?_)
    · exact supp_bd K (isLowerSet_iff_forall_subset.1 hX) (hsh s hs)
    · rcases Nat.eq_zero_or_pos #s with h0 | h0
      · obtain rfl := card_eq_zero.1 h0
        simpa [bd_single_one, bdFace] using supp_zero K X 0
      · have h2 := supp_map K (f := h) (T := X) (m := #s - 1 + 1)
          (fun t ht hts => hts ▸ hsh t ht) (sbd hX (s1 hs))
        rwa [Nat.sub_add_cancel h0] at h2
  intro z hz hbz
  have k1 : bd K (H z) + H (bd K z) = z - Q z :=
    eq_of_supp K hz (bd K ∘ₗ H + H ∘ₗ bd K) (LinearMap.id - Q) fun u hu hN' => by
      obtain ⟨s, hs, t, ht, -, h0⟩ := hface u hu hN'
      have := e1 (s1 hs) (hsh s hs) (s1 (S := Y) ht)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [h0, this, hmap _ _ (s1 hs) (s1 (S := Y) ht), LinearMap.id_apply]
  have k2 : bd K (G (Q z)) + G (bd K (Q z)) = Q z :=
    eq_of_supp K hz (bd K ∘ₗ G ∘ₗ Q + G ∘ₗ bd K ∘ₗ Q) Q fun u hu hN' => by
      obtain ⟨s, hs, t, ht, hst, h0⟩ := hface u hu hN'
      simp only [LinearMap.add_apply, LinearMap.comp_apply]
      rw [h0, hmap _ _ (s1 hs) (s1 (S := Y) ht), LinearMap.id_apply,
        e2 (sP s hs) (s1 ht) (hsg t ht)]
      rcases hN #s #t hst with hds | hdt
      · have : P (single s 1) = 0 := by
          simp only [P, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
            LinearMap.comp_apply]
          rw [bd_single_one, hh s hs hds, sub_self]
        rw [this, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
      · rw [bd_single_one, hg t ht hdt]
  rw [hbz, map_zero, add_zero] at k1
  have k3 : bd K (Q z) = 0 := by
    have : Q z = z - bd K (H z) := by rw [k1]; abel
    rw [this, map_sub, hbz, bd_bd, sub_zero]
  rw [k3, map_zero, add_zero] at k2
  refine ⟨H z + G (Q z), supp_add K ?_ ?_, by rw [map_add, k1, k2]; abel⟩
  · refine supp_map K (fun u hu hN' => ?_) hz
    obtain ⟨s, hs, t, ht, hst, h0⟩ := hface u hu hN'
    rw [h0, hmap _ _ (s1 hs) (s1 (S := Y) ht), LinearMap.id_apply]
    have := supp_bjoin hXA hYA (hsh s hs) (s1 ht)
    rwa [show #s + 1 + #t = N + 1 by omega] at this
  · refine supp_map K (f := G ∘ₗ Q) (fun u hu hN' => ?_) hz
    obtain ⟨s, hs, t, ht, hst, h0⟩ := hface u hu hN'
    rw [LinearMap.comp_apply, h0, hmap _ _ (s1 hs) (s1 (S := Y) ht), LinearMap.id_apply,
      hmap _ _ (sP s hs) (s1 (S := Y) ht), signMap_eq (sP s hs)]
    have := supp_bjoin hXA hYA (Submodule.smul_mem _ ((-1 : K) ^ #s) (sP s hs)) (hsg t ht)
    rwa [show #s + (#t + 1) = N + 1 by omega] at this

/-- **The Künneth formula for the vanishing of the homology of a join** on two blocks of
vertices. -/
theorem acyc_blockJoin_iff {X Y : Set (Finset V)} (hX : IsLowerSet X) (hY : IsLowerSet Y)
    {A : Set V} (hA : ∀ a ∈ A, ∀ b ∉ A, a < b) (hXA : ∀ s ∈ X, (s : Set V) ⊆ A)
    (hYA : ∀ t ∈ Y, (t : Set V) ⊆ Aᶜ) {N : ℕ} :
    Acyc K (blockJoin X Y) N ↔ ∀ m n, m + n = N → Acyc K X m ∨ Acyc K Y n :=
  ⟨fun h _ _ hmn => acyc_or_acyc_of_acyc_blockJoin hA hXA hYA (hmn ▸ h),
    acyc_blockJoin_of_forall hX hY hA hXA hYA⟩

/-! ### Joins on disjoint sets of vertices -/

omit [LinearOrder V] in
/-- The vanishing of the homology does not depend on the linear order of the vertices. -/
theorem acyc_congr_order (R : Type*) [CommRing R] (o o' : LinearOrder V) {S : Set (Finset V)}
    {n : ℕ} : @Acyc R _ V o S n ↔ @Acyc R _ V o' S n := by
  have key : ∀ (d : DecidableEq V) (s : Finset V), @Finset.image V V d id s = s := fun d s => by
    ext x
    simp
  refine @acyc_iff_of_image V V o' o R _ id Function.injective_id S S (fun t => ?_) n
  exact ⟨fun ht => ⟨t, ht, key _ t⟩, fun ⟨s, hs, hst⟩ => (hst ▸ (key _ s).symm ▸ hs : t ∈ S)⟩

omit [LinearOrder V] in
/-- For every set of vertices there is a linear order in which its elements come first. -/
theorem exists_linearOrder_lt (W : Set V) : ∃ _o : LinearOrder V, ∀ a ∈ W, ∀ b ∉ W, a < b := by
  classical
  have o : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let f : V → Bool ×ₗ V := fun x => toLex (decide (x ∉ W), x)
  refine ⟨LinearOrder.lift' f fun x y h => congrArg (fun z => (ofLex z).2) h,
    fun a ha b hb => ?_⟩
  change f a < f b
  refine (Prod.Lex.toLex_lt_toLex).2 (.inl ?_)
  simp [ha, hb]

omit [LinearOrder V] in
/-- The Künneth formula for a linear order in which the elements of `W₁` come first. -/
theorem acyc_iff_of_lt [LinearOrder V] {X Y Z : Set (Finset V)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) {W₁ W₂ : Finset V} (hW : Disjoint W₁ W₂) (hXW : ∀ s ∈ X, s ⊆ W₁)
    (hYW : ∀ t ∈ Y, t ⊆ W₂) (hZ : ∀ u, u ∈ Z ↔ ∃ s ∈ X, ∃ t ∈ Y, ∀ x, x ∈ u ↔ x ∈ s ∨ x ∈ t)
    (hlt : ∀ a ∈ (W₁ : Set V), ∀ b ∉ (W₁ : Set V), a < b) {N : ℕ} :
    Acyc K Z N ↔ ∀ m n, m + n = N → Acyc K X m ∨ Acyc K Y n := by
  have hZ' : Z = blockJoin X Y := by
    ext u
    refine (hZ u).trans (exists_congr fun s => and_congr_right fun _ => exists_congr fun t =>
      and_congr_right fun _ => ?_)
    simp only [Finset.ext_iff, mem_union]
  rw [hZ']
  exact acyc_blockJoin_iff hX hY hlt (fun s hs => coe_subset.2 (hXW s hs))
    fun t ht x hx hx' => disjoint_left.1 hW hx' (hYW t ht hx)

/-- **The Künneth formula for the vanishing of the homology of a join** on disjoint sets of
vertices. The faces of `Z` are the unions of a face of `X` and a face of `Y`. -/
theorem acyc_iff_of_forall_mem_iff_union {X Y Z : Set (Finset V)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) {W₁ W₂ : Finset V} (hW : Disjoint W₁ W₂) (hXW : ∀ s ∈ X, s ⊆ W₁)
    (hYW : ∀ t ∈ Y, t ⊆ W₂) (hZ : ∀ u, u ∈ Z ↔ ∃ s ∈ X, ∃ t ∈ Y, ∀ x, x ∈ u ↔ x ∈ s ∨ x ∈ t)
    {N : ℕ} : Acyc K Z N ↔ ∀ m n, m + n = N → Acyc K X m ∨ Acyc K Y n := by
  obtain ⟨o', hlt⟩ := exists_linearOrder_lt (W₁ : Set V)
  rw [acyc_congr_order K _ o']
  refine (@acyc_iff_of_lt V K _ o' X Y Z hX hY W₁ W₂ hW hXW hYW hZ hlt N).trans ?_
  exact forall_congr' fun m => forall_congr' fun n => imp_congr_right fun _ =>
    or_congr (acyc_congr_order K _ _) (acyc_congr_order K _ _)

/-! ### The dual form -/

variable [Fintype V]

/-- The cycles with at least `|W|` vertices of a complex on a nonempty set `W` bound. -/
theorem acyc_of_card_le {R : Type*} [CommRing R] {S : Set (Finset V)} (hS : IsLowerSet S)
    {W : Finset V} (hW : W.Nonempty) (hSW : ∀ s ∈ S, s ⊆ W) {n : ℕ} (hn : #W ≤ n) :
    Acyc R S n := by
  by_cases h : W ∈ S
  · rw [show S = {s | s ⊆ W} from Set.ext fun s => ⟨hSW s, fun hs => hS hs h⟩]
    obtain ⟨v, hv⟩ := hW
    exact acyc_of_cone R (S := {s | s ⊆ W}) (v := v) (fun s hs => insert_subset hv hs) n
  · refine acyc_of_card_ne fun s hs hsn => h ?_
    rwa [← eq_of_subset_of_card_le (hSW s hs) (by omega)]

/-- **The Künneth formula in the dual form.** Let `W₁` and `W₂` be disjoint nonempty sets of
vertices, and let `Z` be a complex such that `u ⊆ W₁ ∪ W₂` is in `Z` if and only if `u ∩ W₁ ∈ X` or
`u ∩ W₂ ∈ Y`. Then the cycles of `Z[W₁ ∪ W₂]` with `N` vertices bound if and only if for all
`a + b + 1 = N` the cycles of `X[W₁]` with `a` vertices or the cycles of `Y[W₂]` with `b` vertices
bound. -/
theorem acyc_induced_iff_of_mem_iff_or {X Y Z : Set (Finset V)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) (hZl : IsLowerSet Z) {W₁ W₂ : Finset V} (hW : Disjoint W₁ W₂)
    (hW₁ : W₁.Nonempty) (hW₂ : W₂.Nonempty)
    (hZ : ∀ u ⊆ W₁ ∪ W₂, u ∈ Z ↔ u ∩ W₁ ∈ X ∨ u ∩ W₂ ∈ Y) {N : ℕ} :
    Acyc K (induced Z (W₁ ∪ W₂)) N ↔
      ∀ a b, a + b + 1 = N → Acyc K (induced X W₁) a ∨ Acyc K (induced Y W₂) b := by
  have hsub : ∀ {S : Set (Finset V)} {W : Finset V}, ∀ s ∈ induced S W, s ⊆ W := fun s hs => hs.2
  have hcard : #(W₁ ∪ W₂) = #W₁ + #W₂ := card_union_of_disjoint hW
  have hX' := isLowerSet_induced hX W₁
  have hY' := isLowerSet_induced hY W₂
  have h1 := hW₁.card_pos
  have h2 := hW₂.card_pos
  rcases le_or_gt #(W₁ ∪ W₂) N with hN | hN
  · refine iff_of_true (acyc_of_card_le (isLowerSet_induced hZl _) (hW₁.mono subset_union_left)
      hsub hN) fun a b hab => ?_
    rcases le_or_gt #W₁ a with ha | ha
    · exact .inl (acyc_of_card_le hX' hW₁ hsub ha)
    · exact .inr (acyc_of_card_le hY' hW₂ hsub (by omega))
  obtain ⟨M, hM⟩ : ∃ M, M + N + 1 = #(W₁ ∪ W₂) := ⟨#(W₁ ∪ W₂) - N - 1, by omega⟩
  -- the dual of `Z` is the join of the duals of `X` and `Y`
  rw [← acyc_dualOn_iff K hsub hM, acyc_iff_of_forall_mem_iff_union (isLowerSet_dualOn W₁ hX')
    (isLowerSet_dualOn W₂ hY') hW (fun s hs => hs.1) (fun s hs => hs.1) fun u => ?_]
  · constructor
    · intro h a b hab
      rcases le_or_gt #W₁ a with ha | ha
      · exact .inl (acyc_of_card_le hX' hW₁ hsub ha)
      rcases le_or_gt #W₂ b with hb | hb
      · exact .inr (acyc_of_card_le hY' hW₂ hsub hb)
      exact (h (#W₁ - a - 1) (#W₂ - b - 1) (by omega)).imp
        (acyc_dualOn_iff K hsub (by omega)).1 (acyc_dualOn_iff K hsub (by omega)).1
    · intro h m n hmn
      rcases le_or_gt #W₁ m with hm | hm
      · exact .inl (acyc_of_card_le (isLowerSet_dualOn W₁ hX') hW₁ (fun s hs => hs.1) hm)
      rcases le_or_gt #W₂ n with hn | hn
      · exact .inr (acyc_of_card_le (isLowerSet_dualOn W₂ hY') hW₂ (fun s hs => hs.1) hn)
      exact (h (#W₁ - m - 1) (#W₂ - n - 1) (by omega)).imp
        (acyc_dualOn_iff K hsub (by omega)).2 (acyc_dualOn_iff K hsub (by omega)).2
  · have key : ∀ s ⊆ W₁, ∀ t ⊆ W₂, (W₁ ∪ W₂) \ (s ∪ t) ∉ Z ↔ W₁ \ s ∉ X ∧ W₂ \ t ∉ Y := by
      intro s hs t ht
      have e1 : (W₁ ∪ W₂) \ (s ∪ t) ∩ W₁ = W₁ \ s := by
        ext x
        have h3 : x ∈ W₁ → x ∉ t := fun hx hxt => disjoint_left.1 hW hx (ht hxt)
        simp only [mem_inter, mem_sdiff, mem_union]
        tauto
      have e2 : (W₁ ∪ W₂) \ (s ∪ t) ∩ W₂ = W₂ \ t := by
        ext x
        have h3 : x ∈ W₂ → x ∉ s := fun hx hxs => disjoint_left.1 hW (hs hxs) hx
        simp only [mem_inter, mem_sdiff, mem_union]
        tauto
      rw [hZ _ sdiff_subset, e1, e2, not_or]
    constructor
    · rintro ⟨hu, hu'⟩
      have hu2 : u = u ∩ W₁ ∪ u ∩ W₂ := by
        rw [← inter_union_distrib_left, inter_eq_left.2 hu]
      have h3 : (W₁ ∪ W₂) \ u ∉ Z := fun h => hu' ⟨h, sdiff_subset⟩
      rw [hu2, key _ inter_subset_right _ inter_subset_right] at h3
      exact ⟨u ∩ W₁, ⟨inter_subset_right, fun h => h3.1 h.1⟩, u ∩ W₂,
        ⟨inter_subset_right, fun h => h3.2 h.1⟩, fun x => by rw [← mem_union, ← hu2]⟩
    · rintro ⟨s, ⟨hs, hs'⟩, t, ⟨ht, ht'⟩, hst⟩
      obtain rfl : u = s ∪ t := ext fun x => (hst x).trans mem_union.symm
      exact ⟨union_subset_union hs ht, fun h => (key s hs t ht).2
        ⟨fun h => hs' ⟨h, sdiff_subset⟩, fun h => ht' ⟨h, sdiff_subset⟩⟩ h.1⟩

omit [Fintype V] in
/-- A complex on `W` that contains the empty face and not `W` has an induced subcomplex on a
nonempty set `W' ⊆ W` with a cycle that has at least `d` vertices and does not bound, for every `d`
that is at most the Leray number. -/
theorem exists_nonempty_not_acyc_of_le_lerayNumber {X : Set (Finset V)} (h0 : ∅ ∈ X)
    {W : Finset V} (hW : W ∉ X) {d : ℕ} (hd : (d : ℕ∞) ≤ lerayNumber K (induced X W)) :
    ∃ a ≥ d, ∃ W' ⊆ W, W'.Nonempty ∧ ¬ Acyc K (induced X W') a := by
  have h0' : ∅ ∈ induced X W := ⟨h0, empty_subset W⟩
  have key : ∀ (W' : Finset V) (a : ℕ), 1 ≤ a → ¬ Acyc K (induced (induced X W) W') a →
      (W ∩ W').Nonempty := by
    intro W' a ha h
    by_contra hne
    refine h (acyc_of_card_ne fun s hs hsa => ?_)
    rw [induced_induced, not_nonempty_iff_eq_empty.1 hne] at hs
    rw [subset_empty.1 hs.2, card_empty] at hsa
    omega
  by_cases hL : lerayNumber K (induced X W) = 0
  · -- some vertex of `W` is not a vertex of the complex
    have hL' : IsLeray K 0 (induced X W) := lerayNumber_le_iff.1 (by rw [hL]; rfl)
    rw [hL] at hd
    obtain ⟨x, hx, hxX⟩ : ∃ x ∈ W, {x} ∉ X := by
      by_contra! hcon
      refine hW (hL'.mem_of_forall_card_le fun s hs hsc => ⟨?_, hs⟩).1
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact h0
      · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hsc) hne.card_pos)
        exact hcon x (hs (mem_singleton_self x))
    refine ⟨0, by exact_mod_cast hd, {x}, singleton_subset_iff.2 hx, singleton_nonempty x, ?_⟩
    have h1 : induced X {x} = {∅} := by
      ext s
      rw [mem_induced, subset_singleton_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, rfl | rfl⟩
        · rfl
        · exact absurd h1 hxX
      · rintro rfl
        exact ⟨h0, .inl rfl⟩
    rw [h1]
    exact not_acyc_singleton_empty
  · obtain ⟨a, ha, W', hW'⟩ := exists_not_acyc_of_le_lerayNumber (d := max d 1) h0' (by
      exact max_le hd (Order.one_le_iff_ne_zero.2 hL))
    refine ⟨a, (le_max_left _ _).trans ha, W ∩ W', inter_subset_left,
      key W' a ((le_max_right _ _).trans ha) hW', ?_⟩
    rwa [induced_induced] at hW'

/-- **The Leray number in the dual form of the Künneth formula.** Let `V₁` and `V₂` be disjoint sets
of vertices, and let `X` and `Y` be complexes with `∅ ∈ X`, `V₁ ∉ X`, `∅ ∈ Y` and `V₂ ∉ Y`. If `Z`
is a complex such that `u ⊆ V₁ ∪ V₂` is in `Z` if and only if `u ∩ V₁ ∈ X` or `u ∩ V₂ ∈ Y`, then
`L(Z[V₁ ∪ V₂]) = L(X[V₁]) + L(Y[V₂]) + 1` over a field. -/
theorem lerayNumber_eq_of_mem_iff_or {X Y Z : Set (Finset V)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) (hZl : IsLowerSet Z) {V₁ V₂ : Finset V} (hV : Disjoint V₁ V₂)
    (hX0 : ∅ ∈ X) (hX1 : V₁ ∉ X) (hY0 : ∅ ∈ Y) (hY1 : V₂ ∉ Y)
    (hZ : ∀ u ⊆ V₁ ∪ V₂, u ∈ Z ↔ u ∩ V₁ ∈ X ∨ u ∩ V₂ ∈ Y) :
    lerayNumber K (induced Z (V₁ ∪ V₂)) =
      lerayNumber K (induced X V₁) + lerayNumber K (induced Y V₂) + 1 := by
  -- the condition for subsets of the two sets
  have hZW : ∀ W₁ ⊆ V₁, ∀ W₂ ⊆ V₂, ∀ u ⊆ W₁ ∪ W₂, u ∈ Z ↔ u ∩ W₁ ∈ X ∨ u ∩ W₂ ∈ Y := by
    intro W₁ h1 W₂ h2 u hu
    have e1 : u ∩ V₁ = u ∩ W₁ := by
      refine Subset.antisymm (fun x hx => ?_) (inter_subset_inter_left h1)
      obtain ⟨hxu, hx1⟩ := mem_inter.1 hx
      exact mem_inter.2 ⟨hxu, (mem_union.1 (hu hxu)).resolve_right fun h =>
        disjoint_left.1 hV hx1 (h2 h)⟩
    have e2 : u ∩ V₂ = u ∩ W₂ := by
      refine Subset.antisymm (fun x hx => ?_) (inter_subset_inter_left h2)
      obtain ⟨hxu, hx1⟩ := mem_inter.1 hx
      exact mem_inter.2 ⟨hxu, (mem_union.1 (hu hxu)).resolve_left fun h =>
        disjoint_left.1 hV (h1 h) hx1⟩
    rw [hZ u (hu.trans (union_subset_union h1 h2)), e1, e2]
  obtain ⟨d, hd, hdL⟩ := exists_lerayNumber_eq (lerayNumber_ne_top (R := K) (S := induced X V₁))
  obtain ⟨e, he, heL⟩ := exists_lerayNumber_eq (lerayNumber_ne_top (R := K) (S := induced Y V₂))
  rw [hd, he]
  refine le_antisymm ?_ ?_
  · rw [show (d : ℕ∞) + e + 1 = ((d + e + 1 : ℕ) : ℕ∞) by push_cast; rfl, lerayNumber_le_iff,
      isLeray_iff_acyc]
    intro W N hN
    have hWu : (V₁ ∪ V₂) ∩ W = V₁ ∩ W ∪ V₂ ∩ W := union_inter_distrib_right ..
    rw [induced_induced, hWu]
    have hZ' := hZW (V₁ ∩ W) inter_subset_left (V₂ ∩ W) inter_subset_left
    -- if `W` does not meet both sets, the complex is a simplex
    have hsimp : (∀ u ⊆ V₁ ∩ W ∪ V₂ ∩ W, u ∈ Z) →
        Acyc K (induced Z (V₁ ∩ W ∪ V₂ ∩ W)) N := by
      intro h
      rcases (V₁ ∩ W ∪ V₂ ∩ W).eq_empty_or_nonempty with h3 | h3
      · refine acyc_of_card_ne fun s hs hsN => ?_
        rw [h3] at hs
        rw [subset_empty.1 hs.2, card_empty] at hsN
        omega
      · rw [show induced Z (V₁ ∩ W ∪ V₂ ∩ W) = {s | s ⊆ V₁ ∩ W ∪ V₂ ∩ W} from
          Set.ext fun s => ⟨fun hs => hs.2, fun hs => ⟨h s hs, hs⟩⟩]
        exact acyc_subsets K h3 N
    rcases (V₁ ∩ W).eq_empty_or_nonempty with h1 | h1
    · exact hsimp fun u hu => (hZ' u hu).2 (.inl (by rwa [h1, inter_empty]))
    rcases (V₂ ∩ W).eq_empty_or_nonempty with h2 | h2
    · exact hsimp fun u hu => (hZ' u hu).2 (.inr (by rwa [h2, inter_empty]))
    refine (acyc_induced_iff_of_mem_iff_or hX hY hZl (hV.mono inter_subset_left inter_subset_left)
      h1 h2 hZ').2 fun a b hab => ?_
    rcases lt_or_ge d a with ha | ha
    · have := hdL.acyc W ha
      rw [induced_induced] at this
      exact .inl this
    · have := heL.acyc W (show e < b by omega)
      rw [induced_induced] at this
      exact .inr this
  · obtain ⟨a, ha, W₁, hW₁, hne₁, h1⟩ := exists_nonempty_not_acyc_of_le_lerayNumber hX0 hX1 hd.ge
    obtain ⟨b, hb, W₂, hW₂, hne₂, h2⟩ := exists_nonempty_not_acyc_of_le_lerayNumber hY0 hY1 he.ge
    have h3 : ¬ Acyc K (induced Z (W₁ ∪ W₂)) (a + b + 1) := fun h =>
      ((acyc_induced_iff_of_mem_iff_or hX hY hZl (hV.mono hW₁ hW₂) hne₁ hne₂
        (hZW W₁ hW₁ W₂ hW₂)).1 h a b rfl).elim h1 h2
    by_contra! hlt
    obtain ⟨D, hD, hDL⟩ := exists_lerayNumber_eq hlt.ne_top
    rw [hD] at hlt
    have hlt' : D < d + e + 1 := by exact_mod_cast hlt
    have h4 := hDL.acyc (W₁ ∪ W₂) (show D < a + b + 1 by omega)
    rw [induced_induced, inter_eq_right.2 (union_subset_union hW₁ hW₂)] at h4
    exact h3 h4

end TopComb.BoundedIndependence
