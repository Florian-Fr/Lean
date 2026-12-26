module

public import TopComb.Leray.Relabel
public import TopComb.Simplicial.Homology.BlockJoin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective

/-!
# The Leray number of a join

Over a field, the join of a `d`-Leray complex and an `e`-Leray complex is `(d + e)`-Leray. Over the
integers this does not hold, because torsion in the homology of the two complexes contributes to the
homology of the join.

* `TopComb.Leray.exists_contraction`: if the cycles of `X` with more than `d` vertices bound, there
  is a linear map `h` of the chains of `X` with `∂h + h∂ = 1` on the chains with more than `d`
  vertices;
* `TopComb.Leray.blockJoin X Y`: the join of two complexes on two blocks of a linearly ordered set
  of vertices; `TopComb.Leray.IsLeray.blockJoin`;
* `TopComb.Leray.join X Y`: the join on the disjoint union `α ⊕ₗ β` of the vertex sets;
  `TopComb.Leray.IsLeray.join`, `TopComb.Leray.lerayNumber_join_le`: **`L(X * Y) ≤ L(X) + L(Y)`**
  over a field.

If `h` and `g` are the linear maps for `X` and `Y`, then `s ⋆ t ↦ h s ⋆ t` and `s ⋆ t ↦ ± s ⋆ g t`
together show that the identity of the chains of the join is homotopic to `s ⋆ t ↦ (1 - ∂h - h∂) s ⋆
(1 - ∂g - g∂) t`, which vanishes on faces with more than `d + e` vertices.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

/-! ### Contractions in high degrees -/

section Contraction

/-- Every linear map of vector spaces has a generalized inverse. -/
theorem exists_generalizedInverse {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (f : V →ₗ[K] W) : ∃ g : W →ₗ[K] V, f ∘ₗ g ∘ₗ f = f := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := LinearMap.exists_extend r
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  have h1 : g (f x) = r ⟨f x, ⟨x, rfl⟩⟩ := LinearMap.congr_fun hg ⟨f x, ⟨x, rfl⟩⟩
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hr ⟨f x, ⟨x, rfl⟩⟩)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1]
  exact h2

variable {α : Type*} [LinearOrder α] (K : Type*) [Field K]

/-- A generalized inverse of the boundary on the chains of a complex, over a field. -/
theorem exists_section (S : Set (Finset α)) :
    ∃ g : (Finset α →₀ K) →ₗ[K] (Finset α →₀ K), (∀ s, supp K S (#s + 1) (g (single s 1))) ∧
      ∀ n c, supp K S (n + 1) c → bd K (g (bd K c)) = bd K c := by
  classical
  -- a generalized inverse on the faces with `n + 1` vertices
  have key : ∀ n, ∃ g : (Finset α →₀ K) →ₗ[K] Finsupp.supported K K (faces S (n + 1)),
      ∀ c, supp K S (n + 1) c → bd K (g (bd K c)) = bd K c := by
    intro n
    let f := (bd K).domRestrict (Finsupp.supported K K (faces S (n + 1)))
    obtain ⟨g, hg⟩ := exists_generalizedInverse (K := K)
      (V := Finsupp.supported K K (faces S (n + 1))) (W := Finset α →₀ K) f
    exact ⟨g, fun c hc => LinearMap.congr_fun hg ⟨c, hc⟩⟩
  choose g hg using key
  refine ⟨linearCombination K fun s => (g #s (single s 1)).1, fun s => ?_, fun n c hc => ?_⟩
  · rw [linearCombination_single, one_smul]
    exact (g #s (single s 1)).2
  · -- on chains with `n` vertices the map is `g n`
    have h1 : ∀ x : Finset α →₀ K, supp K Set.univ n x →
        linearCombination K (fun s => (g #s (single s 1)).1) x = (g n x).1 := by
      intro x hx
      refine eq_of_supp K hx _ ((Submodule.subtype _).comp (g n)) fun s _ hs => ?_
      rw [linearCombination_single, one_smul, hs]
      rfl
    rw [h1 _ (supp_bd K (fun _ _ _ _ => Set.mem_univ _) (supp_mono K (Set.subset_univ S) hc))]
    exact hg n c hc

/-- **Contraction in high degrees.** Over a field, let the cycles of the complex `S` with more than
`d` vertices bound. Then there is a linear map `h` that raises the number of vertices by one,
preserves the chains of `S`, and satisfies `∂h + h∂ = 1` on the faces of `S` with more than `d`
vertices. The form for low degrees, over every commutative ring, is `TopComb.exists_contraction`.
-/
theorem exists_contraction {S : Set (Finset α)} (hS : IsLowerSet S) {d : ℕ}
    (h : ∀ n, d < n → Acyc K S n) :
    ∃ g : (Finset α →₀ K) →ₗ[K] (Finset α →₀ K),
      (∀ s ∈ S, supp K S (#s + 1) (g (single s 1))) ∧
      ∀ s ∈ S, d < #s → bd K (g (single s 1)) + g (bdFace K s) = single s 1 := by
  obtain ⟨g, hg, hbg⟩ := exists_section K S
  have hS' := isLowerSet_iff_forall_subset.1 hS
  have hsupp : ∀ n c, supp K Set.univ n c → supp K S (n + 1) (g c) := by
    intro n c hc
    exact supp_map K (fun s _ hs => hs ▸ hg s) hc
  refine ⟨g ∘ₗ (LinearMap.id - g ∘ₗ bd K), fun s hs => ?_, fun s hs hds => ?_⟩
  · obtain hc | ⟨n, hn⟩ : #s = 0 ∨ ∃ n, #s = n + 1 := by
      cases h0 : #s with
      | zero => exact .inl rfl
      | succ n => exact .inr ⟨n, rfl⟩
    · obtain rfl := card_eq_zero.1 hc
      have : bdFace K (∅ : Finset α) = 0 := by simp [bdFace]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, bd_single_one, this,
        map_zero, sub_zero]
      exact hg ∅
    · refine hsupp _ _ (supp_sub K (Finsupp.single_mem_supported K _ ⟨Set.mem_univ _, rfl⟩) ?_)
      have h1 : supp K S (n + 1) (single s (1 : K)) :=
        Finsupp.single_mem_supported K _ ⟨hs, hn⟩
      rw [hn]
      exact supp_mono K (Set.subset_univ S)
        (hsupp n _ (supp_mono K (Set.subset_univ S) (supp_bd K hS' h1)))
  · obtain ⟨n, hn⟩ : ∃ n, #s = n + 1 := ⟨#s - 1, by omega⟩
    have h1 : supp K S (n + 1) (single s (1 : K)) := Finsupp.single_mem_supported K _ ⟨hs, hn⟩
    have h2 : supp K S n (bd K (single s 1)) := supp_bd K hS' h1
    have h3 : supp K S (n + 1) (g (bd K (single s 1))) :=
      hsupp n _ (supp_mono K (Set.subset_univ S) h2)
    -- the chain `s - g (∂ s)` is a cycle, and it bounds
    obtain ⟨y, hy, hys⟩ := h (n + 1) (by omega) (single s 1 - g (bd K (single s 1)))
      (supp_sub K h1 h3) (by rw [map_sub, hbg n _ h1, sub_self])
    have h4 : bd K (g (single s 1 - g (bd K (single s 1)))) =
        single s 1 - g (bd K (single s 1)) := by
      rw [← hys]; exact hbg _ y hy
    rw [← bd_single_one]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, bd_bd, map_zero,
      sub_zero, h4]
    abel

end Contraction

/-! ### Joins on two blocks -/

section BlockJoin

variable {β : Type*} [LinearOrder β]

/-- The join of two complexes on the same set of vertices: the faces are the unions `s ∪ t` of a
face of `X` and a face of `Y`. It is used when the vertices of `X` come before those of `Y`. -/
def blockJoin (X Y : Set (Finset β)) : Set (Finset β) := {u | ∃ s ∈ X, ∃ t ∈ Y, u = s ∪ t}

theorem isLowerSet_blockJoin {X Y : Set (Finset β)} (hX : IsLowerSet X) (hY : IsLowerSet Y) :
    IsLowerSet (blockJoin X Y) := by
  rintro _ u hu ⟨s, hs, t, ht, rfl⟩
  exact ⟨s ∩ u, hX inter_subset_left hs, t ∩ u, hY inter_subset_left ht, by
    rw [← union_inter_distrib_right, inter_eq_right.2 hu]⟩

theorem induced_blockJoin (X Y : Set (Finset β)) (W : Finset β) :
    induced (blockJoin X Y) W = blockJoin (induced X W) (induced Y W) := by
  ext u
  constructor
  · rintro ⟨⟨s, hs, t, ht, rfl⟩, hW⟩
    obtain ⟨h1, h2⟩ := union_subset_iff.1 hW
    exact ⟨s, ⟨hs, h1⟩, t, ⟨ht, h2⟩, rfl⟩
  · rintro ⟨s, ⟨hs, h1⟩, t, ⟨ht, h2⟩, rfl⟩
    exact ⟨⟨s, hs, t, ht, rfl⟩, union_subset h1 h2⟩

variable (K : Type*) [Field K]

/-- The operator `s ⋆ t ↦ T s ⋆ T' t` on the chains of a join on the blocks `A` and `Aᶜ`. -/
def joinMap (A : Set β) (T T' : (Finset β →₀ K) →ₗ[K] (Finset β →₀ K)) :
    (Finset β →₀ K) →ₗ[K] (Finset β →₀ K) := by
  classical
  exact linearCombination K fun u =>
    bjoin K (T (single (u.filter (· ∈ A)) 1)) (T' (single (u.filter (· ∉ A)) 1))

variable {K}

theorem joinMap_bjoin {A : Set β} (T T' : (Finset β →₀ K) →ₗ[K] (Finset β →₀ K))
    {x y : Finset β →₀ K} (hx : ∀ s, x s ≠ 0 → (s : Set β) ⊆ A)
    (hy : ∀ t, y t ≠ 0 → (t : Set β) ⊆ Aᶜ) :
    joinMap K A T T' (bjoin K x y) = bjoin K (T x) (T' y) := by
  classical
  conv_rhs => rw [← sum_single x, ← sum_single y]
  rw [bjoin_eq]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
  have hs' := hx s (mem_support_iff.1 hs)
  have ht' := hy t (mem_support_iff.1 ht)
  have h1 : (s ∪ t).filter (· ∈ A) = s := by
    rw [filter_union, filter_true_of_mem fun a ha => hs' ha,
      filter_false_of_mem (p := (· ∈ A)) fun a ha => ht' ha, union_empty]
  have h2 : (s ∪ t).filter (· ∉ A) = t := by
    rw [filter_union, filter_false_of_mem fun a ha => not_not.2 (hs' ha),
      filter_true_of_mem (p := (· ∉ A)) fun a ha => ht' ha, empty_union]
  have h3 : ∀ (s : Finset β) (a : K), single s a = a • single s 1 := fun s a => by simp
  rw [joinMap, linearCombination_single, h1, h2, h3 s (x s), h3 t (y t), map_smul, map_smul,
    map_smul, map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm]

/-- The sign operator `s ↦ (-1)^|s| s`. -/
def signMap (K : Type*) [Field K] : (Finset β →₀ K) →ₗ[K] (Finset β →₀ K) :=
  linearCombination K fun s => (-1 : K) ^ #s • single s 1

omit [LinearOrder β] in
theorem signMap_eq {S : Set (Finset β)} {n : ℕ} {c : Finset β →₀ K} (hc : supp K S n c) :
    signMap K c = (-1 : K) ^ n • c :=
  eq_of_supp K hc (signMap K) ((-1 : K) ^ n • LinearMap.id) fun s _ hs => by simp [signMap, hs]

theorem signMap_bd {S : Set (Finset β)} (hS : IsLowerSet S) {n : ℕ} {c : Finset β →₀ K}
    (hc : supp K S n c) : signMap K (bd K c) = -((-1 : K) ^ n • bd K c) := by
  cases n with
  | zero =>
    have h : bd K c = 0 := eq_of_supp K hc (bd K) 0 fun s _ hs => by
      obtain rfl := card_eq_zero.1 hs
      simp [bd_single_one, bdFace]
    rw [h, map_zero, smul_zero, neg_zero]
  | succ n =>
    rw [signMap_eq (supp_bd K (isLowerSet_iff_forall_subset.1 hS) hc), pow_succ, mul_neg, mul_one,
      neg_smul, neg_neg]

/-- The join of chains of `X` and `Y` is a chain of the join. -/
theorem supp_bjoin {X Y : Set (Finset β)} {A : Set β} (hXA : ∀ s ∈ X, (s : Set β) ⊆ A)
    (hYA : ∀ t ∈ Y, (t : Set β) ⊆ Aᶜ) {m n : ℕ} {x y : Finset β →₀ K} (hx : supp K X m x)
    (hy : supp K Y n y) : supp K (blockJoin X Y) (m + n) (bjoin K x y) := by
  rw [supp_iff] at hx hy ⊢
  intro u hu
  obtain ⟨s, t, hs, ht, rfl⟩ := exists_of_bjoin_ne_zero K hu
  refine ⟨⟨s, (hx s hs).1, t, (hy t ht).1, rfl⟩, ?_⟩
  rw [card_union_of_disjoint, (hx s hs).2, (hy t ht).2]
  exact disjoint_left.2 fun a ha ha' => hYA t (hy t ht).1 ha' (hXA s (hx s hs).1 ha)

/-- **The homology of a join in high degrees.** Over a field, let `X` and `Y` be complexes on two
blocks of vertices, the first before the second. If the cycles of `X` with more than `d` vertices
and the cycles of `Y` with more than `e` vertices bound, then the cycles of the join with more than
`d + e` vertices bound. -/
theorem acyc_blockJoin {X Y : Set (Finset β)} (hX : IsLowerSet X) (hY : IsLowerSet Y) {A : Set β}
    (hA : ∀ a ∈ A, ∀ b ∉ A, a < b) (hXA : ∀ s ∈ X, (s : Set β) ⊆ A)
    (hYA : ∀ t ∈ Y, (t : Set β) ⊆ Aᶜ) {d e : ℕ} (hd : ∀ n, d < n → Acyc K X n)
    (he : ∀ n, e < n → Acyc K Y n) {N : ℕ} (hN : d + e < N) : Acyc K (blockJoin X Y) N := by
  classical
  obtain ⟨h, hsh, hh⟩ := exists_contraction K hX hd
  obtain ⟨g, hsg, hg⟩ := exists_contraction K hY he
  let P : (Finset β →₀ K) →ₗ[K] (Finset β →₀ K) := LinearMap.id - (bd K ∘ₗ h + h ∘ₗ bd K)
  let H := joinMap K A h LinearMap.id
  let G := joinMap K A (signMap K) g
  let Q := joinMap K A P LinearMap.id
  -- chains of `X` are supported on `A`, chains of `Y` on the complement
  have sX : ∀ {n x}, supp K X n x → ∀ s, x s ≠ 0 → (s : Set β) ⊆ A :=
    fun hx s hs => hXA s ((supp_iff K).1 hx s hs).1
  have sY : ∀ {n x}, supp K Y n x → ∀ s, x s ≠ 0 → (s : Set β) ⊆ Aᶜ :=
    fun hx s hs => hYA s ((supp_iff K).1 hx s hs).1
  have sbd : ∀ {S : Set (Finset β)} {n : ℕ} {x : Finset β →₀ K}, IsLowerSet S → supp K S n x →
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
  have hmap : ∀ {m n x y} (T T' : (Finset β →₀ K) →ₗ[K] (Finset β →₀ K)), supp K X m x →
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
  have s1 : ∀ {S : Set (Finset β)} {s}, s ∈ S → supp K S #s (single s (1 : K)) :=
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
      by_cases hds : d < #s
      · have : P (single s 1) = 0 := by
          simp only [P, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
            LinearMap.comp_apply]
          rw [bd_single_one, hh s hs hds, sub_self]
        rw [this, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
      · rw [bd_single_one, hg t ht (by omega)]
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

/-- **The join of Leray complexes on two blocks of vertices.** -/
theorem IsLeray.blockJoin {X Y : Set (Finset β)} (hX : IsLowerSet X) (hY : IsLowerSet Y) {A : Set β}
    (hA : ∀ a ∈ A, ∀ b ∉ A, a < b) (hXA : ∀ s ∈ X, (s : Set β) ⊆ A)
    (hYA : ∀ t ∈ Y, (t : Set β) ⊆ Aᶜ) {d e : ℕ} (hd : IsLeray K d X) (he : IsLeray K e Y) :
    IsLeray K (d + e) (blockJoin X Y) := by
  rw [isLeray_iff_acyc]
  intro W N hN
  rw [induced_blockJoin]
  exact acyc_blockJoin (isLowerSet_induced hX W) (isLowerSet_induced hY W) hA
    (fun s hs => hXA s hs.1) (fun t ht => hYA t ht.1) (fun n hn => hd.acyc W hn)
    (fun n hn => he.acyc W hn) hN

end BlockJoin

/-! ### Joins on a disjoint union -/

section Join

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The vertices of the first complex in the vertex set of a join. -/
def inlLex (a : α) : α ⊕ₗ β := toLex (Sum.inl a)

/-- The vertices of the second complex in the vertex set of a join. -/
def inrLex (b : β) : α ⊕ₗ β := toLex (Sum.inr b)

omit [LinearOrder α] [LinearOrder β] in
theorem inlLex_injective : Function.Injective (inlLex : α → α ⊕ₗ β) :=
  toLex.injective.comp Sum.inl_injective

omit [LinearOrder α] [LinearOrder β] in
theorem inrLex_injective : Function.Injective (inrLex : β → α ⊕ₗ β) :=
  toLex.injective.comp Sum.inr_injective

omit [LinearOrder α] [LinearOrder β] in
theorem inlLex_ne_inrLex (a : α) (b : β) : inlLex a ≠ inrLex b :=
  fun h => Sum.inl_ne_inr (toLex.injective h)

/-- The **join** of the complexes `X` and `Y`: its vertex set is the disjoint union of the vertex
sets, and its faces are the unions of a face of `X` and a face of `Y`. For precomplexes, with
vertices in `α ⊕ β`, this is `PreAbstractSimplicialComplex.join`. -/
def join (X : Set (Finset α)) (Y : Set (Finset β)) : Set (Finset (α ⊕ₗ β)) :=
  {u | ∃ s ∈ X, ∃ t ∈ Y, u = s.image inlLex ∪ t.image inrLex}

theorem join_eq_blockJoin (X : Set (Finset α)) (Y : Set (Finset β)) :
    join X Y = blockJoin (Finset.image inlLex '' X) (Finset.image inrLex '' Y) := by
  ext u
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, by ext; simp⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s, hs, t, ht, by ext; simp⟩

/-- The vertices of the first complex in a set of vertices of a join. -/
def leftPart (u : Finset (α ⊕ₗ β)) : Finset α := u.preimage inlLex inlLex_injective.injOn

/-- The vertices of the second complex in a set of vertices of a join. -/
def rightPart (u : Finset (α ⊕ₗ β)) : Finset β := u.preimage inrLex inrLex_injective.injOn

omit [LinearOrder α] [LinearOrder β] in
@[simp] theorem mem_leftPart {u : Finset (α ⊕ₗ β)} {a : α} : a ∈ leftPart u ↔ inlLex a ∈ u :=
  Finset.mem_preimage

omit [LinearOrder α] [LinearOrder β] in
@[simp] theorem mem_rightPart {u : Finset (α ⊕ₗ β)} {b : β} : b ∈ rightPart u ↔ inrLex b ∈ u :=
  Finset.mem_preimage

omit [LinearOrder α] [LinearOrder β] in
theorem lexSum_cases (x : α ⊕ₗ β) : (∃ a, x = inlLex a) ∨ ∃ b, x = inrLex b := by
  rcases h : ofLex x with c | c
  · exact .inl ⟨c, by rw [inlLex, ← h, toLex_ofLex]⟩
  · exact .inr ⟨c, by rw [inrLex, ← h, toLex_ofLex]⟩

omit [LinearOrder α] [LinearOrder β] in
theorem leftPart_insert_inrLex {_ : DecidableEq (α ⊕ₗ β)} (b : β) (u : Finset (α ⊕ₗ β)) :
    leftPart (insert (inrLex b) u) = leftPart u := by
  ext a
  simp [inlLex_ne_inrLex]

omit [LinearOrder α] in
theorem rightPart_insert_inrLex {_ : DecidableEq (α ⊕ₗ β)} (b : β) (u : Finset (α ⊕ₗ β)) :
    rightPart (insert (inrLex b) u) = insert b (rightPart u) := by
  ext c
  simp [inrLex_injective.eq_iff]

omit [LinearOrder α] [LinearOrder β] in
theorem leftPart_image_inlLex {_ : DecidableEq (α ⊕ₗ β)} (s : Finset α) :
    leftPart (s.image (inlLex : α → α ⊕ₗ β)) = s := by
  ext a
  simp [inlLex_injective.eq_iff]

omit [LinearOrder α] [LinearOrder β] in
theorem rightPart_image_inlLex {_ : DecidableEq (α ⊕ₗ β)} (s : Finset α) :
    rightPart (s.image (inlLex : α → α ⊕ₗ β)) = ∅ := by
  ext a
  simp [inlLex_ne_inrLex]

/-- A set of vertices is a face of the join if its two parts are faces. -/
theorem mem_join {X : Set (Finset α)} {Y : Set (Finset β)} {u : Finset (α ⊕ₗ β)} :
    u ∈ join X Y ↔ leftPart u ∈ X ∧ rightPart u ∈ Y := by
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    have h1 : leftPart (s.image inlLex ∪ t.image inrLex) = s := by
      ext a
      simp only [mem_leftPart, mem_union, mem_image, inlLex_injective.eq_iff, exists_eq_right,
        (inlLex_ne_inrLex a _).symm, and_false, exists_false, or_false]
    have h2 : rightPart (s.image inlLex ∪ t.image inrLex) = t := by
      ext b
      simp only [mem_rightPart, mem_union, mem_image, inrLex_injective.eq_iff, exists_eq_right,
        inlLex_ne_inrLex _ b, and_false, exists_false, false_or]
    rw [h1, h2]
    exact ⟨hs, ht⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, h1, _, h2, ?_⟩
    ext x
    rcases lexSum_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp only [mem_leftPart, mem_union, mem_image, inlLex_injective.eq_iff, exists_eq_right,
        (inlLex_ne_inrLex a _).symm, and_false, exists_false, or_false]
    · simp only [mem_rightPart, mem_union, mem_image, inrLex_injective.eq_iff, exists_eq_right,
        inlLex_ne_inrLex _ b, and_false, exists_false, false_or]

theorem isLowerSet_join {X : Set (Finset α)} {Y : Set (Finset β)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) : IsLowerSet (join X Y) := by
  rw [join_eq_blockJoin]
  exact isLowerSet_blockJoin (isLowerSet_image hX _) (isLowerSet_image hY _)

variable {K : Type*} [Field K]

/-- **Joins of Leray complexes.** Over a field, the join of a `d`-Leray and an `e`-Leray complex is
`(d + e)`-Leray. -/
theorem IsLeray.join {X : Set (Finset α)} {Y : Set (Finset β)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) {d e : ℕ} (hd : IsLeray K d X) (he : IsLeray K e Y) :
    IsLeray K (d + e) (join X Y) := by
  rw [join_eq_blockJoin]
  refine IsLeray.blockJoin (A := Set.range inlLex) (isLowerSet_image hX _) (isLowerSet_image hY _)
    ?_ ?_ ?_ ((isLeray_image_iff inlLex_injective).2 hd) ((isLeray_image_iff inrLex_injective).2 he)
  · rintro _ ⟨a, rfl⟩ b hb
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := lexSum_cases b
    · exact absurd ⟨c, rfl⟩ hb
    · exact Sum.Lex.inl_lt_inr a c
  · rintro _ ⟨s, -, rfl⟩ x hx
    obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨y, rfl⟩
  · rintro _ ⟨s, -, rfl⟩ x hx ⟨a, ha⟩
    obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact inlLex_ne_inrLex a y ha

/-- **The Leray number of a join** over a field: `L(X * Y) ≤ L(X) + L(Y)`. -/
theorem lerayNumber_join_le {X : Set (Finset α)} {Y : Set (Finset β)} (hX : IsLowerSet X)
    (hY : IsLowerSet Y) : lerayNumber K (join X Y) ≤ lerayNumber K X + lerayNumber K Y := by
  by_cases h1 : lerayNumber K X = ⊤
  · rw [h1, top_add]; exact le_top
  by_cases h2 : lerayNumber K Y = ⊤
  · rw [h2, add_top]; exact le_top
  obtain ⟨d, hd, hd'⟩ := exists_lerayNumber_eq h1
  obtain ⟨e, he, he'⟩ := exists_lerayNumber_eq h2
  rw [hd, he, ← Nat.cast_add]
  exact (hd'.join hX hY he').lerayNumber_le

end Join

end TopComb.Leray
