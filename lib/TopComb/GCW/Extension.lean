module

public import TopComb.GCW.Colimit
public import TopComb.GCW.Lifting

/-!
# Extending homotopies and lifts over relative `G`-CW complexes

T. tom Dieck, *Transformation Groups*, II(2.5), in a form general enough for cellular
approximation (2.1) as well. Let `f : Y → Z` be a `G`-map and `(C, D)` a relative `G`-complex.
Given a `G`-homotopy `h` on `C × 0 ∪ D × I` with values in `Z` and a `G`-map `κ : D → Y` lifting
its end through `f`, we extend `h` to a `G`-homotopy `H` on `C × I` and `κ` to a `G`-map `K` on
`C` with `f ∘ K = H(·, 1)`, provided that for every `n`-cell `G/H_j × Dⁿ` the map
`f^{H_j} : S_n^{H_j} → Z^{H_j}` has the disk lifting property in dimension `n`
(`TopComb.HasDiskLifting`); here `S_n ⊆ Y` is an increasing sequence of invariant subsets, and
`K` maps `X_n` into `S_n`.

* `TopComb.GCellAttachment.exists_extend_lift`: one family of cells. By the adjunction between
  `G`-maps `G/H_j × Dⁿ → Z` and maps `Dⁿ → Z^{H_j}` (tom Dieck I(4.3), II(1.3)), the problem on a
  cell is the non-equivariant lifting problem `HasDiskLifting.exists_lift` for `f^{H_j}`, and the
  solutions on the cells are assembled with `GCellAttachment.exists_extend_prod`.
* `TopComb.RelGCWComplex.exists_extend_lift`: induction over the skeleta; the extensions on the
  skeleta are compatible, and their union is continuous because `C × I` carries the colimit
  topology of the `X_n × I` (`RelGCWComplex.continuousOn_prod_of_skeletonLT`).

For a `ν`-equivalence `f` and `S_n = Y` this is II(2.5); for the inclusion `Y_n ⊆ Y` of the
skeleta of a `G`-complex it is the inductive step of cellular approximation (2.1).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v w

variable {G : Type v} [Group G] {Y Z : Type*} [MulAction G Y] [MulAction G Z]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map `f^K : S ∩ Y^K → Z^K` of fixed point sets induced by a `G`-map `f`. -/
def fixedRestrict (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y) (S : Set Y)
    (K : Subgroup G) :
    C(↥(S ∩ MulAction.fixedPoints K Y), ↥(MulAction.fixedPoints K Z)) :=
  ⟨fun y ↦ ⟨f y, fun k ↦ by
    change (k : G) • f y = f y
    rw [← hfG]
    exact congrArg f (y.2.2 k)⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem coe_fixedRestrict (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (S : Set Y) (K : Subgroup G) (y : ↥(S ∩ MulAction.fixedPoints K Y)) :
    (fixedRestrict f hfG S K y : Z) = f y := rfl

namespace GCellAttachment

variable [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z]
  {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)

/-- **Extending a homotopy and a lift over one family of cells** (the step of tom Dieck
II(2.5)). Let `B` be obtained from the closed set `A` by attaching cells `G/H_j × Dⁿ`, and let
`f : Y → Z` be a `G`-map such that each `f^{H_j} : S^{H_j} → Z^{H_j}` has the disk lifting
property in dimension `n`. A `G`-homotopy `h` on `B × 0 ∪ A × I` and a `G`-map `κ : A → S` with
`f ∘ κ = h(1, ·)` extend to a `G`-homotopy `H` on `B × I` and a `G`-map `K : B → S` with
`f ∘ K = H(1, ·)`. -/
theorem exists_extend_lift (hA : IsClosed A) (f : C(Y, Z))
    (hfG : ∀ (g : G) y, f (g • y) = g • f y) {S : Set Y} (hS : ∀ (g : G), ∀ y ∈ S, g • y ∈ S)
    (hdl : ∀ j, HasDiskLifting (fixedRestrict f hfG S (c.isotropy j)) n)
    (h : I × X → Z) (hh : ContinuousOn h ({0} ×ˢ B ∪ univ ×ˢ A))
    (hhG : ∀ (g : G) t x, (t, x) ∈ ({0} ×ˢ B ∪ univ ×ˢ A : Set (I × X)) →
      h (t, g • x) = g • h (t, x))
    (κ : X → Y) (hκ : ContinuousOn κ A) (hκG : ∀ (g : G), ∀ a ∈ A, κ (g • a) = g • κ a)
    (hκS : ∀ a ∈ A, κ a ∈ S) (hfκ : ∀ a ∈ A, f (κ a) = h (1, a)) :
    ∃ H : I × X → Z, ∃ K : X → Y, ContinuousOn H (univ ×ˢ B) ∧
      (∀ (g : G) t, ∀ b ∈ B, H (t, g • b) = g • H (t, b)) ∧
      (∀ p ∈ ({0} ×ˢ B ∪ univ ×ˢ A : Set (I × X)), H p = h p) ∧
      ContinuousOn K B ∧ (∀ (g : G), ∀ b ∈ B, K (g • b) = g • K b) ∧ (∀ a ∈ A, K a = κ a) ∧
      (∀ b ∈ B, K b ∈ S) ∧ ∀ b ∈ B, f (K b) = H (1, b) := by
  -- The problems on the cells, in adjoint form.
  have hmem0 : ∀ j x, ((0 : I), c.charMap j x) ∈ ({0} ×ˢ B ∪ univ ×ˢ A : Set (I × X)) :=
    fun j x ↦ .inl ⟨rfl, c.charMap_mem j x⟩
  have hmemA : ∀ j t (x : CubeDisk.boundary n),
      (t, c.charMap j x) ∈ ({0} ×ˢ B ∪ univ ×ˢ A : Set (I × X)) :=
    fun j t x ↦ .inr ⟨mem_univ _, c.charMap_mem_base j x x.2⟩
  have hfix : ∀ j t x, (t, c.charMap j x) ∈ ({0} ×ˢ B ∪ univ ×ˢ A : Set (I × X)) →
      h (t, c.charMap j x) ∈ MulAction.fixedPoints (c.isotropy j) Z := by
    intro j t x hx k
    change (k : G) • h (t, c.charMap j x) = h (t, c.charMap j x)
    rw [← hhG _ _ _ hx, c.smul_charMap j k k.2]
  let h₀ : ∀ j, C(CubeDisk n, MulAction.fixedPoints (c.isotropy j) Z) := fun j ↦
    ⟨fun x ↦ ⟨h (0, c.charMap j x), hfix j 0 x (hmem0 j x)⟩,
      (hh.comp_continuous (continuous_const.prodMk (c.charMap j).continuous)
        fun x ↦ hmem0 j x).subtype_mk _⟩
  let hs : ∀ j, C(I × CubeDisk.boundary n, MulAction.fixedPoints (c.isotropy j) Z) := fun j ↦
    ⟨fun p ↦ ⟨h (p.1, c.charMap j p.2), hfix j p.1 p.2 (hmemA j p.1 p.2)⟩,
      (hh.comp_continuous (continuous_fst.prodMk ((c.charMap j).continuous.comp
        (continuous_subtype_val.comp continuous_snd))) fun p ↦ hmemA j p.1 p.2).subtype_mk _⟩
  let k : ∀ j, C(CubeDisk.boundary n, ↥(S ∩ MulAction.fixedPoints (c.isotropy j) Y)) :=
    fun j ↦ ⟨fun x ↦ ⟨κ (c.charMap j x), hκS _ (c.charMap_mem_base j x x.2), fun g ↦ by
      change (g : G) • κ (c.charMap j x) = κ (c.charMap j x)
      rw [← hκG _ _ (c.charMap_mem_base j x x.2), c.smul_charMap j g g.2]⟩,
      (hκ.comp_continuous ((c.charMap j).continuous.comp continuous_subtype_val)
        fun x ↦ c.charMap_mem_base j x x.2).subtype_mk _⟩
  choose Hc Kc hH0 hHs hKs hfK using fun j ↦ (hdl j).exists_lift (h₀ j) (hs j)
    (fun x ↦ rfl) (k j) fun x ↦ Subtype.ext (hfκ _ (c.charMap_mem_base j x x.2))
  -- Assemble the homotopy.
  obtain ⟨H, hHc, hHG, hHA, hHcell⟩ := c.exists_extend_prod hA (W := I) h
    (hh.mono subset_union_right) (fun g t x hx ↦ hhG g t x (.inr ⟨mem_univ _, hx⟩))
    (fun j ↦ (ContinuousMap.subtypeVal _).comp (Hc j)) (fun j g hg p ↦ (Hc j p).2 ⟨g, hg⟩)
    fun j t x hx ↦ congrArg Subtype.val (hHs j t ⟨x, hx⟩)
  -- Assemble the lift.
  obtain ⟨K', hKc, hKG, hKA, hKcell⟩ := c.exists_extend_prod hA (W := Unit) (fun p ↦ κ p.2)
    (hκ.comp continuous_snd.continuousOn fun p hp ↦ hp.2) (fun g _ x hx ↦ hκG g x hx)
    (fun j ↦ ⟨fun p ↦ (Kc j p.2 : Y), continuous_subtype_val.comp ((Kc j).continuous.comp
      continuous_snd)⟩) (fun j g hg p ↦ (Kc j p.2).2.2 ⟨g, hg⟩)
    fun j _ x hx ↦ congrArg Subtype.val (hKs j ⟨x, hx⟩)
  refine ⟨H, fun x ↦ K' ((), x), hHc, hHG, ?_,
    hKc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨mem_univ _, hx⟩,
    fun g b hb ↦ hKG g () b hb, fun a ha ↦ hKA () a ha, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rintro ⟨t, x⟩ (⟨ht, hx⟩ | ⟨-, hx⟩)
    · obtain rfl : t = 0 := ht
      by_cases hxA : x ∈ A
      · exact hHA 0 x hxA
      · obtain ⟨j, g, y, -, rfl⟩ := c.exists_eq x hx hxA
        rw [hHcell, (hhG g 0 _ (hmem0 j y))]
        exact congrArg (g • ·) (congrArg Subtype.val (hH0 j y))
    · exact hHA t x hx
  · by_cases hbA : b ∈ A
    · change K' ((), b) ∈ S
      rw [hKA () b hbA]
      exact hκS b hbA
    · obtain ⟨j, g, y, -, rfl⟩ := c.exists_eq b hb hbA
      change K' ((), g • c.charMap j y) ∈ S
      rw [hKcell]
      exact hS g _ (Kc j y).2.1
  · by_cases hbA : b ∈ A
    · change f (K' ((), b)) = H (1, b)
      rw [hKA () b hbA, hHA 1 b hbA]
      exact hfκ b hbA
    · obtain ⟨j, g, y, -, rfl⟩ := c.exists_eq b hb hbA
      change f (K' ((), g • c.charMap j y)) = H (1, g • c.charMap j y)
      rw [hKcell, hHcell, hfG]
      exact congrArg (g • ·) (congrArg Subtype.val (hfK j y))

end GCellAttachment

namespace RelGCWComplex

variable [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z] {C D : Set X}
  (K : RelGCWComplex G C D)

/-- The data of the inductive construction on the skeleton `X_{m-1}`. -/
private def ExtStage (f : C(Y, Z)) (S : ℕ → Set Y) (h : I × X → Z) (κ : X → Y) (m : ℕ)
    (p : (I × X → Z) × (X → Y)) : Prop :=
  ContinuousOn p.1 (univ ×ˢ K.skeletonLT m) ∧
    (∀ (g : G) t, ∀ x ∈ K.skeletonLT m, p.1 (t, g • x) = g • p.1 (t, x)) ∧
    (∀ q ∈ ({0} ×ˢ K.skeletonLT m ∪ univ ×ˢ D : Set (I × X)), p.1 q = h q) ∧
    ContinuousOn p.2 (K.skeletonLT m) ∧
    (∀ (g : G), ∀ x ∈ K.skeletonLT m, p.2 (g • x) = g • p.2 x) ∧ (∀ a ∈ D, p.2 a = κ a) ∧
    (∀ k < m, ∀ x ∈ K.skeletonLT (k + 1), p.2 x ∈ S k) ∧
    ∀ x ∈ K.skeletonLT m, f (p.2 x) = p.1 (1, x)

/-- **Extending a homotopy and a lift over a relative `G`-complex** (tom Dieck II(2.5), and the
inductive step of (2.1)). Let `f : Y → Z` be a `G`-map and `S_0 ⊆ S_1 ⊆ ⋯` invariant subsets of
`Y` such that for each `n`-cell `G/H_j × Dⁿ` of `(C, D)` the map `f^{H_j} : S_n^{H_j} → Z^{H_j}`
has the disk lifting property in dimension `n`. A `G`-homotopy `h` on `C × 0 ∪ D × I` and a
`G`-map `κ : D → S_0` with `f ∘ κ = h(1, ·)` extend to a `G`-homotopy `H` on `C × I` and a
`G`-map `K : C → Y` with `K(X_n) ⊆ S_n` and `f ∘ K = H(1, ·)`. -/
theorem exists_extend_lift (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    {S : ℕ → Set Y} (hSmono : Monotone S) (hS : ∀ n (g : G), ∀ y ∈ S n, g • y ∈ S n)
    (hdl : ∀ n (j : K.cell n), HasDiskLifting (fixedRestrict f hfG (S n) (K.isotropy n j)) n)
    (h : I × X → Z) (hh : ContinuousOn h ({0} ×ˢ C ∪ univ ×ˢ D))
    (hhG : ∀ (g : G) t x, (t, x) ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)) →
      h (t, g • x) = g • h (t, x))
    (κ : X → Y) (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a)
    (hκS : ∀ a ∈ D, κ a ∈ S 0) (hfκ : ∀ a ∈ D, f (κ a) = h (1, a)) :
    ∃ H : I × X → Z, ∃ L : X → Y, ContinuousOn H (univ ×ˢ C) ∧
      (∀ (g : G) t, ∀ x ∈ C, H (t, g • x) = g • H (t, x)) ∧
      (∀ p ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)), H p = h p) ∧
      ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧ (∀ a ∈ D, L a = κ a) ∧
      (∀ n, ∀ x ∈ K.skeletonLT (n + 1), L x ∈ S n) ∧ ∀ x ∈ C, f (L x) = H (1, x) := by
  classical
  have hsub : ∀ m, {0} ×ˢ K.skeletonLT m ∪ univ ×ˢ D ⊆ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)) :=
    fun m ↦ union_subset_union_left _ (prod_mono le_rfl (K.skeletonLT_subset m))
  -- The inductive step from `X_{m-1}` to `X_m`.
  have step : ∀ m (p : (I × X → Z) × (X → Y)), K.ExtStage f S h κ m p →
      ∃ p' : (I × X → Z) × (X → Y), K.ExtStage f S h κ (m + 1) p' ∧
        (∀ t, ∀ x ∈ K.skeletonLT m, p'.1 (t, x) = p.1 (t, x)) ∧
        ∀ x ∈ K.skeletonLT m, p'.2 x = p.2 x := by
    rintro m ⟨H₀, L₀⟩ ⟨hc, hG, hh₀, hLc, hLG, hLD, hLS, hfL⟩
    dsimp only at hc hG hh₀ hLc hLG hLD hLS hfL
    have hA := K.isClosed_skeletonLT m
    let h' : I × X → Z := fun q ↦ if q.2 ∈ K.skeletonLT m then H₀ q else h q
    have hh'A : ∀ t, ∀ x ∈ K.skeletonLT m, h' (t, x) = H₀ (t, x) := fun t x hx ↦ ite_eq_left hx
    have hh'0 : ∀ x ∈ K.skeletonLT (m + 1), h' (0, x) = h (0, x) := by
      intro x _
      by_cases hx : x ∈ K.skeletonLT m
      · rw [hh'A 0 x hx]
        exact hh₀ _ (.inl ⟨rfl, hx⟩)
      · exact ite_eq_right hx
    have hmem : ∀ q ∈ ({0} ×ˢ K.skeletonLT (m + 1) : Set (I × X)),
        q ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)) :=
      fun q hq ↦ .inl ⟨hq.1, K.skeletonLT_subset _ hq.2⟩
    obtain ⟨H₁, L₁, hc₁, hG₁, hh₁, hLc₁, hLG₁, hLA₁, hLS₁, hfL₁⟩ :=
      (K.cells m).exists_extend_lift hA f hfG (hS m) (hdl m) h'
        (by
          refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod
            (K.isClosed_skeletonLT (m + 1))) (isClosed_univ.prod hA)
          · refine (hh.mono fun q hq ↦ hmem q hq).congr fun q hq ↦ ?_
            obtain ⟨t, x⟩ := q
            obtain ⟨rfl, hx⟩ := hq
            exact hh'0 x hx
          · exact hc.congr fun q hq ↦ hh'A q.1 q.2 hq.2)
        (by
          rintro g t x (⟨ht, hx⟩ | ⟨-, hx⟩)
          · obtain rfl : t = 0 := ht
            rw [hh'0 _ ((K.cells m).smul_mem hx), hh'0 x hx]
            exact hhG g 0 x (hmem _ ⟨rfl, hx⟩)
          · rw [hh'A _ _ (K.smul_mem_skeletonLT g hx), hh'A _ _ hx]
            exact hG g t x hx)
        L₀ hLc (fun g x hx ↦ hLG g x hx)
        (by
          intro x hx
          rcases m with _ | k
          · rw [K.skeletonLT_zero] at hx
            rw [hLD x hx]
            exact hκS x hx
          · exact hSmono (Nat.le_succ k) (hLS k (Nat.lt_succ_self k) x hx))
        (fun x hx ↦ by rw [hfL x hx, hh'A 1 x hx])
    refine ⟨(H₁, L₁), ⟨hc₁, hG₁, fun q hq ↦ ?_, hLc₁, hLG₁, fun a ha ↦ ?_, fun k hk x hx ↦ ?_,
      hfL₁⟩, fun t x hx ↦ ?_, fun x hx ↦ hLA₁ x hx⟩
    · dsimp only
      rcases hq with ⟨ht, hx⟩ | ⟨-, hx⟩
      · rw [hh₁ q (.inl ⟨ht, hx⟩)]
        obtain ⟨t, x⟩ := q
        obtain rfl : t = 0 := ht
        exact hh'0 x hx
      · have hxA : q.2 ∈ K.skeletonLT m := K.base_subset_skeletonLT m hx
        rw [hh₁ q (.inr ⟨mem_univ _, hxA⟩)]
        obtain ⟨t, x⟩ := q
        rw [hh'A t x hxA]
        exact hh₀ _ (.inr ⟨mem_univ _, hx⟩)
    · dsimp only
      rw [hLA₁ a (K.base_subset_skeletonLT m ha)]
      exact hLD a ha
    · dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [hLA₁ x (K.skeletonLT_mono (Nat.succ_le_of_lt hk) hx)]
        exact hLS k hk x hx
      · exact hLS₁ x hx
    · dsimp only
      rw [hh₁ (t, x) (.inr ⟨mem_univ _, hx⟩)]
      exact hh'A t x hx
  choose! next hnext using step
  let seq : ℕ → (I × X → Z) × (X → Y) := fun m ↦ Nat.rec (h, κ) (fun m p ↦ next m p) m
  have hseq_succ : ∀ m, seq (m + 1) = next m (seq m) := fun _ ↦ rfl
  have hseq : ∀ m, K.ExtStage f S h κ m (seq m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨hh.mono ?_, fun g t x hx ↦ hhG g t x (.inr ⟨mem_univ _, ?_⟩), fun _ _ ↦ rfl, ?_,
        fun g x hx ↦ hκG g x ?_, fun _ _ ↦ rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k),
        fun x hx ↦ hfκ x ?_⟩
      · rw [K.skeletonLT_zero]
        exact subset_union_right
      · rwa [K.skeletonLT_zero] at hx
      · rw [K.skeletonLT_zero]
        exact hκ
      · rwa [K.skeletonLT_zero] at hx
      · rwa [K.skeletonLT_zero] at hx
    | succ m ih =>
      rw [hseq_succ]
      exact (hnext m _ ih).1
  have hcoh : ∀ m k, ∀ x ∈ K.skeletonLT m,
      (∀ t, (seq (m + k)).1 (t, x) = (seq m).1 (t, x)) ∧ (seq (m + k)).2 x = (seq m).2 x := by
    intro m k
    induction k with
    | zero => exact fun x _ ↦ ⟨fun _ ↦ rfl, rfl⟩
    | succ k ih =>
      intro x hx
      have hx' : x ∈ K.skeletonLT (m + k) := K.skeletonLT_mono (Nat.le_add_right m k) hx
      rw [← add_assoc, hseq_succ]
      refine ⟨fun t ↦ ?_, ?_⟩
      · rw [(hnext _ _ (hseq (m + k))).2.1 t x hx']
        exact (ih x hx).1 t
      · rw [(hnext _ _ (hseq (m + k))).2.2 x hx']
        exact (ih x hx).2
  -- The limits.
  let N : X → ℕ := fun x ↦ if hx : ∃ m, x ∈ K.skeletonLT m then Nat.find hx else 0
  have hN : ∀ {m x}, x ∈ K.skeletonLT m → x ∈ K.skeletonLT (N x) ∧ N x ≤ m := by
    intro m x hx
    have hex : ∃ m, x ∈ K.skeletonLT m := ⟨m, hx⟩
    simp only [N, dite_eq_left hex]
    exact ⟨Nat.find_spec hex, Nat.find_min' hex hx⟩
  let Hl : I × X → Z := fun q ↦ (seq (N q.2)).1 q
  let Ll : X → Y := fun x ↦ (seq (N x)).2 x
  have hHl : ∀ {m t x}, x ∈ K.skeletonLT m → Hl (t, x) = (seq m).1 (t, x) := by
    intro m t x hx
    obtain ⟨hx', hle⟩ := hN hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    change (seq (N x)).1 (t, x) = _
    rw [hk, (hcoh (N x) k x hx').1 t]
  have hLl : ∀ {m x}, x ∈ K.skeletonLT m → Ll x = (seq m).2 x := by
    intro m x hx
    obtain ⟨hx', hle⟩ := hN hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    change (seq (N x)).2 x = _
    rw [hk, (hcoh (N x) k x hx').2]
  have hmemC : ∀ x ∈ C, ∃ m, x ∈ K.skeletonLT m := fun x hx ↦
    mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset hx)
  refine ⟨Hl, Ll, K.continuousOn_prod_of_skeletonLT fun m ↦ (hseq m).1.congr fun q hq ↦
      hHl hq.2, fun g t x hx ↦ ?_, ?_, K.continuousOn_of_skeletonLT fun m ↦
      (hseq m).2.2.2.1.congr fun x hx ↦ hLl hx, fun g x hx ↦ ?_, fun a ha ↦ ?_,
    fun n x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hmemC x hx
    rw [hHl (K.smul_mem_skeletonLT g hm), hHl hm]
    exact (hseq m).2.1 g t x hm
  · rintro ⟨t, x⟩ (⟨ht, hx⟩ | ⟨-, hx⟩)
    · obtain ⟨m, hm⟩ := hmemC x hx
      rw [hHl hm]
      exact (hseq m).2.2.1 _ (.inl ⟨ht, hm⟩)
    · have hx0 : x ∈ K.skeletonLT 0 := K.skeletonLT_zero.symm ▸ hx
      rw [hHl hx0]
      exact (hseq 0).2.2.1 _ (.inr ⟨mem_univ _, hx⟩)
  · obtain ⟨m, hm⟩ := hmemC x hx
    rw [hLl (K.smul_mem_skeletonLT g hm), hLl hm]
    exact (hseq m).2.2.2.2.1 g x hm
  · have hx0 : a ∈ K.skeletonLT 0 := K.skeletonLT_zero.symm ▸ ha
    rw [hLl hx0]
    exact (hseq 0).2.2.2.2.2.1 a ha
  · rw [hLl (m := n + 2) (K.skeletonLT_mono (Nat.le_succ _) hx)]
    exact (hseq (n + 2)).2.2.2.2.2.2.1 n (by omega) x hx
  · obtain ⟨m, hm⟩ := hmemC x hx
    rw [hLl hm, hHl hm]
    exact (hseq m).2.2.2.2.2.2.2 x hm

end RelGCWComplex

end TopComb
