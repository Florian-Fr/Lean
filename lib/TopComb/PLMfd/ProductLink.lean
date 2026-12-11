module

public import TopComb.Unknot.LinkBoundary

@[expose] public section

/-!
# Links in products (for Lemma X)

The link of a point `(x, y)` of a product `X × Y` is the join of the links of `x` in `X` and of
`y` in `Y`. We use this to show: if a polyhedron agrees near `(x, b)` with `S × ℝ^c` and is a PL
`n`-manifold, then the slice `S` is a PL `(n - c)`-manifold near `x`.

## Main definitions

* `TopComb.prodJoin x L y K ⊆ E × F`: the join of `L × {y}` and `{x} × K`, the points
  `(1 - t) • (l, y) + t • (x, k)` (with `l` only needed for `t ≠ 1` and `k` for `t ≠ 0`, so that
  `prodJoin x ∅ y K = {x} × K` and `prodJoin x L y ∅ = L × {y}`).

## Main results

* `TopComb.isCompactPolyhedron_prodJoin`: joins of compact polyhedra are compact polyhedra.
* `TopComb.IsPLManifold.link_of_isConeNbhd`: every cone neighbourhood base of a point of a PL
  `(m+1)`-manifold is a PL `m`-sphere or `m`-ball (vertex links and link uniqueness).
* `TopComb.isConeNbhd_prod_prodJoin`: cone neighbourhoods of `x` in `X` and `y` in `Y` give the cone
  neighbourhood of `(x, y)` in `X × Y` on the join of the bases.
* `TopComb.isConeNbhd_prodJoin_prodJoin`: near `(x, k₀)`, `prodJoin x L y K` is the cone on
  `prodJoin x L y K'`, where `K'` is a link of `k₀` in `K` (join associativity).
* `TopComb.prodJoin_link`: if `prodJoin x L y K` is a PL `m`-manifold and `K` a PL `c`-sphere seen
  injectively from `y`, then `L` is a PL `(m - c - 1)`-sphere or ball (or empty, with `m = c`).
-/

noncomputable section

open Set Metric Topology Filter TauCeti Geometry

namespace TopComb

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### The join of `L × {y}` and `{x} × K` -/

/-- The join of `L × {y}` and `{x} × K` in `E × F`. -/
def prodJoin (x : E) (L : Set E) (y : F) (K : Set F) : Set (E × F) :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ l k, (t ≠ 1 → l ∈ L) ∧ (t ≠ 0 → k ∈ K) ∧
    z = ((1 - t) • l + t • x, (1 - t) • y + t • k)}

theorem prodJoin_mono {x : E} {L L' : Set E} {y : F} {K K' : Set F} (hL : L ⊆ L') (hK : K ⊆ K') :
    prodJoin x L y K ⊆ prodJoin x L' y K' := by
  rintro z ⟨t, ht, l, k, hl, hk, rfl⟩
  exact ⟨t, ht, l, k, fun h => hL (hl h), fun h => hK (hk h), rfl⟩

theorem mk_mem_prodJoin_left {x : E} {L : Set E} {y : F} {K : Set F} {l : E} (hl : l ∈ L) :
    (l, y) ∈ prodJoin x L y K :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, l, y, fun _ => hl, fun h => (h rfl).elim, by simp⟩

theorem mk_mem_prodJoin_right {x : E} {L : Set E} {y : F} {K : Set F} {k : F} (hk : k ∈ K) :
    (x, k) ∈ prodJoin x L y K :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, x, k, fun h => (h rfl).elim, fun _ => hk, by simp⟩

theorem prodJoin_nonempty {x : E} {L : Set E} {y : F} {K : Set F} (h : L.Nonempty ∨ K.Nonempty) :
    (prodJoin x L y K).Nonempty := by
  rcases h with ⟨l, hl⟩ | ⟨k, hk⟩
  · exact ⟨_, mk_mem_prodJoin_left hl⟩
  · exact ⟨_, mk_mem_prodJoin_right hk⟩

/-- For convex `P` and `Q`, the join is the convex hull of `P × {y} ∪ {x} × Q`. -/
theorem prodJoin_eq_convexHull {x : E} {P : Set E} {y : F} {Q : Set F} (hP : Convex ℝ P)
    (hQ : Convex ℝ Q) : prodJoin x P y Q = convexHull ℝ (P ×ˢ {y} ∪ {x} ×ˢ Q) := by
  have hPy : Convex ℝ (P ×ˢ ({y} : Set F)) := hP.prod (convex_singleton y)
  have hxQ : Convex ℝ (({x} : Set E) ×ˢ Q) := (convex_singleton x).prod hQ
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · rw [empty_prod, empty_union, hxQ.convexHull_eq]
    ext z
    constructor
    · rintro ⟨t, ht, l, k, hl, hk, rfl⟩
      have ht1 : t = 1 := by by_contra h; exact hl h
      subst ht1
      have := hk one_ne_zero
      simpa using this
    · rintro ⟨hz1, hz2⟩
      have : z = (x, z.2) := Prod.ext (by simpa using hz1) rfl
      rw [this]; exact mk_mem_prodJoin_right hz2
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · rw [prod_empty, union_empty, hPy.convexHull_eq]
    ext z
    constructor
    · rintro ⟨t, ht, l, k, hl, hk, rfl⟩
      have ht0 : t = 0 := by by_contra h; exact hk h
      subst ht0
      have := hl zero_ne_one
      simpa using this
    · rintro ⟨hz1, hz2⟩
      have : z = (z.1, y) := Prod.ext rfl (by simpa using hz2)
      rw [this]; exact mk_mem_prodJoin_left hz1
  rw [convexHull_union (hPne.prod (singleton_nonempty y)) ((singleton_nonempty x).prod hQne),
    hPy.convexHull_eq, hxQ.convexHull_eq]
  ext z
  rw [mem_convexJoin]
  constructor
  · rintro ⟨t, ht, l, k, hl, hk, rfl⟩
    obtain ⟨l₀, hl₀⟩ := hPne
    obtain ⟨k₀, hk₀⟩ := hQne
    have hl' : (if t = 1 then l₀ else l) ∈ P := by split_ifs with h; exacts [hl₀, hl h]
    have hk' : (if t = 0 then k₀ else k) ∈ Q := by split_ifs with h; exacts [hk₀, hk h]
    refine ⟨((if t = 1 then l₀ else l), y), ⟨hl', rfl⟩, (x, if t = 0 then k₀ else k),
      ⟨rfl, hk'⟩, 1 - t, t, sub_nonneg.2 ht.2, ht.1, by ring, ?_⟩
    ext
    · by_cases h : t = 1 <;> simp [h]
    · by_cases h : t = 0 <;> simp [h]
  · rintro ⟨⟨l, y'⟩, ⟨hl, hy'⟩, ⟨x', k⟩, ⟨hx', hk⟩, a, t, ha, ht, hat, rfl⟩
    simp only [mem_singleton_iff] at hy' hx'
    subst hy' hx'
    have ha' : a = 1 - t := by linarith
    subst ha'
    exact ⟨t, ⟨ht, by linarith⟩, l, k, fun _ => hl, fun _ => hk, by simp⟩

theorem isCompactPolyhedron_prodJoin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {x : E} {L : Set E} {y : F} {K : Set F} (hL : IsCompactPolyhedron L)
    (hK : IsCompactPolyhedron K) : IsCompactPolyhedron (prodJoin x L y K) := by
  classical
  obtain ⟨TL, hTLf, hTL⟩ := hL
  obtain ⟨TK, hTKf, hTK⟩ := hK
  set A : Set (Finset E) := insert ∅ TL.faces
  set B : Set (Finset F) := insert ∅ TK.faces
  have : Finite A := (hTLf.insert ∅).to_subtype
  have : Finite B := (hTKf.insert ∅).to_subtype
  have hcell : ∀ (σ : Finset E) (τ : Finset F), IsCompactPolyhedron
      (prodJoin x (convexHull ℝ (σ : Set E)) y (convexHull ℝ (τ : Set F))) := fun σ τ => by
    rw [prodJoin_eq_convexHull (convex_convexHull ℝ _) (convex_convexHull ℝ _)]
    have : convexHull ℝ (convexHull ℝ (σ : Set E) ×ˢ ({y} : Set F) ∪
        ({x} : Set E) ×ˢ convexHull ℝ (τ : Set F)) =
        convexHull ℝ (((σ ×ˢ {y} ∪ {x} ×ˢ τ : Finset (E × F)) : Set (E × F))) := by
      rw [Finset.coe_union, Finset.coe_product, Finset.coe_product, Finset.coe_singleton,
        Finset.coe_singleton]
      refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
        (convexHull_mono (union_subset_union (prod_mono (subset_convexHull ℝ _) subset_rfl)
          (prod_mono subset_rfl (subset_convexHull ℝ _))))
      rw [← convexHull_singleton (𝕜 := ℝ) y, ← convexHull_singleton (𝕜 := ℝ) x,
        ← convexHull_prod, ← convexHull_prod, convexHull_singleton, convexHull_singleton]
      exact union_subset (convexHull_mono subset_union_left)
        (convexHull_mono subset_union_right)
    rw [this]
    exact isCompactPolyhedron_convexHull_finset _
  have heq : prodJoin x L y K = ⋃ p : A × B,
      prodJoin x (convexHull ℝ ((p.1 : Finset E) : Set E)) y
        (convexHull ℝ ((p.2 : Finset F) : Set F)) := by
    have hLu : ∀ l ∈ L, ∃ σ ∈ TL.faces, l ∈ convexHull ℝ (σ : Set E) := fun l hl => by
      rw [← hTL] at hl
      exact (SimplicialComplex.mem_space_iff).1 hl
    have hKu : ∀ k ∈ K, ∃ τ ∈ TK.faces, k ∈ convexHull ℝ (τ : Set F) := fun k hk => by
      rw [← hTK] at hk
      exact (SimplicialComplex.mem_space_iff).1 hk
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨t, ht, l, k, hl, hk, rfl⟩
      have hσ : ∃ σ ∈ A, t ≠ 1 → l ∈ convexHull ℝ (σ : Set E) := by
        by_cases h : t = 1
        · exact ⟨∅, mem_insert _ _, fun h' => (h' h).elim⟩
        · obtain ⟨σ, hσ, hlσ⟩ := hLu l (hl h)
          exact ⟨σ, mem_insert_of_mem _ hσ, fun _ => hlσ⟩
      have hτ : ∃ τ ∈ B, t ≠ 0 → k ∈ convexHull ℝ (τ : Set F) := by
        by_cases h : t = 0
        · exact ⟨∅, mem_insert _ _, fun h' => (h' h).elim⟩
        · obtain ⟨τ, hτ, hkτ⟩ := hKu k (hk h)
          exact ⟨τ, mem_insert_of_mem _ hτ, fun _ => hkτ⟩
      obtain ⟨σ, hσA, hlσ⟩ := hσ
      obtain ⟨τ, hτB, hkτ⟩ := hτ
      exact ⟨(⟨σ, hσA⟩, ⟨τ, hτB⟩), t, ht, l, k, hlσ, hkτ, rfl⟩
    · rintro ⟨⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩, hz⟩
      refine prodJoin_mono ?_ ?_ hz
      · rcases hσ with rfl | hσ
        · simp
        · rw [← hTL]; exact SimplicialComplex.convexHull_subset_space hσ
      · rcases hτ with rfl | hτ
        · simp
        · rw [← hTK]; exact SimplicialComplex.convexHull_subset_space hτ
  rw [heq]
  exact IsCompactPolyhedron.iUnion fun p => hcell _ _

/-! ### Cone neighbourhood bases in PL manifolds -/

section Link

variable [FiniteDimensional ℝ E]

/-- **Every cone neighbourhood base of a point of a PL `(m+1)`-manifold is a PL `m`-sphere or a
PL `m`-ball.** -/
theorem IsPLManifold.link_of_isConeNbhd {m : ℕ} {M : Set E} (hM : IsPLManifold (m + 1) M)
    {p : E} (hp : p ∈ M) {L : Set E} (h : IsConeNbhd M p L) :
    IsPLSphere m L ∨ IsPLBallE m L := by
  classical
  obtain ⟨K, -, hK, -, -, hpK⟩ := exists_triangulation_full hM.1 hM.1 subset_rfl hp
  obtain ⟨e⟩ := (hM.isConeNbhd_vertexLink hK hpK).nonempty_plEquiv h
  rcases hM.vertexLink hK hpK with hs | hb
  · exact .inl (hs.of_plEquiv e.symm)
  · exact .inr (hb.of_plEquiv e.symm)

end Link

/-! ### Cone parameters -/

section Params

theorem mem_insert_coneSet_iff {a z : E} {S : Set E} :
    z ∈ insert a (coneSet a S) ↔
      ∃ α ∈ Icc (0 : ℝ) 1, ∃ l, (α ≠ 0 → l ∈ S) ∧ z = α • l + (1 - α) • a := by
  constructor
  · rintro (rfl | ⟨l, hl, α, hα, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, z, fun h => (h rfl).elim, by simp⟩
    · exact ⟨α, hα, l, fun _ => hl, rfl⟩
  · rintro ⟨α, hα, l, hl, rfl⟩
    by_cases h0 : α = 0
    · subst h0; left; simp
    · exact Or.inr ⟨l, hl h0, α, hα, rfl⟩

/-- Cone parameters are unique: the height `α` always, the base point when `α ≠ 0`. -/
theorem cone_param_unique {a : E} {S : Set E} (ha : a ∉ S) (hi : IsConeInjective a S)
    {α α' : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hα' : α' ∈ Icc (0 : ℝ) 1) {l l' : E}
    (hl : α ≠ 0 → l ∈ S) (hl' : α' ≠ 0 → l' ∈ S)
    (h : α • l + (1 - α) • a = α' • l' + (1 - α') • a) : α = α' ∧ (α ≠ 0 → l = l') := by
  have key : ∀ {β : ℝ} {m : E}, β ≠ 0 → m ∈ S → a = β • m + (1 - β) • a → False :=
    fun {β m} hβ hm h => by
      have : β • (m - a) = 0 := by
        have h' := congrArg (· - a) h
        simp only [sub_self] at h'
        rw [h']; module
      rcases smul_eq_zero.1 this with h1 | h1
      · exact hβ h1
      · exact ha (sub_eq_zero.1 h1 ▸ hm)
  by_cases h0 : α = 0
  · by_cases h0' : α' = 0
    · exact ⟨h0.trans h0'.symm, fun h => (h h0).elim⟩
    · subst h0
      exact (key h0' (hl' h0') (by simpa using h)).elim
  · by_cases h0' : α' = 0
    · subst h0'
      exact (key h0 (hl h0) (by simpa using h.symm)).elim
    · rcases hi l (hl h0) l' (hl' h0') α hα α' hα' h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact (h0 h1).elim
      · exact ⟨h1, fun _ => h2⟩

/-- Points of the cone are far from the apex in proportion to their height. -/
theorem exists_height_le {a : E} {S : Set E} (hS : IsClosed S) (ha : a ∉ S) :
    ∃ r > 0, ∀ α ∈ Icc (0 : ℝ) 1, ∀ l, (α ≠ 0 → l ∈ S) →
      α * r ≤ ‖(α • l + (1 - α) • a) - a‖ := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS.isOpen_compl a ha
  refine ⟨r, hr, fun α hα l hl => ?_⟩
  have heq : (α • l + (1 - α) • a) - a = α • (l - a) := by module
  rw [heq, norm_smul, Real.norm_of_nonneg hα.1]
  by_cases h0 : α = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left ?_ hα.1
    by_contra hlt
    push Not at hlt
    exact hrS (mem_ball_iff_norm.2 hlt) (hl h0)

/-- Equal cone heights in both factors give equal cone points. -/
theorem prodJoin_param_finish {x : E} {y : F} {s u s' u' : ℝ} {l l' : E} {k k' : F}
    (hα : s * (1 - u) = s' * (1 - u')) (hβ : s * u = s' * u')
    (hl : s * (1 - u) ≠ 0 → l = l') (hk : s * u ≠ 0 → k = k') :
    (s = 0 ∧ s' = 0) ∨ (s = s' ∧ ((1 - u) • l + u • x, (1 - u) • y + u • k) =
      ((1 - u') • l' + u' • x, (1 - u') • y + u' • k')) := by
  have hs : s = s' := by linear_combination hα + hβ
  subst hs
  by_cases h0 : s = 0
  · exact .inl ⟨h0, h0⟩
  · have hu : u = u' := mul_left_cancel₀ h0 hβ
    subst hu
    refine .inr ⟨rfl, Prod.ext ?_ ?_⟩
    · by_cases h1 : s * (1 - u) = 0
      · have : 1 - u = 0 := (mul_eq_zero.1 h1).resolve_left h0
        simp [this]
      · simp [hl h1]
    · by_cases h1 : s * u = 0
      · have : u = 0 := (mul_eq_zero.1 h1).resolve_left h0
        simp [this]
      · simp [hk h1]

end Params

/-! ### The product of two cone neighbourhoods -/

section Product

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **The product of cone neighbourhoods is the cone on the join of the bases.** Let
`x * L` (plus `x`) be a neighbourhood of `x` in `X` and `y * K` one of `y` in `Y` (`L` or `K` may
be empty, for an isolated point). Then `prodJoin x L y K` is the base of a cone neighbourhood of
`(x, y)` in `X × Y`. -/
theorem isConeNbhd_prod_prodJoin {X : Set E} {Y : Set F} {x : E} {y : F} {L : Set E}
    {K : Set F} (hL : IsCompactPolyhedron L) (hxL : x ∉ L) (hLi : IsConeInjective x L)
    (hLX : insert x (coneSet x L) ⊆ X) (hLN : insert x (coneSet x L) ∈ 𝓝[X] x)
    (hK : IsCompactPolyhedron K) (hyK : y ∉ K) (hKi : IsConeInjective y K)
    (hKY : insert y (coneSet y K) ⊆ Y) (hKN : insert y (coneSet y K) ∈ 𝓝[Y] y)
    (hne : L.Nonempty ∨ K.Nonempty) :
    IsConeNbhd (X ×ˢ Y) (x, y) (prodJoin x L y K) := by
  -- the cone points, in coordinates
  have hpt : ∀ s u : ℝ, ∀ l : E, ∀ k : F,
      s • ((1 - u) • l + u • x, (1 - u) • y + u • k) + (1 - s) • (x, y) =
        ((s * (1 - u)) • l + (1 - s * (1 - u)) • x, (s * u) • k + (1 - s * u) • y) := by
    intro s u l k
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, s * (1 - u) ∈ Icc (0 : ℝ) 1 ∧
      s * u ∈ Icc (0 : ℝ) 1 := fun s hs u hu =>
    ⟨⟨mul_nonneg hs.1 (sub_nonneg.2 hu.2), by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩,
      ⟨mul_nonneg hs.1 hu.1, by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩⟩
  refine ⟨isCompactPolyhedron_prodJoin hL hK, ?_, ?_, ?_, ?_⟩
  · -- the apex is off the base
    rintro ⟨t, ht, l, k, hl, hk, hEq⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only at h1 h2
    by_cases ht1 : t = 1
    · subst ht1
      exact hyK (by rw [h2]; simpa using hk one_ne_zero)
    · have : (1 - t) • (l - x) = 0 := by rw [smul_sub]; linear_combination (norm := module) -h1
      rcases smul_eq_zero.1 this with h | h
      · exact ht1 (by linarith)
      · exact hxL (sub_eq_zero.1 h ▸ hl ht1)
  · -- cone-injectivity
    rintro _ ⟨u, hu, l, k, hl, hk, rfl⟩ _ ⟨u', hu', l', k', hl', hk', rfl⟩ s hs s' hs' hEq
    rw [hpt, hpt] at hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only at h1 h2
    obtain ⟨ha, hal⟩ := cone_param_unique hxL hLi (hmem s hs u hu).1 (hmem s' hs' u' hu').1
      (fun h => hl fun hu1 => h (by rw [hu1]; ring))
      (fun h => hl' fun hu1 => h (by rw [hu1]; ring)) h1
    obtain ⟨hb, hbk⟩ := cone_param_unique hyK hKi (hmem s hs u hu).2 (hmem s' hs' u' hu').2
      (fun h => hk fun hu0 => h (by rw [hu0]; ring))
      (fun h => hk' fun hu0 => h (by rw [hu0]; ring)) h2
    exact prodJoin_param_finish ha hb hal hbk
  · -- the cone lies in `X × Y`
    rintro _ ⟨_, ⟨u, hu, l, k, hl, hk, rfl⟩, s, hs, rfl⟩
    rw [hpt]
    refine ⟨hLX (mem_insert_coneSet_iff.2 ⟨_, (hmem s hs u hu).1, l,
      fun h => hl fun hu1 => h (by rw [hu1]; ring), rfl⟩),
      hKY (mem_insert_coneSet_iff.2 ⟨_, (hmem s hs u hu).2, k,
      fun h => hk fun hu0 => h (by rw [hu0]; ring), rfl⟩)⟩
  · -- a neighbourhood
    obtain ⟨r₁, hr₁, hL₁⟩ := exists_height_le hL.isClosed hxL
    obtain ⟨r₂, hr₂, hK₂⟩ := exists_height_le hK.isClosed hyK
    have hN : (insert x (coneSet x L) ∩ ball x (r₁ / 2)) ×ˢ
        (insert y (coneSet y K) ∩ ball y (r₂ / 2)) ∈ 𝓝[X ×ˢ Y] (x, y) := by
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod (inter_mem hLN (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _
        (by positivity)))) (inter_mem hKN (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _
        (by positivity))))
    refine mem_of_superset hN ?_
    rintro ⟨a, b⟩ ⟨⟨ha, har⟩, ⟨hb, hbr⟩⟩
    obtain ⟨α, hα, l, hl, rfl⟩ := mem_insert_coneSet_iff.1 ha
    obtain ⟨β, hβ, k, hk, rfl⟩ := mem_insert_coneSet_iff.1 hb
    have hα2 : α ≤ 1 / 2 := by
      have := hL₁ α hα l hl
      rw [mem_ball_iff_norm] at har
      nlinarith
    have hβ2 : β ≤ 1 / 2 := by
      have := hK₂ β hβ k hk
      rw [mem_ball_iff_norm] at hbr
      nlinarith
    by_cases hs0 : α + β = 0
    · have h0 : α = 0 := by linarith [hα.1, hβ.1]
      have h0' : β = 0 := by linarith [hα.1, hβ.1]
      subst h0 h0'
      obtain ⟨j, hj⟩ := prodJoin_nonempty (x := x) (y := y) hne
      exact ⟨j, hj, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · set s := α + β
      have hs : 0 < s := lt_of_le_of_ne (by linarith [hα.1, hβ.1]) (Ne.symm hs0)
      set u := β / s
      have hsu : s * u = β := by simp only [u]; field_simp
      have hsu' : s * (1 - u) = α := by rw [mul_sub, mul_one, hsu]; simp [s]
      have hu : u ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hβ.1 hs.le, (div_le_one hs).2 (by linarith [hα.1])⟩
      refine ⟨_, ⟨u, hu, l, k, fun h => hl fun h0 => h ?_, fun h => hk fun h0 => h ?_, rfl⟩,
        s, ⟨hs.le, by linarith⟩, ?_⟩
      · have : s * (1 - u) = 0 := by rw [hsu', h0]
        have := (mul_eq_zero.1 this).resolve_left hs.ne'
        linarith
      · have : s * u = 0 := by rw [hsu, h0]
        exact (mul_eq_zero.1 this).resolve_left hs.ne'
      · rw [hpt, hsu, hsu']

/-- **Join associativity near a point of `{x} × K`.** If `k₀ * K'` (plus `k₀`) is a neighbourhood
of `k₀` in `K`, then near `(x, k₀)` the join `prodJoin x L y K` is the cone from `(x, k₀)` on
`prodJoin x L y K'`. -/
theorem isConeNbhd_prodJoin_prodJoin {x : E} {L : Set E} {y : F} {K K' : Set F} {k₀ : F}
    (hL : IsCompactPolyhedron L) (hxL : x ∉ L) (hLi : IsConeInjective x L)
    (hK' : IsCompactPolyhedron K') (hk₀K' : k₀ ∉ K') (hK'i : IsConeInjective k₀ K')
    (hK'K : insert k₀ (coneSet k₀ K') ⊆ K) (hK'N : insert k₀ (coneSet k₀ K') ∈ 𝓝[K] k₀)
    (hne : L.Nonempty ∨ K'.Nonempty) :
    IsConeNbhd (prodJoin x L y K) (x, k₀) (prodJoin x L y K') := by
  have hpt : ∀ s u : ℝ, ∀ l : E, ∀ k : F,
      s • ((1 - u) • l + u • x, (1 - u) • y + u • k) + (1 - s) • (x, k₀) =
        ((s * (1 - u)) • l + (1 - s * (1 - u)) • x,
          (s * (1 - u)) • y + ((s * u) • k + (1 - s * u) • k₀) - (s * (1 - u)) • k₀) := by
    intro s u l k
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, s * (1 - u) ∈ Icc (0 : ℝ) 1 ∧
      s * u ∈ Icc (0 : ℝ) 1 := fun s hs u hu =>
    ⟨⟨mul_nonneg hs.1 (sub_nonneg.2 hu.2), by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩,
      ⟨mul_nonneg hs.1 hu.1, by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩⟩
  refine ⟨isCompactPolyhedron_prodJoin hL hK', ?_, ?_, ?_, ?_⟩
  · -- the apex is off the base
    rintro ⟨t, ht, l, k, hl, hk, hEq⟩
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only at h1 h2
    by_cases ht1 : t = 1
    · subst ht1
      exact hk₀K' (by rw [h2]; simpa using hk one_ne_zero)
    · have : (1 - t) • (l - x) = 0 := by rw [smul_sub]; linear_combination (norm := module) -h1
      rcases smul_eq_zero.1 this with h | h
      · exact ht1 (by linarith)
      · exact hxL (sub_eq_zero.1 h ▸ hl ht1)
  · -- cone-injectivity
    rintro _ ⟨u, hu, l, k, hl, hk, rfl⟩ _ ⟨u', hu', l', k', hl', hk', rfl⟩ s hs s' hs' hEq
    rw [hpt, hpt] at hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only at h1 h2
    obtain ⟨ha, hal⟩ := cone_param_unique hxL hLi (hmem s hs u hu).1 (hmem s' hs' u' hu').1
      (fun h => hl fun hu1 => h (by rw [hu1]; ring))
      (fun h => hl' fun hu1 => h (by rw [hu1]; ring)) h1
    rw [ha] at h2
    have h2' : (s * u) • k + (1 - s * u) • k₀ = (s' * u') • k' + (1 - s' * u') • k₀ := by
      linear_combination (norm := module) h2
    obtain ⟨hb, hbk⟩ := cone_param_unique hk₀K' hK'i (hmem s hs u hu).2 (hmem s' hs' u' hu').2
      (fun h => hk fun hu0 => h (by rw [hu0]; ring))
      (fun h => hk' fun hu0 => h (by rw [hu0]; ring)) h2'
    exact prodJoin_param_finish ha hb hal hbk
  · -- the cone lies in the join
    rintro _ ⟨_, ⟨u, hu, l, k, hl, hk, rfl⟩, s, hs, rfl⟩
    rw [hpt]
    set α := s * (1 - u)
    set β := s * u
    have hαβ : α + β ≤ 1 := by simp only [α, β]; nlinarith [hs.2]
    obtain ⟨hα, hβ⟩ := hmem s hs u hu
    by_cases hα1 : α = 1
    · have hβ0 : β = 0 := by linarith [hβ.1]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, l, y, fun _ => ?_, fun h => (h rfl).elim, ?_⟩
      · exact hl fun hu1 => by simp [α, hu1] at hα1
      · rw [hα1, hβ0]; ext <;> simp
    · have ht : 0 < 1 - α := by have := hα.2; exact sub_pos.2 (lt_of_le_of_ne this hα1)
      refine ⟨1 - α, ⟨ht.le, by linarith [hα.1]⟩, l, (β / (1 - α)) • k + (1 - β / (1 - α)) • k₀,
        fun h => hl fun hu1 => h (by simp [α, hu1]), fun _ => hK'K ?_, ?_⟩
      · refine mem_insert_coneSet_iff.2 ⟨β / (1 - α), ⟨div_nonneg hβ.1 ht.le,
          (div_le_one ht).2 (by linarith)⟩, k, fun h => hk fun hu0 => ?_, rfl⟩
        exact h (by simp [β, hu0])
      · ext
        · simp only [sub_sub_cancel]
        · simp only [sub_sub_cancel, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ ht.ne', mul_sub, mul_one, mul_div_cancel₀ _ ht.ne']
          module
  · -- a neighbourhood
    obtain ⟨r₁, hr₁, hL₁⟩ := exists_height_le hL.isClosed hxL
    obtain ⟨r₂, hr₂, hK₂⟩ := Metric.mem_nhdsWithin_iff.1 hK'N
    set C := ‖y - k₀‖
    have hC : 0 ≤ C := norm_nonneg _
    set r := min (r₁ / 2) (r₂ * r₁ / (4 * (r₁ + C)))
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    refine mem_nhdsWithin_iff.2 ⟨r, hr, ?_⟩
    rintro _ ⟨hzr, ⟨t, ht, l, k, hl, hk, rfl⟩⟩
    set α := 1 - t
    have hα : α ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [mem_ball, Prod.dist_eq] at hzr
    have hd1 : ‖((1 - t) • l + t • x) - x‖ < r := by
      rw [← dist_eq_norm]; exact (le_max_left _ _).trans_lt hzr
    have hd2 : ‖((1 - t) • y + t • k) - k₀‖ < r := by
      rw [← dist_eq_norm]; exact (le_max_right _ _).trans_lt hzr
    have hr1 : r ≤ r₁ / 2 := min_le_left _ _
    have hr2 : r ≤ r₂ * r₁ / (4 * (r₁ + C)) := min_le_right _ _
    have hαr : α * r₁ < r := by
      have := hL₁ α hα l (fun h => hl fun ht1 => h (by simp [α, ht1]))
      have e : α • l + (1 - α) • x = (1 - t) • l + t • x := by simp [α]
      rw [e] at this
      linarith
    have hαh : α < 1 / 2 := by nlinarith
    have ht0 : t ≠ 0 := fun h => by simp [α, h] at hαh; linarith
    -- `k` is close to `k₀`
    have hkk : ‖k - k₀‖ < r₂ := by
      have e : (1 - α) • (k - k₀) = ((1 - t) • y + t • k - k₀) - α • (y - k₀) := by
        simp only [α]; module
      have h1 : (1 - α) * ‖k - k₀‖ ≤ r + α * C := by
        have := norm_sub_le ((1 - t) • y + t • k - k₀) (α • (y - k₀))
        rw [← e, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hα.1] at this
        linarith
      have hαC : α * C ≤ r / r₁ * C := by
        apply mul_le_mul_of_nonneg_right _ hC
        rw [le_div_iff₀ hr₁]; linarith
      have h2 : ‖k - k₀‖ ≤ 2 * (r + r / r₁ * C) := by
        have : (1 / 2) * ‖k - k₀‖ ≤ (1 - α) * ‖k - k₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        linarith
      have h3 : 2 * (r + r / r₁ * C) = r * (2 * (r₁ + C) / r₁) := by field_simp
      have h4 : r * (2 * (r₁ + C) / r₁) ≤ r₂ / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hpos : 0 < r₁ + C := by positivity
        calc r * (2 * (r₁ + C) / r₁) * 2 = r * (4 * (r₁ + C)) / r₁ := by ring
          _ ≤ r₂ * r₁ / (4 * (r₁ + C)) * (4 * (r₁ + C)) / r₁ := by gcongr
          _ = r₂ := by field_simp
      linarith
    obtain ⟨β', hβ', k', hk', hkeq⟩ := mem_insert_coneSet_iff.1
      (hK₂ ⟨mem_ball_iff_norm.2 hkk, hk ht0⟩)
    -- the cone coordinates
    set β := (1 - α) * β'
    by_cases hs0 : α + β = 0
    · have hβ0 : β = 0 := by
        have : 0 ≤ β := mul_nonneg (by linarith [hα.2]) hβ'.1
        linarith [hα.1]
      have hα0 : α = 0 := by linarith
      have hβ'0 : β' = 0 := by
        have h' : (1 - α) * β' = 0 := hβ0
        rw [hα0, sub_zero, one_mul] at h'; exact h'
      obtain ⟨j, hj⟩ := prodJoin_nonempty (x := x) (y := y) hne
      refine ⟨j, hj, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have ht1 : t = 1 := by simp only [α] at hα0; linarith
      subst ht1
      rw [hkeq, hβ'0]
      ext <;> simp [hα0]
    · have hβ0 : 0 ≤ β := mul_nonneg (by linarith [hα.2]) hβ'.1
      set s := α + β
      have hs : 0 < s := lt_of_le_of_ne (by linarith [hα.1]) (Ne.symm hs0)
      have hs1 : s ≤ 1 := by
        simp only [s, β]; nlinarith [hα.1, hα.2, hβ'.1, hβ'.2]
      set u := β / s
      have hsu : s * u = β := by simp only [u]; field_simp
      have hsu' : s * (1 - u) = α := by rw [mul_sub, mul_one, hsu]; simp [s]
      have hu : u ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hβ0 hs.le, (div_le_one hs).2 (by linarith [hα.1])⟩
      refine ⟨_, ⟨u, hu, l, k', fun h => hl fun ht1 => h ?_, fun h => hk' fun h0 => h ?_, rfl⟩,
        s, ⟨hs.le, hs1⟩, ?_⟩
      · have : s * (1 - u) = 0 := by rw [hsu']; simp [α, ht1]
        have := (mul_eq_zero.1 this).resolve_left hs.ne'
        linarith
      · have : s * u = 0 := by rw [hsu]; simp [β, h0]
        exact (mul_eq_zero.1 this).resolve_left hs.ne'
      · rw [hpt, hsu, hsu', hkeq]
        ext
        · simp only [α]; module
        · simp only [β, α]; module

end Product

/-! ### Dimension descent along the sphere factor -/

section Descent

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem insert_coneSet_of_nonempty {a : E} {S : Set E} (hS : S.Nonempty) :
    insert a (coneSet a S) = coneSet a S := by
  refine insert_eq_of_mem ?_
  obtain ⟨y, hy⟩ := hS
  exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A cone neighbourhood on a nonempty base makes the apex an accumulation point. -/
theorem IsConeNbhd.exists_ne {X : Set E} {p : E} {L : Set E} (h : IsConeNbhd X p L)
    (hL : L.Nonempty) {U : Set E} (hU : U ∈ 𝓝[X] p) : ∃ z ∈ U, z ≠ p := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hU h.2.2.2.2)
  obtain ⟨l, hl⟩ := hL
  have hlp : l ≠ p := fun h' => h.2.1 (h' ▸ hl)
  have hd : 0 < ‖l - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hlp)
  set t := min (1 / 2) (ε / (2 * ‖l - p‖))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hz : t • l + (1 - t) • p ∈ coneSet p L := ⟨l, hl, t, ⟨ht.le, ht1⟩, rfl⟩
  refine ⟨t • l + (1 - t) • p, (hεU ⟨?_, h.2.2.2.1 hz⟩).1, fun h' => ?_⟩
  · rw [mem_ball, dist_eq_norm, show t • l + (1 - t) • p - p = t • (l - p) by module, norm_smul,
      Real.norm_of_nonneg ht.le]
    calc t * ‖l - p‖ ≤ ε / (2 * ‖l - p‖) * ‖l - p‖ := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  · have : t • (l - p) = 0 := by rw [smul_sub]; linear_combination (norm := module) h'
    rcases smul_eq_zero.1 this with h0 | h0
    · exact ht.ne' h0
    · exact hlp (sub_eq_zero.1 h0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A PL `0`-manifold is discrete. -/
theorem IsPLManifold.singleton_mem_nhdsWithin_zero {M : Set E} (hM : IsPLManifold 0 M) {p : E}
    (hp : p ∈ M) : {p} ∈ 𝓝[M] p := by
  obtain ⟨B, -, ⟨e⟩, hB⟩ := hM.2 p hp
  have hpB : p ∈ B := mem_of_mem_nhdsWithin hp hB
  refine mem_of_superset hB fun z hz => ?_
  have hsub : ∀ a b : TopComb.unitCube 0, a = b := fun a b =>
    Subtype.ext (funext fun i => i.elim0)
  have := hsub (e.toHomeomorph.symm ⟨z, hz⟩) (e.toHomeomorph.symm ⟨p, hpB⟩)
  exact congrArg Subtype.val (e.toHomeomorph.symm.injective this)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A point with a cone neighbourhood on a nonempty base lies in a manifold of positive
dimension. -/
theorem IsPLManifold.exists_succ_of_isConeNbhd {m : ℕ} {M : Set E} (hM : IsPLManifold m M)
    {p : E} (hp : p ∈ M) {L : Set E} (h : IsConeNbhd M p L) (hL : L.Nonempty) :
    ∃ m', m = m' + 1 := by
  rcases m with _ | m'
  · obtain ⟨z, hz, hzp⟩ := h.exists_ne hL (hM.singleton_mem_nhdsWithin_zero hp)
    exact (hzp hz).elim
  · exact ⟨m', rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem prodJoin_empty_right (x : E) (L : Set E) (y : F) :
    prodJoin x L y (∅ : Set F) = L ×ˢ {y} := by
  ext z
  constructor
  · rintro ⟨t, ht, l, k, hl, hk, rfl⟩
    have ht0 : t = 0 := by by_contra h; exact hk h
    subst ht0
    simpa using hl zero_ne_one
  · rintro ⟨hz1, hz2⟩
    have : z = (z.1, y) := Prod.ext rfl (by simpa using hz2)
    rw [this]; exact mk_mem_prodJoin_left hz1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem prodJoin_empty_left (x : E) (y : F) (K : Set F) :
    prodJoin x (∅ : Set E) y K = {x} ×ˢ K := by
  ext z
  constructor
  · rintro ⟨t, ht, l, k, hl, hk, rfl⟩
    have ht1 : t = 1 := by by_contra h; exact hl h
    subst ht1
    simpa using hk one_ne_zero
  · rintro ⟨hz1, hz2⟩
    have : z = (x, z.2) := Prod.ext (by simpa using hz1) rfl
    rw [this]; exact mk_mem_prodJoin_right hz2

/-- `L × {y} ≅ L`. -/
def plEquivProdSingleton (L : Set E) (y : F) : PLEquiv (L ×ˢ ({y} : Set F)) L :=
  PLEquiv.ofInverse Prod.fst (fun l => (l, y))
    ((isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap _).congr
      fun _ _ => rfl)
    ((isPLOn_continuousAffineMap ((ContinuousLinearMap.inl ℝ E F).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ E ((0 : E), y)) _).congr fun l _ => by simp)
    (fun z hz => hz.1) (fun l hl => ⟨hl, rfl⟩)
    (fun z hz => Prod.ext rfl (hz.2).symm) (fun l _ => rfl)

/-- **Dimension descent.** Let `K` be a PL `c`-sphere and `L` a compact polyhedron seen
injectively from `x ∉ L`. If `prodJoin x L y K` is a PL `m`-manifold, then either `L = ∅` and
`m = c`, or `L` is a PL `k`-sphere or `k`-ball with `m = c + 1 + k`. -/
theorem prodJoin_link (c : ℕ) : ∀ {x : E} {L : Set E} {y : F} {K : Set F} {m : ℕ},
    IsCompactPolyhedron L → x ∉ L → IsConeInjective x L → IsPLSphere c K →
    IsPLManifold m (prodJoin x L y K) →
    (L = ∅ → m = c) ∧
      (L.Nonempty → ∃ k, m = c + 1 + k ∧ (IsPLSphere k L ∨ IsPLBallE k L)) := by
  classical
  induction c with
  | zero =>
    intro x L y K m hL hxL hLi hK hM
    obtain ⟨k₀, hk₀⟩ := hK.nonempty
    have hfin : K.Finite := by
      obtain ⟨e⟩ := hK
      have hfin : (univ : Set (frontier (TopComb.unitCube (0 + 1)))).Finite :=
        finite_univ_iff.2 finite_frontier_unitCube_one.to_subtype
      refine (hfin.image fun z => (e.toHomeomorph z : F)).subset fun w hw => ?_
      exact ⟨e.toHomeomorph.symm ⟨w, hw⟩, mem_univ _, by simp⟩
    have hk₀N : {k₀} ∈ 𝓝[K] k₀ := by
      refine mem_nhdsWithin.2 ⟨(K \ {k₀})ᶜ, (hfin.sdiff).isClosed.isOpen_compl,
        fun h => h.2 rfl, fun z ⟨hz1, hz2⟩ => ?_⟩
      by_contra hne
      exact hz1 ⟨hz2, hne⟩
    have hpJ : (x, k₀) ∈ prodJoin x L y K := mk_mem_prodJoin_right hk₀
    refine ⟨fun hL0 => ?_, fun hLne => ?_⟩
    · subst hL0
      rcases m with _ | m'
      · rfl
      · exfalso
        have hU : {(x, k₀)} ∈ 𝓝[prodJoin x ∅ y K] (x, k₀) := by
          rw [prodJoin_empty_left]
          rw [nhdsWithin_prod_eq]
          refine mem_of_superset (prod_mem_prod (self_mem_nhdsWithin) hk₀N) ?_
          rintro ⟨a, b⟩ ⟨ha, hb⟩
          simp only [mem_singleton_iff] at ha hb
          simp [ha, hb]
        obtain ⟨z, hz, hzp⟩ := hM.exists_ne_of_mem_nhdsWithin hpJ hU
        exact hzp hz
    · have hN := isConeNbhd_prodJoin_prodJoin (y := y) (K := K) (K' := ∅) hL hxL hLi
        isCompactPolyhedron_empty (notMem_empty k₀) (fun _ h => h.elim)
        (by
          rintro z (rfl | ⟨w, hw, -⟩)
          · exact hk₀
          · exact hw.elim)
        (by
          refine mem_of_superset hk₀N fun z hz => ?_
          rw [mem_singleton_iff.1 hz]; exact mem_insert _ _)
        (.inl hLne)
      rw [prodJoin_empty_right] at hN
      obtain ⟨m', rfl⟩ := hM.exists_succ_of_isConeNbhd hpJ hN
        (hLne.prod (singleton_nonempty y))
      refine ⟨m', by ring, ?_⟩
      rcases hM.link_of_isConeNbhd hpJ hN with h | h
      · exact .inl (h.of_plEquiv (plEquivProdSingleton L y))
      · exact .inr (h.of_plEquiv (plEquivProdSingleton L y))
  | succ c ih =>
    intro x L y K m hL hxL hLi hK hM
    obtain ⟨k₀, hk₀⟩ := hK.nonempty
    have hKM := hK.isPLManifold
    obtain ⟨T, -, hT, -, -, hk₀T⟩ := exists_triangulation_full hKM.1 hKM.1 subset_rfl hk₀
    set K' := (TopComb.faceLink T {k₀}).space
    have hK'N : IsConeNbhd K k₀ K' := hKM.isConeNbhd_vertexLink hT hk₀T
    have hK'S : IsPLSphere c K' := hKM.isPLSphere_vertexLink_of_notMem hT hk₀T
      (by rw [hK.plManifoldBoundary_eq_empty]; exact notMem_empty _)
    have hK'ne : K'.Nonempty := hK'S.nonempty
    have hN := isConeNbhd_prodJoin_prodJoin (x := x) (y := y) (K := K) hL hxL hLi hK'N.1 hK'N.2.1
      hK'N.2.2.1 (by rw [insert_coneSet_of_nonempty hK'ne]; exact hK'N.2.2.2.1)
      (by rw [insert_coneSet_of_nonempty hK'ne]; exact hK'N.2.2.2.2) (.inr hK'ne)
    have hpJ : (x, k₀) ∈ prodJoin x L y K := mk_mem_prodJoin_right hk₀
    obtain ⟨m', rfl⟩ := hM.exists_succ_of_isConeNbhd hpJ hN (prodJoin_nonempty (.inr hK'ne))
    have hM' : IsPLManifold m' (prodJoin x L y K') := by
      rcases hM.link_of_isConeNbhd hpJ hN with h | h
      · exact h.isPLManifold
      · exact h.isPLManifold
    obtain ⟨h1, h2⟩ := ih hL hxL hLi hK'S hM'
    refine ⟨fun hL0 => by rw [h1 hL0], fun hLne => ?_⟩
    obtain ⟨k, hk, hkL⟩ := h2 hLne
    exact ⟨k, by omega, hkL⟩

end Descent

end TopComb
