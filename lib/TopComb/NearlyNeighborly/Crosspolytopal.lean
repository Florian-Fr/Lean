module

public import TopComb.NearlyNeighborly.SewingPolytopes

/-!
# Neighborly polytopes from cyclic polytopes and cross-polytopes

Let `p₁, …, p_n` be the vertices of a simplicial polytope `P` in `ℝ^d`. The points `(p_l, ± e_l)` in
`ℝ^d × ℝ^n` are the vertices of a simplicial `(d + n)`-polytope with `2n` vertices. A set `t` of
these points is a face if and only if the points `p_l` with `(p_l, e_l), (p_l, - e_l) ∈ t` form a
face of `P`. If `P` is the cyclic polytope of dimension `2m` with `2m + 3` vertices, then the
result is a `(2m + 1)`-neighborly polytope of dimension `4m + 3` with `4m + 6` vertices all of whose
missing faces have `2m + 2` elements.

* `TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled`: the polytope and its facets.
* `TopComb.NearlyNeighborly.exists_isSewable_doubled`: the pairs of vertices for the sewing.
* `TopComb.NearlyNeighborly.exists_facetSystem_doubled`: the polytope for the cyclic polytope.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 7.
-/

@[expose] public section

open Finset Convex TopComb.Leray TopComb.Polytope TopComb.Polytopes

namespace TopComb.NearlyNeighborly

/-! ### The construction for a simplicial polytope -/

section Doubled

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign `1` or `-1`. -/
def boolSign (s : Bool) : ℝ := if s then 1 else -1

theorem boolSign_mul_self (s : Bool) : boolSign s * boolSign s = 1 := by
  cases s <;> simp [boolSign]

theorem boolSign_mul_of_ne {s s' : Bool} (h : s ≠ s') : boolSign s * boolSign s' = -1 := by
  cases s <;> cases s' <;> simp_all [boolSign]

/-- The points `(p_l, ± e_l)`. -/
def doubledPoint (p : ι → E) (v : ι × Bool) : E × (ι → ℝ) :=
  (p v.1, Pi.single v.1 (boolSign v.2))

/-- The set of the points `(p_l, ± e_l)` with `l ∈ K` and the points `(p_l, σ_l e_l)` for all
`l`. -/
def doubledFacet (K : Finset ι) (σ : ι → Bool) : Finset (ι × Bool) :=
  {v | v.1 ∈ K ∨ v.2 = σ v.1}

theorem mem_doubledFacet {K : Finset ι} {σ : ι → Bool} {v : ι × Bool} :
    v ∈ doubledFacet K σ ↔ v.1 ∈ K ∨ v.2 = σ v.1 := by
  simp [doubledFacet]

theorem card_doubledFacet (K : Finset ι) (σ : ι → Bool) :
    #(doubledFacet K σ) = #K + Fintype.card ι := by
  have h1 : doubledFacet K σ = K.image (fun l => (l, !σ l)) ∪ univ.image (fun l => (l, σ l)) := by
    ext ⟨l, s⟩
    simp only [mem_doubledFacet, mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hs : s = σ l
      · exact Or.inr ⟨l, rfl, hs.symm⟩
      · exact Or.inl ⟨l, h.resolve_right hs, rfl, (Bool.eq_not.2 hs).symm⟩
    · rintro (⟨a, ha, rfl, -⟩ | ⟨a, rfl, h⟩)
      · exact Or.inl ha
      · exact Or.inr h.symm
  rw [h1, card_union_of_disjoint, card_image_of_injective, card_image_of_injective, card_univ]
  · exact fun a b h => (Prod.mk.inj h).1
  · exact fun a b h => (Prod.mk.inj h).1
  · rw [disjoint_left]
    rintro _ h2 h3
    obtain ⟨a, -, rfl⟩ := mem_image.1 h2
    obtain ⟨b, -, h4⟩ := mem_image.1 h3
    obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
    simp at h5

/-- The family of the facets of the hull of the points `(p_l, ± e_l)`. -/
def doubledFacets (𝓕 : Finset (Finset ι)) : Finset (Finset (ι × Bool)) :=
  (𝓕 ×ˢ (univ : Finset (ι → Bool))).image fun K => doubledFacet K.1 K.2

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The facets of the hull of the points** `(p_l, ± e_l)`. -/
theorem isSimplicialFacetSystem_doubled [FiniteDimensional ℝ E] {p : ι → E}
    {𝓕 : Finset (Finset ι)} (hne : 𝓕.Nonempty) (hc : ∀ K ∈ 𝓕, #K = Module.finrank ℝ E)
    (hs : ∀ K ∈ 𝓕, ∃ g : E →ᵃ[ℝ] ℝ, (∀ i ∈ K, g (p i) = 0) ∧ ∀ i ∉ K, 0 < g (p i))
    (hr : ∀ K ∈ 𝓕, ∀ i ∈ K, ∃ K' ∈ 𝓕, (∀ j ∈ K, j ≠ i → j ∈ K') ∧ i ∉ K') :
    IsSimplicialFacetSystem (doubledPoint p) (doubledFacets 𝓕) := by
  have hmem : ∀ {K : Finset ι} (σ : ι → Bool), K ∈ 𝓕 → doubledFacet K σ ∈ doubledFacets 𝓕 :=
    fun σ hK => mem_image.2 ⟨(_, σ), mem_product.2 ⟨hK, mem_univ _⟩, rfl⟩
  obtain ⟨K₀, hK₀⟩ := hne
  refine ⟨⟨_, hmem (fun _ => true) hK₀⟩, fun W hW => ?_, fun W hW => ?_, fun W hW v hv => ?_,
    fun v => ⟨_, hmem (fun _ => v.2) hK₀, mem_doubledFacet.2 (Or.inr rfl)⟩⟩ <;>
    obtain ⟨⟨K, σ⟩, hKσ, rfl⟩ := mem_image.1 hW
  · rw [card_doubledFacet, hc K (mem_product.1 hKσ).1, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card]
  · obtain ⟨g, hg0, hg1⟩ := hs K (mem_product.1 hKσ).1
    -- the function `g(q) - ∑ σ_l g(p_l) z_l`
    let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ l, (boolSign (σ l) * g (p l)) • LinearMap.proj l
    have hL : ∀ (l : ι) (r : ℝ), L (Pi.single l r) = boolSign (σ l) * g (p l) * r := by
      intro l r
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [sum_eq_single l (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
        fun h => absurd (mem_univ l) h, Pi.single_eq_same]
    let G : E × (ι → ℝ) →ᵃ[ℝ] ℝ := g.comp (LinearMap.fst ℝ E (ι → ℝ)).toAffineMap -
      (L ∘ₗ LinearMap.snd ℝ E (ι → ℝ)).toAffineMap
    have hG : ∀ v, G (doubledPoint p v) =
        g (p v.1) * (1 - boolSign (σ v.1) * boolSign v.2) := by
      intro v
      change g (p v.1) - L (Pi.single v.1 (boolSign v.2)) = _
      rw [hL]
      ring
    refine ⟨G, fun v hv => ?_, fun v hv => ?_⟩
    · rw [hG]
      rcases mem_doubledFacet.1 hv with h | h
      · rw [hg0 _ h, zero_mul]
      · rw [h, boolSign_mul_self, sub_self, mul_zero]
    · rw [mem_doubledFacet, not_or] at hv
      rw [hG, boolSign_mul_of_ne (Ne.symm hv.2)]
      have := hg1 _ hv.1
      linarith
  · obtain ⟨l, s⟩ := v
    have hK := (mem_product.1 hKσ).1
    by_cases hl : l ∈ K
    · obtain ⟨K', hK', h1, h2⟩ := hr K hK l hl
      refine ⟨_, hmem (Function.update σ l (!s)) hK', ?_, ?_⟩
      · rintro ⟨j, s'⟩ hj hne
        rw [mem_doubledFacet] at hj ⊢
        by_cases hjl : j = l
        · subst hjl
          have h3 : s' ≠ s := fun h => hne (h ▸ rfl)
          right
          simp only [Function.update_self]
          cases s <;> cases s' <;> simp_all
        · simp only [Function.update_of_ne hjl]
          exact hj.imp_left fun h => h1 j h hjl
      · rw [mem_doubledFacet, not_or]
        exact ⟨h2, by simp⟩
    · have h1 := (mem_doubledFacet.1 hv).resolve_left hl
      refine ⟨_, hmem (Function.update σ l (!s)) hK, ?_, ?_⟩
      · rintro ⟨j, s'⟩ hj hne
        rw [mem_doubledFacet] at hj ⊢
        dsimp only at h1 hj ⊢
        by_cases hjl : j = l
        · subst hjl
          exact (hne (Prod.ext rfl ((hj.resolve_left hl).trans h1.symm))).elim
        · simpa only [Function.update_of_ne hjl] using hj
      · rw [mem_doubledFacet, not_or]
        exact ⟨hl, by simp⟩

/-- **The faces.** -/
theorem mem_facesOf_doubledFacets {𝓕 : Finset (Finset ι)} {t : Finset (ι × Bool)} :
    t ∈ facesOf (doubledFacets 𝓕 : Set (Finset (ι × Bool))) ↔
      ∃ K ∈ 𝓕, ∀ l, (l, true) ∈ t → (l, false) ∈ t → l ∈ K := by
  constructor
  · rintro ⟨W, hW, htW⟩
    obtain ⟨⟨K, σ⟩, hK, rfl⟩ := mem_image.1 hW
    refine ⟨K, (mem_product.1 hK).1, fun l h1 h2 => ?_⟩
    rcases mem_doubledFacet.1 (htW h1) with h3 | h3
    · exact h3
    · exact (mem_doubledFacet.1 (htW h2)).resolve_right fun h4 =>
        Bool.false_ne_true (h4.trans h3.symm)
  · rintro ⟨K, hK, h⟩
    refine ⟨doubledFacet K fun l => decide ((l, true) ∈ t), mem_image.2 ⟨(K, _),
      mem_product.2 ⟨hK, mem_univ _⟩, rfl⟩, fun ⟨l, s⟩ hv => mem_doubledFacet.2 ?_⟩
    cases s with
    | true => exact Or.inr (by simpa using hv)
    | false =>
      by_cases h1 : (l, true) ∈ t
      · exact Or.inl (h l h1 hv)
      · exact Or.inr (by simpa using h1)

end Doubled

/-! ### The combinatorial type for a cyclic polytope with three more vertices than its dimension -/

section Alternating

/-- Three numbers in increasing order whose parities alternate. -/
def IsAlternating (a b c : ℕ) : Prop := a < b ∧ b < c ∧ (a + b) % 2 = 1 ∧ (b + c) % 2 = 1

/-- The sets of points `(l, ±)` with `l < 2m + 3` for which three numbers `a < b < c` with
alternating parities do not occur with both signs. -/
def alternatingComplex (m : ℕ) : Set (Finset (Fin (2 * m + 3) × Bool)) :=
  {t | ∃ a b c : Fin (2 * m + 3), IsAlternating a b c ∧
    ∀ x, x = a ∨ x = b ∨ x = c → ¬((x, true) ∈ t ∧ (x, false) ∈ t)}

variable {m : ℕ}

/-- The numbers `x > v` with a parity different from `v` and the numbers `x < v` with the parity of
`v`. -/
def alternatingSet (m : ℕ) (v : Fin (2 * m + 3)) : Finset (Fin (2 * m + 3)) :=
  {x | (v < x ∧ (v + x : ℕ) % 2 = 1) ∨ (x < v ∧ (v + x : ℕ) % 2 = 0)}

theorem mem_alternatingSet {v x : Fin (2 * m + 3)} : x ∈ alternatingSet m v ↔
    ((v : ℕ) < x ∧ (v + x : ℕ) % 2 = 1) ∨ ((x : ℕ) < v ∧ (v + x : ℕ) % 2 = 0) := by
  simp [alternatingSet]

theorem card_alternatingSet (v : Fin (2 * m + 3)) : #(alternatingSet m v) = m + 1 := by
  have h1 : alternatingSet m v = (univ : Finset (Fin (m + 1))).image fun s : Fin (m + 1) =>
      if h : 2 * (s : ℕ) + v % 2 < v then (⟨2 * s + v % 2, by omega⟩ : Fin (2 * m + 3))
      else ⟨2 * s + v % 2 + 1, by omega⟩ := by
    ext x
    rw [mem_alternatingSet, mem_image]
    constructor
    · intro h
      refine ⟨⟨x / 2 - if (v : ℕ) < x ∧ (v : ℕ) % 2 = 1 then 1 else 0, by split_ifs <;> omega⟩,
        mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only
      split_ifs <;> dsimp only <;> omega
    · rintro ⟨s, -, rfl⟩
      split_ifs <;> dsimp only <;> omega
  rw [h1, card_image_of_injective, card_univ, Fintype.card_fin]
  intro s s' h
  dsimp only at h
  apply Fin.ext
  split_ifs at h <;> have h2 := congrArg Fin.val h <;> dsimp only at h2 <;> omega

/-- Every set that is not a face contains both copies of a set `alternatingSet m v`. -/
theorem exists_alternatingSet_subset {t : Finset (Fin (2 * m + 3) × Bool)}
    (ht : t ∉ alternatingComplex m) : ∃ v, alternatingSet m v ×ˢ univ ⊆ t := by
  classical
  have key : ∀ a b c : Fin (2 * m + 3), IsAlternating a b c → ¬((a, true) ∈ t ∧ (a, false) ∈ t) →
      ¬((b, true) ∈ t ∧ (b, false) ∈ t) → (c, true) ∈ t ∧ (c, false) ∈ t := by
    intro a b c habc ha hb
    by_contra hc
    refine ht ⟨a, b, c, habc, ?_⟩
    rintro x (rfl | rfl | rfl) <;> assumption
  suffices H : ∃ v, ∀ x ∈ alternatingSet m v, (x, true) ∈ t ∧ (x, false) ∈ t by
    obtain ⟨v, hv⟩ := H
    refine ⟨v, fun ⟨x, s⟩ hx => ?_⟩
    have := hv x (mem_product.1 hx).1
    cases s
    · exact this.2
    · exact this.1
  set R : Finset (Fin (2 * m + 3)) := {x | ¬((x, true) ∈ t ∧ (x, false) ∈ t)}
  have hR : ∀ x, x ∈ R ↔ ¬((x, true) ∈ t ∧ (x, false) ∈ t) := fun x => by simp [R]
  by_cases hne : R.Nonempty
  swap
  · exact ⟨0, fun x _ => by
      by_contra h
      exact hne ⟨x, (hR x).2 h⟩⟩
  set r := R.min' hne
  have hr : r ∈ R := R.min'_mem hne
  have hmin : ∀ x ∈ R, (r : ℕ) ≤ x := fun x hx => R.min'_le x hx
  by_cases hR' : ({x ∈ R | ((r : ℕ) + (x : ℕ)) % 2 = 1} : Finset (Fin (2 * m + 3))).Nonempty
  · set b := Finset.min' _ hR'
    obtain ⟨hb, hb'⟩ := mem_filter.1 (min'_mem _ hR')
    have hbmin : ∀ x ∈ R, ((r : ℕ) + x) % 2 = 1 → (b : ℕ) ≤ x := fun x hx h =>
      min'_le _ x (mem_filter.2 ⟨hx, h⟩)
    change ((r : ℕ) + b) % 2 = 1 at hb'
    refine ⟨b, fun x hx => ?_⟩
    by_contra h
    have hxR := (hR x).2 h
    rw [mem_alternatingSet] at hx
    have h1 := hmin b hb
    have h2 := hbmin x hxR
    rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine h (key r b x ⟨?_, h3, hb', h4⟩ ((hR r).1 hr) ((hR b).1 hb))
      omega
    · omega
  · refine ⟨r, fun x hx => ?_⟩
    by_contra h
    have hxR := (hR x).2 h
    rw [mem_alternatingSet] at hx
    have h1 := hmin x hxR
    rcases hx with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact hR' ⟨x, mem_filter.2 ⟨hxR, h2⟩⟩
    · omega

theorem alternatingSet_notMem (v : Fin (2 * m + 3)) :
    alternatingSet m v ×ˢ (univ : Finset Bool) ∉ alternatingComplex m := by
  rintro ⟨a, b, c, ⟨h1, h2, h3, h4⟩, h⟩
  have key : ∀ x, x = a ∨ x = b ∨ x = c → x ∉ alternatingSet m v := fun x hx hv =>
    h x hx ⟨mem_product.2 ⟨hv, mem_univ _⟩, mem_product.2 ⟨hv, mem_univ _⟩⟩
  have ha := key a (by simp)
  have hb := key b (by simp)
  have hc := key c (by simp)
  rw [mem_alternatingSet] at ha hb hc
  omega

theorem isNeighborlyOn_alternatingComplex (m : ℕ) (V : Finset (Fin (2 * m + 3) × Bool)) :
    IsNeighborlyOn (2 * m + 1) (alternatingComplex m) V := by
  intro t _ hc
  by_contra ht
  obtain ⟨v, hv⟩ := exists_alternatingSet_subset ht
  have h1 := card_le_card hv
  rw [card_product, card_alternatingSet, card_univ, Fintype.card_bool] at h1
  omega

theorem hasMissingFacesOfCard_alternatingComplex (m : ℕ) (V : Finset (Fin (2 * m + 3) × Bool)) :
    HasMissingFacesOfCard (2 * m + 1) (alternatingComplex m) V := by
  intro t _ ht
  obtain ⟨v, hv⟩ := exists_alternatingSet_subset ht
  refine ⟨_, hv, ?_, alternatingSet_notMem v⟩
  rw [card_product, card_alternatingSet, card_univ, Fintype.card_bool]
  ring

/-- The map of the vertices for the induction: `(2m + 2, -)` is mapped to `(2m + 4, -)`. -/
def alternatingEmbedding (m : ℕ) : Fin (2 * m + 3) × Bool ↪ Fin (2 * (m + 1) + 3) × Bool where
  toFun v := if (v.1 : ℕ) = 2 * m + 2 ∧ v.2 = false then (⟨2 * m + 4, by omega⟩, false)
    else (⟨v.1, by omega⟩, v.2)
  inj' := by
    rintro ⟨a, s⟩ ⟨b, s'⟩ h
    dsimp only at h
    split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h ⊢ <;>
      simp only [Fin.ext_iff] <;> have := a.2 <;> have := b.2
    · exact ⟨by omega, by rw [h1.2, h2.2]⟩
    · omega
    · omega
    · exact h

/-- **The pairs of vertices for the sewing.** -/
theorem exists_isSewable_doubled (m : ℕ) : ∃ Q : List ((Fin (2 * m + 3) × Bool) ×
    (Fin (2 * m + 3) × Bool)), Q.length = 2 * m + 1 ∧ IsSewable Q (alternatingComplex m) univ := by
  induction m with
  | zero =>
    refine ⟨[((0, true), (1, true))], rfl, by simp, isNeighborlyOn_alternatingComplex 0 _,
      fun _ => hasMissingFacesOfCard_alternatingComplex 0 _, ?_⟩
    refine ⟨by simp, 0, 1, 2, ⟨by simp, by simp, by simp, by simp⟩, fun x _ h => ?_⟩
    simpa using h.2
  | succ m ih =>
    obtain ⟨Q, hQ, hS⟩ := ih
    set u : Fin (2 * (m + 1) + 3) := ⟨2 * m + 2, by omega⟩
    set v : Fin (2 * (m + 1) + 3) := ⟨2 * m + 3, by omega⟩
    set w : Fin (2 * (m + 1) + 3) := ⟨2 * m + 4, by omega⟩
    have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
    have hvw : v ≠ w := by simp [v, w, Fin.ext_iff]
    have huw : u ≠ w := by simp [u, w, Fin.ext_iff]
    set f := alternatingEmbedding m
    refine ⟨((v, true), (w, true)) :: ((v, false), (u, false)) ::
      Q.map fun e => (f e.1, f e.2), by simp [hQ]; ring, ?_⟩
    rw [IsSewable, IsSewable]
    simp only [List.length_cons, List.length_map, hQ]
    refine ⟨by simp [hvw], isNeighborlyOn_alternatingComplex (m + 1) _,
      fun _ => hasMissingFacesOfCard_alternatingComplex (m + 1) _, by simp [huv.symm], ?_,
      fun h => absurd h (by rw [Nat.not_odd_iff_even]; exact ⟨m + 1, by ring⟩), ?_⟩
    · -- the link of the first pair
      intro t ht hc
      refine ⟨disjoint_of_subset_left ht sdiff_disjoint, ?_⟩
      by_contra hF
      obtain ⟨x, hx⟩ := exists_alternatingSet_subset hF
      have h1 : #((alternatingSet (m + 1) x ×ˢ (univ : Finset Bool)) \
          {(v, true), (w, true)}) ≤ #t := card_le_card (sdiff_le_iff'.2 hx)
      have h2 : #((alternatingSet (m + 1) x ×ˢ (univ : Finset Bool)) ∩
          {(v, true), (w, true)}) ≤ 1 := by
        rw [card_le_one]
        intro y hy z hz
        rw [mem_inter, mem_product, mem_insert, mem_singleton] at hy hz
        by_contra hyz
        have h3 : v ∈ alternatingSet (m + 1) x ∧ w ∈ alternatingSet (m + 1) x := by
          rcases hy with ⟨⟨hy, -⟩, rfl | rfl⟩ <;> rcases hz with ⟨⟨hz, -⟩, rfl | rfl⟩
          · exact absurd rfl hyz
          · exact ⟨hy, hz⟩
          · exact ⟨hz, hy⟩
          · exact absurd rfl hyz
        rw [mem_alternatingSet, mem_alternatingSet] at h3
        simp only [v, w] at h3
        omega
      have h3 := card_sdiff_add_card_inter (alternatingSet (m + 1) x ×ˢ (univ : Finset Bool))
        {(v, true), (w, true)}
      rw [card_product, card_alternatingSet, card_univ, Fintype.card_bool] at h3
      omega
    · -- the link of the first two pairs
      have hf : ∀ y, f y = if (y.1 : ℕ) = 2 * m + 2 ∧ y.2 = false then (w, false)
          else (⟨y.1, by omega⟩, y.2) := fun _ => rfl
      have hV : ((univ : Finset (Fin (2 * (m + 1) + 3) × Bool)) \ {(v, true), (w, true)}) \
          {(v, false), (u, false)} = univ.map f := by
        ext ⟨x, s⟩
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or, mem_map,
          Prod.mk.injEq, not_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          by_cases hx : (x : ℕ) = 2 * m + 4
          · have hxw : x = w := Fin.ext hx
            have hs : s = false := by
              cases s
              · rfl
              · exact absurd rfl (h2 hxw)
            exact ⟨(⟨2 * m + 2, by omega⟩, false), by rw [hf]; simp [hxw, hs]⟩
          · have hxv : (x : ℕ) ≠ 2 * m + 3 := fun h => by
              have hxv : x = v := Fin.ext h
              cases s
              · exact h3 hxv rfl
              · exact h1 hxv rfl
            refine ⟨(⟨x, by omega⟩, s), ?_⟩
            rw [hf, ite_eq_right]
            rintro ⟨h5, h6⟩
            exact h4 (Fin.ext h5) h6
        · rintro ⟨⟨y, s'⟩, h⟩
          rw [hf] at h
          have hy := y.2
          split_ifs at h with h1 <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
            simp only [u, v, w, Fin.mk.injEq] <;> simp
          refine ⟨⟨by omega, by omega⟩, by omega, fun h2 => ?_⟩
          simpa using fun h3 => h1 ⟨h2, h3⟩
      rw [hV]
      refine hS.map f fun t => ?_
      -- the points that occur in the image
      have hmem : ∀ (x : Fin (2 * (m + 1) + 3)) (s : Bool), (x, s) ∈ t.map f ↔
          (x = w ∧ s = false ∧ (⟨2 * m + 2, by omega⟩, false) ∈ t) ∨
          ∃ h : (x : ℕ) < 2 * m + 3, ¬((x : ℕ) = 2 * m + 2 ∧ s = false) ∧ (⟨x, h⟩, s) ∈ t := by
        intro x s
        rw [mem_map]
        constructor
        · rintro ⟨⟨y, s'⟩, hy, h⟩
          rw [hf] at h
          split_ifs at h with h1 <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
          · obtain ⟨h2, h3⟩ := h1
            dsimp only at h2 h3
            subst h3
            exact Or.inl ⟨rfl, rfl, by convert hy; exact h2.symm⟩
          · exact Or.inr ⟨y.2, h1, hy⟩
        · rintro (⟨rfl, rfl, h⟩ | ⟨h, h1, h2⟩)
          · exact ⟨_, h, by rw [hf]; simp⟩
          · exact ⟨_, h2, by rw [hf, ite_eq_right h1]⟩
      have hdisj : Disjoint (t.map f) {(v, false), (u, false)} ∧
          Disjoint (t.map f ∪ {(v, false), (u, false)}) {(v, true), (w, true)} := by
        have h1 : t.map f ⊆ univ.map f := map_subset_map.2 (subset_univ t)
        rw [← hV] at h1
        refine ⟨disjoint_of_subset_left h1 sdiff_disjoint, disjoint_union_left.2
          ⟨disjoint_of_subset_left (h1.trans sdiff_subset) sdiff_disjoint, ?_⟩⟩
        simp
      rw [mem_link, mem_link, and_iff_right hdisj.1, and_iff_right hdisj.2]
      set t' := t.map f ∪ {(v, false), (u, false)} ∪ {(v, true), (w, true)}
      have hsmall : ∀ (x : Fin (2 * m + 3)) (hx : (x : ℕ) ≤ 2 * m + 1),
          (((⟨x, by omega⟩ : Fin (2 * (m + 1) + 3)), true) ∈ t' ∧
            ((⟨x, by omega⟩ : Fin (2 * (m + 1) + 3)), false) ∈ t') ↔
          ((x, true) ∈ t ∧ (x, false) ∈ t) := by
        intro x hx
        simp only [t', mem_union, hmem, mem_insert, mem_singleton, Prod.mk.injEq, u, v, w,
          Fin.mk.injEq]
        have h1 : (x : ℕ) ≠ 2 * m + 2 := by omega
        have h2 : (x : ℕ) ≠ 2 * m + 3 := by omega
        have h3 : (x : ℕ) ≠ 2 * m + 4 := by omega
        simp [h1, h2, h3]
      have hv' : (v, true) ∈ t' ∧ (v, false) ∈ t' := by simp [t']
      have hu' : (u, true) ∈ t' ∧ (u, false) ∈ t' ↔ (⟨2 * m + 2, by omega⟩, true) ∈ t := by
        simp only [t', mem_union, hmem, mem_insert, mem_singleton, Prod.mk.injEq, u, v, w,
          Fin.mk.injEq]
        simp
      have hw' : (w, true) ∈ t' ∧ (w, false) ∈ t' ↔ (⟨2 * m + 2, by omega⟩, false) ∈ t := by
        simp only [t', mem_union, hmem, mem_insert, mem_singleton, Prod.mk.injEq, u, v, w,
          Fin.mk.injEq]
        simp
      constructor
      · rintro ⟨a, b, c, ⟨h1, h2, h3, h4⟩, h⟩
        have ha := h a (by simp)
        have hb := h b (by simp)
        have hc := h c (by simp)
        have hav : (a : ℕ) ≠ 2 * m + 3 := fun h => ha ((Fin.ext h : a = v) ▸ hv')
        have hbv : (b : ℕ) ≠ 2 * m + 3 := fun h => hb ((Fin.ext h : b = v) ▸ hv')
        have hcv : (c : ℕ) ≠ 2 * m + 3 := fun h => hc ((Fin.ext h : c = v) ▸ hv')
        have hc2 := c.2
        have ha' := (hsmall ⟨a, by omega⟩ (by dsimp only; omega)).not.1 ha
        have hb' := (hsmall ⟨b, by omega⟩ (by dsimp only; omega)).not.1 hb
        by_cases hc3 : (c : ℕ) ≤ 2 * m + 1
        · have hc' := (hsmall ⟨c, by omega⟩ hc3).not.1 hc
          refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          rotate_left 4
          · rintro x (rfl | rfl | rfl)
            exacts [ha', hb', hc']
          all_goals assumption
        · have hc' : ¬((⟨2 * m + 2, by omega⟩, true) ∈ t ∧ (⟨2 * m + 2, by omega⟩, false) ∈ t) := by
            rcases (by omega : (c : ℕ) = 2 * m + 2 ∨ (c : ℕ) = 2 * m + 4) with h5 | h5
            · exact fun h6 => hc ((Fin.ext h5 : c = u) ▸ hu'.2 h6.1)
            · exact fun h6 => hc ((Fin.ext h5 : c = w) ▸ hw'.2 h6.2)
          refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨2 * m + 2, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          rotate_left 4
          · rintro x (rfl | rfl | rfl)
            exacts [ha', hb', hc']
          all_goals dsimp only; omega
      · rintro ⟨a, b, c, ⟨h1, h2, h3, h4⟩, h⟩
        have hc2 := c.2
        have ha := (hsmall a (by omega)).not.2 (h a (by simp))
        have hb := (hsmall b (by omega)).not.2 (h b (by simp))
        have hc := h c (by simp)
        by_cases hc3 : (c : ℕ) ≤ 2 * m + 1
        · refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
          rotate_left 4
          · rintro x (rfl | rfl | rfl)
            exacts [ha, hb, (hsmall c hc3).not.2 hc]
          all_goals assumption
        · have hc4 : c = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hc4] at hc
          by_cases h5 : ((⟨2 * m + 2, by omega⟩ : Fin (2 * m + 3)), true) ∈ t
          · have hc' := hw'.not.2 fun h6 => hc ⟨h5, h6⟩
            refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, w, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
            rotate_left 4
            · rintro x (rfl | rfl | rfl)
              exacts [ha, hb, hc']
            all_goals simp only [w]; omega
          · have hc' := hu'.not.2 h5
            refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, u, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
            rotate_left 4
            · rintro x (rfl | rfl | rfl)
              exacts [ha, hb, hc']
            all_goals simp only [u]; omega

end Alternating

end TopComb.NearlyNeighborly
