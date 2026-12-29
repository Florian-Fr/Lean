module

public import TopComb.LinkInequalities.NonedgeGraphs
public import TopComb.LinkInequalities.NonedgeShellings
public import TopComb.MissingFaces.FlagSpheres

/-!
# The sum of the h-polynomials of the vertex links

Let `P` be a flag simplicial polytope of dimension `D` with `n` vertices.

* `TopComb.LinkInequalities.coeff_sum_link_le_of_isFlag`: **the h-polynomials of the boundary
  complex and of the links of its vertices satisfy `(1 + X) ∑ v, h(link v) ≤ n h(∂P)`**, coefficient
  by coefficient;
* `TopComb.LinkInequalities.sum_link_eq_iff_of_isFlag`: **equality holds if and only if the boundary
  complex is the boundary complex of a crosspolytope**;
* `TopComb.LinkInequalities.hNumber_le_of_isFlag`: **the h-numbers satisfy
  `(D - i + 1) h (i - 1) + (i + 1) h (i + 1) ≤ h 1 * h i`** for `i ≥ 1`.

The same results hold for balanced simplicial polytopes, whose vertices can be colored with `D`
colors such that the vertices of each edge have different colors: `coeff_sum_link_le_of_coloring`,
`sum_link_eq_iff_of_coloring` and `hNumber_le_of_coloring`.

In both cases there is a permutation `τ` of the vertices such that `v` and `τ v` span no edge, and
the inequality is the sum of the inequalities `h(link v) + X h(link (τ v)) ≤ h(∂P)`.

## References

* M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727, Theorem 1.6,
  Corollary 1.8 and Section 5.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Polytope
  TopComb.FaceNumbers TopComb.Polytopes TopComb.MissingFaces Polynomial

namespace TopComb.LinkInequalities

/-! ### Boundary complexes of crosspolytopes -/

section CrossPolytopes

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The complex is isomorphic to the boundary complex of the `n`-dimensional **crosspolytope**: its
vertices are `n` pairs of opposite vertices, and a nonempty set of vertices is a face if it contains
no pair of opposite vertices. -/
def IsCrossPolytopeBoundary (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∃ f : Fin n × Fin 2 → ι, Function.Injective f ∧
    ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ s ∈ crossPolytopeBoundary n, s.image f = σ

/-- Let `τ` be a permutation of the vertices of a complex with adjacent facets such that no vertex
`v` spans an edge with `τ v`. Every facet contains `v` or `τ v` for all `v` if and only if the
complex is the boundary complex of a crosspolytope. -/
theorem forall_mem_or_mem_iff_isCrossPolytopeBoundary (hK : HasAdjacentFacets K d) (hne : K ≠ ⊥)
    {τ : Equiv.Perm (Vertex K)} (hτ : ∀ v, (nonedgeGraph K).Adj v (τ v)) :
    (∀ v, ∀ σ ∈ K, #σ = d + 1 → (τ v).1 ∈ σ ∨ v.1 ∈ σ) ↔ IsCrossPolytopeBoundary K (d + 1) := by
  have hpair : ∀ v, ∀ σ ∈ K, v.1 ∈ σ → (τ v).1 ∉ σ := fun v σ hσ h1 h2 =>
    (hτ v).2 ((K.isRelLowerSet_faces hσ).2 (insert_subset h1 (singleton_subset_iff.2 h2))
      (insert_nonempty _ _))
  constructor
  · intro h
    -- another facet that contains the opposite vertex
    have hex : ∀ σ ∈ K, #σ = d + 1 → ∀ v ∈ σ, ∃ ρ ∈ K, #ρ = d + 1 ∧ v ∉ ρ ∧
        ∀ w ∈ σ, w ≠ v → w ∈ ρ := fun σ hσ hc v hv => by
      obtain ⟨ρ, hρ, hρc, hne, hr⟩ := hK.exists_adjacent σ hσ hc v hv
      refine ⟨ρ, hρ, hρc, fun h => hne (eq_of_subset_of_card_le (fun w hw => ?_)
        (by rw [hc, hρc])).symm, hr⟩
      by_cases hwv : w = v
      · exact hwv ▸ h
      · exact hr w hw hwv
    have hinv : ∀ v, τ (τ v) = v := fun v => by
      by_contra hv
      obtain ⟨σ, hσ, hvσ, hσc⟩ := isPure_iff.1 hK.isPure _ v.2
      rw [singleton_subset_iff] at hvσ
      have h1 : (τ (τ v)).1 ∈ σ := (h (τ v) σ hσ hσc).resolve_right (hpair v σ hσ hvσ)
      obtain ⟨ρ, hρ, hρc, h2, hr⟩ := hex σ hσ hσc v.1 hvσ
      have h3 := hr _ h1 fun h => hv (Subtype.ext h)
      exact hpair (τ v) ρ hρ ((h v ρ hρ hρc).resolve_right h2) h3
    have hface : ∀ s : Finset ι, s.Nonempty → (∀ x ∈ s, {x} ∈ K) →
        (∀ v : Vertex K, v.1 ∈ s → (τ v).1 ∉ s) → s ∈ K := by
      intro s hs hsK hsτ
      obtain ⟨σ₀, hσ₀⟩ := exists_mem_of_ne_bot hne
      obtain ⟨σ₁, hσ₁, -, hσ₁c⟩ := isPure_iff.1 hK.isPure _ hσ₀
      -- a facet with the least number of vertices of `s` outside
      have hex' : ∃ n, ∃ σ ∈ K, #σ = d + 1 ∧ #(s \ σ) = n := ⟨_, σ₁, hσ₁, hσ₁c, rfl⟩
      classical
      obtain ⟨σ, hσ, hσc, hn⟩ := Nat.find_spec hex'
      suffices h : s ⊆ σ from (K.isRelLowerSet_faces hσ).2 h hs
      by_contra hsσ
      obtain ⟨x, hx, hxσ⟩ := not_subset.1 hsσ
      have h1 := (h ⟨x, hsK x hx⟩ σ hσ hσc).resolve_right hxσ
      obtain ⟨ρ, hρ, hρc, h2, hr⟩ := hex σ hσ hσc _ h1
      have h3 : x ∈ ρ := (h ⟨x, hsK x hx⟩ ρ hρ hρc).resolve_left h2
      have h4 : s \ ρ ⊂ s \ σ := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun h' => ?_⟩
        · obtain ⟨hys, hyρ⟩ := mem_sdiff.1 hy
          refine mem_sdiff.2 ⟨hys, fun hyσ => hyρ (hr y hyσ fun h' => ?_)⟩
          exact hsτ ⟨x, hsK x hx⟩ hx (h' ▸ hys)
        · exact (mem_sdiff.1 (h' ▸ mem_sdiff.2 ⟨hx, hxσ⟩ : x ∈ s \ ρ)).2 h3
      exact Nat.find_min hex' (m := #(s \ ρ)) (by rw [← hn]; exact card_lt_card h4)
        ⟨ρ, hρ, hρc, rfl⟩
    -- the pairs of opposite vertices
    obtain ⟨σ₀, hσ₀⟩ := exists_mem_of_ne_bot hne
    obtain ⟨σ, hσ, -, hσc⟩ := isPure_iff.1 hK.isPure _ hσ₀
    have hσv : ∀ x : σ, {x.1} ∈ K := fun x =>
      (K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.2 x.2) (singleton_nonempty _)
    let e : Fin (d + 1) ≃ σ := (σ.equivFinOfCardEq hσc).symm
    let g : Fin (d + 1) → Vertex K := fun i => ⟨(e i).1, hσv _⟩
    have hg : Function.Injective g := fun i j h =>
      e.injective (Subtype.ext (congrArg (fun v : Vertex K => v.1) h))
    have hgσ : ∀ i, (g i).1 ∈ σ := fun i => (e i).2
    let f : Fin (d + 1) × Fin 2 → Vertex K := fun p => if p.2 = 0 then g p.1 else τ (g p.1)
    have hf0 : ∀ i, f (i, 0) = g i := fun i => rfl
    have hf1 : ∀ i, f (i, 1) = τ (g i) := fun i => rfl
    have hgτ : ∀ i j, g i ≠ τ (g j) := fun i j h =>
      hpair (g j) σ hσ (hgσ j) (h ▸ hgσ i)
    have hfinj : Function.Injective f := by
      rintro ⟨i, x⟩ ⟨j, y⟩ h
      fin_cases x <;> fin_cases y
      · exact Prod.ext (hg h) rfl
      · exact absurd h (hgτ i j)
      · exact absurd h.symm (hgτ j i)
      · exact Prod.ext (hg (τ.injective h)) rfl
    have hsurj : ∀ v, ∃ p, f p = v := fun v => by
      rcases h v σ hσ hσc with h1 | h1
      · refine ⟨(e.symm ⟨_, h1⟩, 1), ?_⟩
        rw [hf1]
        have : g (e.symm ⟨_, h1⟩) = τ v := Subtype.ext (by simp [g])
        rw [this, hinv]
      · exact ⟨(e.symm ⟨_, h1⟩, 0), Subtype.ext (by simp [f, g])⟩
    have hopp : ∀ p, τ (f p) = f (p.1, p.2 + 1) := by
      rintro ⟨i, x⟩
      fin_cases x
      · rfl
      · exact hinv _
    refine ⟨fun p => (f p).1, Subtype.val_injective.comp hfinj, fun ρ => ⟨fun hρ => ?_, ?_⟩⟩
    · refine ⟨(K.isRelLowerSet_faces hρ).1, univ.filter fun p => (f p).1 ∈ ρ, fun i => ?_, ?_⟩
      · by_contra hcon
        push Not at hcon
        exact hpair (g i) ρ hρ (mem_filter.1 (hcon 0)).2 (mem_filter.1 (hcon 1)).2
      · ext x
        simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact hp
        · intro hx
          obtain ⟨p, hp⟩ := hsurj ⟨x, (K.isRelLowerSet_faces hρ).2 (singleton_subset_iff.2 hx)
            (singleton_nonempty _)⟩
          exact ⟨p, by rwa [hp], by rw [hp]⟩
    · rintro ⟨hne, s, hs, rfl⟩
      refine hface _ hne (fun x hx => ?_) fun v hv hv' => ?_
      · obtain ⟨p, -, rfl⟩ := mem_image.1 hx
        exact (f p).2
      · obtain ⟨p, hp, hpv⟩ := mem_image.1 hv
        obtain rfl : f p = v := Subtype.ext hpv
        rw [hopp] at hv'
        obtain ⟨q, hq, hqp⟩ := mem_image.1 hv'
        obtain rfl := hfinj (Subtype.ext hqp)
        obtain ⟨x, hx⟩ := hs p.1
        obtain ⟨i, y⟩ := p
        fin_cases x <;> fin_cases y <;> simp_all
  · rintro ⟨f, hf, hfK⟩ v σ hσ hσc
    have hvert : ∀ w : Vertex K, ∃ p, f p = w.1 := fun w => by
      obtain ⟨-, s, -, hs⟩ := (hfK _).1 w.2
      obtain ⟨p, -, hp⟩ := mem_image.1 (hs ▸ mem_singleton_self w.1)
      exact ⟨p, hp⟩
    obtain ⟨⟨i, x⟩, hp⟩ := hvert v
    obtain ⟨⟨j, y⟩, hq⟩ := hvert (τ v)
    have hij : i = j := by
      by_contra hij
      refine (hτ v).2 ((hfK _).2 ⟨insert_nonempty _ _, {(i, x), (j, y)}, fun k => ?_, by
        rw [image_insert, image_singleton, hp, hq]⟩)
      by_contra hcon
      push Not at hcon
      have h0 := hcon 0
      have h1 := hcon 1
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact zero_ne_one (h0.2.trans h1.2.symm)
      · exact hij (h0.1.symm.trans h1.1)
      · exact hij (h1.1.symm.trans h0.1)
      · exact zero_ne_one (h0.2.trans h1.2.symm)
    subst hij
    have hxy : x ≠ y := fun h => (hτ v).1 (Subtype.ext (by rw [← hp, ← hq, h]))
    obtain ⟨-, s, hs, rfl⟩ := (hfK σ).1 hσ
    rw [card_image_of_injective _ hf] at hσc
    have h1 : Set.InjOn Prod.fst (s : Set (Fin (d + 1) × Fin 2)) := by
      rintro ⟨k, a⟩ ha ⟨k', b⟩ hb h
      obtain rfl : k = k' := h
      by_contra hab
      obtain ⟨z, hz⟩ := hs k
      have hab' : a ≠ b := fun h => hab (h ▸ rfl)
      have : z = a ∨ z = b := by omega
      rcases this with rfl | rfl
      · exact hz ha
      · exact hz hb
    have h2 : s.image Prod.fst = univ := (card_eq_iff_eq_univ _).1 (by
      rw [card_image_of_injOn h1, hσc, Fintype.card_fin])
    obtain ⟨⟨k, a⟩, ha, hk⟩ := mem_image.1 (h2 ▸ mem_univ i)
    obtain rfl : k = i := hk
    rw [← hp, ← hq, hf.mem_finset_image, hf.mem_finset_image]
    have : a = x ∨ a = y := by omega
    rcases this with rfl | rfl
    · exact .inr ha
    · exact .inl ha

end CrossPolytopes

/-! ### The sum over the vertices -/

section Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {P : Set E} {d : ℕ}

omit [DecidableEq E] in
/-- Sums over the vertices of the boundary complex and over the vertices of the polytope. -/
theorem sum_vertex_eq {M : Type*} [AddCommMonoid M] (hP : Convex.IsPolytope P)
    (hd : 1 ≤ Convex.affineDim P) [Fintype (Vertex (boundaryComplex P))] (g : E → M) :
    ∑ v : Vertex (boundaryComplex P), g v.1 = ∑ v ∈ hP.extremePoints_finite.toFinset, g v :=
  Finset.sum_subtype _ (fun v => by
    rw [Set.Finite.mem_toFinset, singleton_mem_boundaryComplex_iff hP hd]) g |>.symm

/-- The sum over the vertices is a sum over the pairs `v`, `τ v` for each permutation `τ`. -/
private theorem one_add_X_mul_sum (hP : Convex.IsPolytope P) (hd : Convex.affineDim P = d + 1)
    [Fintype (Vertex (boundaryComplex P))] (τ : Equiv.Perm (Vertex (boundaryComplex P))) :
    (1 + Polynomial.X) * ∑ v ∈ hP.extremePoints_finite.toFinset,
        (link (boundaryComplex P) {v}).hPolynomial d =
      ∑ v : Vertex (boundaryComplex P), ((link (boundaryComplex P) {v.1}).hPolynomial d +
        Polynomial.X * (link (boundaryComplex P) {(τ v).1}).hPolynomial d) := by
  rw [← sum_vertex_eq hP (by omega), Finset.sum_add_distrib, ← Finset.mul_sum,
    Equiv.sum_comp τ fun v => (link (boundaryComplex P) {v.1}).hPolynomial d]
  ring

omit [DecidableEq E] in
private theorem ncard_mul (hP : Convex.IsPolytope P) (hd : Convex.affineDim P = d + 1)
    [Fintype (Vertex (boundaryComplex P))] (p : ℤ[X]) :
    ((P.extremePoints ℝ).ncard : ℤ[X]) * p = ∑ _v : Vertex (boundaryComplex P), p := by
  rw [sum_vertex_eq hP (by omega) fun _ => p, sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card _ hP.extremePoints_finite]

/-- The inequality for the sum of the h-polynomials of the vertex links, for a simplicial polytope
with a permutation of the vertices such that no vertex spans an edge with its image. -/
theorem coeff_sum_link_le_of_perm (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) {τ : Equiv.Perm (Vertex (boundaryComplex P))}
    (hτ : ∀ v, (nonedgeGraph (boundaryComplex P)).Adj v (τ v)) (k : ℕ) :
    ((1 + Polynomial.X) * ∑ v ∈ hP.extremePoints_finite.toFinset,
      (link (boundaryComplex P) {v}).hPolynomial d).coeff k ≤
        ((P.extremePoints ℝ).ncard * (boundaryComplex P).hPolynomial (d + 1)).coeff k := by
  have := finite_vertex (finite_boundaryComplex hP)
  have := Fintype.ofFinite (Vertex (boundaryComplex P))
  rw [one_add_X_mul_sum hP hd τ, ncard_mul hP hd, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_le_sum fun v _ => coeff_link_add_link_le hP hsimp hd (τ v).2 v.2 ?_ k
  rw [pair_comm]
  exact (hτ v).2

/-- The equality case of the inequality for the sum of the h-polynomials of the vertex links, for a
simplicial polytope with a permutation of the vertices such that no vertex spans an edge with its
image. -/
theorem sum_link_eq_iff_of_perm (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) {τ : Equiv.Perm (Vertex (boundaryComplex P))}
    (hτ : ∀ v, (nonedgeGraph (boundaryComplex P)).Adj v (τ v)) :
    (1 + Polynomial.X) * ∑ v ∈ hP.extremePoints_finite.toFinset,
      (link (boundaryComplex P) {v}).hPolynomial d =
        ((P.extremePoints ℝ).ncard : ℤ[X]) * (boundaryComplex P).hPolynomial (d + 1) ↔
      IsCrossPolytopeBoundary (boundaryComplex P) (d + 1) := by
  have := finite_vertex (finite_boundaryComplex hP)
  have := Fintype.ofFinite (Vertex (boundaryComplex P))
  have hτ' : ∀ v, {(τ v).1, v.1} ∉ boundaryComplex P := fun v => by
    rw [pair_comm]
    exact (hτ v).2
  rw [← forall_mem_or_mem_iff_isCrossPolytopeBoundary
    (hasAdjacentFacets_boundaryComplex hP hsimp hd) (boundaryComplex_ne_bot hP hsimp hd) hτ,
    one_add_X_mul_sum hP hd τ, ncard_mul hP hd]
  have h1 : ∀ v, (link (boundaryComplex P) {v.1}).hPolynomial d +
      Polynomial.X * (link (boundaryComplex P) {(τ v).1}).hPolynomial d =
        (boundaryComplex P).hPolynomial (d + 1) ↔
      ∀ σ ∈ boundaryComplex P, #σ = d + 1 → (τ v).1 ∈ σ ∨ v.1 ∈ σ := fun v =>
    link_add_link_eq_iff hP hsimp hd (τ v).2 v.2 (hτ' v)
  refine ⟨fun h v => (h1 v).1 (AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)), fun h =>
    Finset.sum_congr rfl fun v _ => (h1 v).2 (h v)⟩
  have h2 := congrArg (fun p : ℤ[X] => p.coeff k) h
  simp only [Polynomial.finsetSum_coeff] at h2
  exact (Finset.sum_eq_sum_iff_of_le fun v _ =>
    coeff_link_add_link_le hP hsimp hd (τ v).2 v.2 (hτ' v) k).1 h2 v (mem_univ v)

/-- **The h-numbers** of a simplicial polytope with a permutation of the vertices such that no
vertex spans an edge with its image. -/
theorem hNumber_le_of_perm (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) {τ : Equiv.Perm (Vertex (boundaryComplex P))}
    (hτ : ∀ v, (nonedgeGraph (boundaryComplex P)).Adj v (τ v)) {i : ℕ} (hi : 1 ≤ i) :
    (d + 1 - i + 1) * (boundaryComplex P).hNumber (d + 1) (i - 1) +
      (i + 1) * (boundaryComplex P).hNumber (d + 1) (i + 1) ≤
        (boundaryComplex P).hNumber (d + 1) 1 * (boundaryComplex P).hNumber (d + 1) i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 := coeff_sum_link_le_of_perm hP hsimp hd hτ (i + 1)
  have h2 : ∀ k, (∑ v ∈ hP.extremePoints_finite.toFinset,
      (link (boundaryComplex P) {v}).hPolynomial d).coeff k =
        (k + 1) * (boundaryComplex P).hNumber (d + 1) (k + 1) +
          (d + 1 - k) * (boundaryComplex P).hNumber (d + 1) k := fun k => by
    rw [Polynomial.finsetSum_coeff, ← sum_hNumber_link_boundaryComplex hP (by omega) d k]
    exact Finset.sum_congr rfl fun v _ => coeff_hPolynomial _ _ _
  have h3 : ((boundaryComplex P).faceCount 0 : ℤ) = (P.extremePoints ℝ).ncard := by
    rw [← Rigidity.card_toFinset_vertices (finite_boundaryComplex hP),
      Set.ncard_eq_toFinset_card _ hP.extremePoints_finite]
    congr 2
    ext v
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Rigidity.mem_vertices,
      singleton_mem_boundaryComplex_iff hP (by omega)]
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, h2, h2,
    Polynomial.coeff_natCast_mul, coeff_hPolynomial] at h1
  rw [hNumber_one (by omega : 1 ≤ d + 1), h3, Nat.add_sub_cancel]
  push_cast at h1 ⊢
  linarith

/-! ### Flag polytopes and balanced polytopes -/

/-- **The h-polynomials of the vertex links of a flag polytope.** Let `P` be a simplicial polytope
of dimension `d + 1` with `n` vertices whose boundary complex `∂P` is a flag complex. Then
`(1 + X) ∑ v, h(link v) ≤ n h(∂P)` holds for each coefficient. This is Theorem 1.6 in
M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727; for equality see
`TopComb.LinkInequalities.sum_link_eq_iff_of_isFlag`. -/
theorem coeff_sum_link_le_of_isFlag (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) (hflag : (boundaryComplex P).IsFlag) (k : ℕ) :
    ((1 + Polynomial.X) * ∑ v ∈ hP.extremePoints_finite.toFinset,
      (link (boundaryComplex P) {v}).hPolynomial d).coeff k ≤
        ((P.extremePoints ℝ).ncard * (boundaryComplex P).hPolynomial (d + 1)).coeff k :=
  have ⟨_, hτ⟩ := (hasAdjacentFacets_boundaryComplex hP hsimp hd).exists_perm_of_isFlag hflag
    (finite_boundaryComplex hP)
  coeff_sum_link_le_of_perm hP hsimp hd hτ k

/-- **Equality holds only for crosspolytopes.** For a simplicial polytope `P` of dimension `d + 1`
with `n` vertices whose boundary complex `∂P` is a flag complex, `(1 + X) ∑ v, h(link v) = n h(∂P)`
holds if and only if `∂P` is isomorphic to the boundary complex of the crosspolytope. This is the
second part of Theorem 1.6 in M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*,
arXiv:1908.08727. -/
theorem sum_link_eq_iff_of_isFlag (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) (hflag : (boundaryComplex P).IsFlag) :
    (1 + Polynomial.X) * ∑ v ∈ hP.extremePoints_finite.toFinset,
      (link (boundaryComplex P) {v}).hPolynomial d =
        ((P.extremePoints ℝ).ncard : ℤ[X]) * (boundaryComplex P).hPolynomial (d + 1) ↔
      IsCrossPolytopeBoundary (boundaryComplex P) (d + 1) :=
  have ⟨_, hτ⟩ := (hasAdjacentFacets_boundaryComplex hP hsimp hd).exists_perm_of_isFlag hflag
    (finite_boundaryComplex hP)
  sum_link_eq_iff_of_perm hP hsimp hd hτ

/-- **The h-vector of a flag polytope.** The h-numbers of the boundary complex of a flag simplicial
polytope of dimension `D = d + 1` satisfy `(D - i + 1) h (i - 1) + (i + 1) h (i + 1) ≤ h 1 * h i`
for `i ≥ 1`. For `i = 0` and `h (-1) = 0` both sides are equal to `h 1`. This is Corollary 1.8 in
M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727. -/
theorem hNumber_le_of_isFlag (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) (hflag : (boundaryComplex P).IsFlag) {i : ℕ} (hi : 1 ≤ i) :
    (d + 1 - i + 1) * (boundaryComplex P).hNumber (d + 1) (i - 1) +
      (i + 1) * (boundaryComplex P).hNumber (d + 1) (i + 1) ≤
        (boundaryComplex P).hNumber (d + 1) 1 * (boundaryComplex P).hNumber (d + 1) i :=
  have ⟨_, hτ⟩ := (hasAdjacentFacets_boundaryComplex hP hsimp hd).exists_perm_of_isFlag hflag
    (finite_boundaryComplex hP)
  hNumber_le_of_perm hP hsimp hd hτ hi

/-- **The h-polynomials of the vertex links of a balanced polytope.** Let `P` be a simplicial
polytope of dimension `d + 1` with `n` vertices that are colored with `d + 1` colors such that the
vertices of each face have different colors. Then `(1 + X) ∑ v, h(link v) ≤ n h(∂P)` holds for each
coefficient. This is in Section 5 of M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*,
arXiv:1908.08727. -/
theorem coeff_sum_link_le_of_coloring (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) {t : E → Fin (d + 1)}
    (ht : ∀ σ ∈ boundaryComplex P, Set.InjOn t (σ : Set E)) (k : ℕ) :
    ((1 + Polynomial.X) * ∑ v ∈ hP.extremePoints_finite.toFinset,
      (link (boundaryComplex P) {v}).hPolynomial d).coeff k ≤
        ((P.extremePoints ℝ).ncard * (boundaryComplex P).hPolynomial (d + 1)).coeff k :=
  have ⟨_, hτ⟩ := (hasAdjacentFacets_boundaryComplex hP hsimp hd).exists_perm_of_coloring
    (finite_boundaryComplex hP) ht
  coeff_sum_link_le_of_perm hP hsimp hd hτ k

/-- For a balanced simplicial polytope of dimension `d + 1` with `n` vertices,
`(1 + X) ∑ v, h(link v) = n h(∂P)` holds if and only if the boundary complex is isomorphic to that
of the crosspolytope. -/
theorem sum_link_eq_iff_of_coloring (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) {t : E → Fin (d + 1)}
    (ht : ∀ σ ∈ boundaryComplex P, Set.InjOn t (σ : Set E)) :
    (1 + Polynomial.X) * ∑ v ∈ hP.extremePoints_finite.toFinset,
      (link (boundaryComplex P) {v}).hPolynomial d =
        ((P.extremePoints ℝ).ncard : ℤ[X]) * (boundaryComplex P).hPolynomial (d + 1) ↔
      IsCrossPolytopeBoundary (boundaryComplex P) (d + 1) :=
  have ⟨_, hτ⟩ := (hasAdjacentFacets_boundaryComplex hP hsimp hd).exists_perm_of_coloring
    (finite_boundaryComplex hP) ht
  sum_link_eq_iff_of_perm hP hsimp hd hτ

/-- **The h-vector of a balanced polytope.** The h-numbers of the boundary complex of a balanced
simplicial polytope of dimension `D = d + 1` satisfy
`(D - i + 1) h (i - 1) + (i + 1) h (i + 1) ≤ h 1 * h i` for `i ≥ 1`. This is in Section 5 of
M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727. -/
theorem hNumber_le_of_coloring (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) {t : E → Fin (d + 1)}
    (ht : ∀ σ ∈ boundaryComplex P, Set.InjOn t (σ : Set E)) {i : ℕ} (hi : 1 ≤ i) :
    (d + 1 - i + 1) * (boundaryComplex P).hNumber (d + 1) (i - 1) +
      (i + 1) * (boundaryComplex P).hNumber (d + 1) (i + 1) ≤
        (boundaryComplex P).hNumber (d + 1) 1 * (boundaryComplex P).hNumber (d + 1) i :=
  have ⟨_, hτ⟩ := (hasAdjacentFacets_boundaryComplex hP hsimp hd).exists_perm_of_coloring
    (finite_boundaryComplex hP) ht
  hNumber_le_of_perm hP hsimp hd hτ hi

end Polytope

end TopComb.LinkInequalities
