module

public import TopComb.MissingFaces.Overview
public import Mathlib.Data.ZMod.Basic

/-!
# Face numbers of flag homology spheres and the number of edges

A complex `S` is a homology sphere of dimension `d` over the integers if the link of every face `σ`,
including the empty face, has the reduced homology of the sphere of dimension `d - |σ|`. It is flag
if all its missing faces have two vertices. For `n ≥ 2 d + 2` the flag sphere `S(1, d, n)` is the
join of the boundary of the `(d - 1)`-dimensional cross-polytope and a polygon with
`n - 2 (d - 1)` vertices.

* `TopComb.MissingFaces.IsHomologySphere d S`, `TopComb.MissingFaces.flagSphere d n`: the
  definitions;
* `TopComb.MissingFaces.faceNumber_flagSphere`: the face numbers of `S(1, d, n)`;
* `TopComb.MissingFaces.faceNumber_flagSphere_le_of_edges`: if every flag homology sphere of
  dimension `d` with `n` vertices has at least as many edges as `S(1, d, n)`, for all `d` and `n`,
  then it has at least as many faces of every dimension.

The last result is a proposition of E. Nevo, *Remarks on missing faces and generalized lower bounds
on face numbers* (arXiv:0810.5487). The proof is the reduction of P. McMullen, M. Perles and
D. Walkup: `(k + 2) f_{k + 1}(S)` is the sum of the `f_k` of the links of the vertices.
-/

@[expose] public section

open Finset Polynomial TopComb.SetChain TopComb.Leray

namespace TopComb.MissingFaces

/-! ### Joins -/

section Join

variable {α β : Type*}

/-- The join of two complexes on disjoint vertex sets. -/
def joinFaces (S : Set (Finset α)) (T : Set (Finset β)) : Set (Finset (α ⊕ β)) :=
  {s | s.toLeft ∈ S ∧ s.toRight ∈ T}

theorem faceNumber_joinFaces (F : Finset (Finset α)) (G : Finset (Finset β)) (j : ℕ) :
    faceNumber (joinFaces (F : Set (Finset α)) (G : Set (Finset β))) j =
      (facePoly F * facePoly G).coeff (j + 1) := by
  classical
  have h : joinFaces (F : Set (Finset α)) (G : Set (Finset β)) =
      ((F ×ˢ G).image fun p => p.1.disjSum p.2 : Finset (Finset (α ⊕ β))) := by
    ext s
    simp only [joinFaces, mem_coe, coe_image, Set.mem_image, mem_product, Prod.exists]
    constructor
    · exact fun h => ⟨_, _, h, toLeft_disjSum_toRight⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨by rwa [toLeft_disjSum], by rwa [toRight_disjSum]⟩
  rw [h, faceNumber_coe]
  have hp : facePoly ((F ×ˢ G).image fun p => p.1.disjSum p.2) = facePoly F * facePoly G := by
    rw [facePoly, sum_image, facePoly, facePoly, sum_mul_sum, ← sum_product']
    · exact Finset.sum_congr rfl fun p _ => by rw [card_disjSum, pow_add]
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨h1, h2⟩ := disjSum_inj.mp h
    exact Prod.ext h1 h2
  rw [hp]

end Join

/-! ### The flag spheres `S(1, d, n)` -/

/-- The boundary of the `e`-dimensional cross-polytope: the vertices are the pairs `(k, x)` with
`k < e` and `x < 2`, and a set of vertices is a face if it does not contain both `(k, 0)` and
`(k, 1)` for any `k`. -/
def crossPolytopeBoundary (e : ℕ) : Set (Finset (Fin e × Fin 2)) := {s | ∀ k, ∃ x, (k, x) ∉ s}

/-- The polygon with the vertices `ZMod m` and the edges `{y, y + 1}`. -/
def polygon (m : ℕ) : Set (Finset (ZMod m)) := {s | ∃ y, s ⊆ {y, y + 1}}

/-- The flag sphere `S(1, d, n)` of E. Nevo (arXiv:0810.5487) for `d ≥ 1` and `n ≥ 2 d + 2`: the
join of `d - 1` copies of the boundary of the `1`-simplex and a polygon with `n - 2 (d - 1)`
vertices. -/
def flagSphere (d n : ℕ) : Set (Finset (Fin (d - 1) × Fin 2 ⊕ ZMod (n - 2 * (d - 1)))) :=
  joinFaces (crossPolytopeBoundary (d - 1)) (polygon (n - 2 * (d - 1)))

/-- The face polynomial of the boundary of the cross-polytope is `(1 + 2 X) ^ e`. -/
theorem exists_facePoly_crossPolytopeBoundary (e : ℕ) : ∃ F : Finset (Finset (Fin e × Fin 2)),
    (F : Set (Finset (Fin e × Fin 2))) = crossPolytopeBoundary e ∧
      facePoly F = (1 + 2 * X) ^ e := by
  classical
  refine ⟨univ.filter fun s => ∀ k, ∃ x, (k, x) ∉ s, ?_, ?_⟩
  · ext s
    rw [mem_coe, mem_filter, and_iff_right (mem_univ s)]
    rfl
  let _ : LinearOrder (Fin e × Fin (1 + 1) ⊕ Fin (0 + 1)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  have h2 : boundaryPoly (1 + 1) = 1 + 2 * X := by
    simp [boundaryPoly, sum_range_succ, nsmul_eq_mul]
  have h := facePoly_blocks (i := 1) (q := e) (r := 0)
  rw [h2, show boundaryPoly (0 + 1) = 1 from boundaryPoly_one, mul_one] at h
  rw [← h]
  have hinj : Function.Injective fun s : Finset (Fin e × Fin 2) =>
      s.map (Function.Embedding.inl (β := Fin (0 + 1))) := Finset.map_injective _
  rw [facePoly, facePoly]
  refine Finset.sum_bij (fun s _ => s.map Function.Embedding.inl) ?_ (fun _ _ _ _ h => hinj h) ?_
    fun s _ => by rw [card_map]
  · intro s hs
    rw [← mem_coe, coe_boundaryJoin_blocks]
    refine ⟨fun k => ?_, 0, by simp⟩
    obtain ⟨x, hx⟩ := (mem_filter.mp hs).2 k
    exact ⟨x, by simpa using hx⟩
  · intro t ht
    rw [← mem_coe, coe_boundaryJoin_blocks] at ht
    obtain ⟨h1, y, hy⟩ := ht
    refine ⟨t.toLeft, mem_filter.mpr ⟨mem_univ _, fun k => ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := h1 k
      exact ⟨x, by rwa [mem_toLeft]⟩
    · ext v
      rcases v with p | z
      · simp
      · have : z = y := Fin.ext (by omega)
        simp [this, hy]

/-- The face polynomial of a polygon with `m ≥ 3` vertices is `1 + m X + m X ^ 2`. -/
theorem exists_facePoly_polygon {m : ℕ} (hm : 3 ≤ m) : ∃ G : Finset (Finset (ZMod m)),
    (G : Set (Finset (ZMod m))) = polygon m ∧
      facePoly G = 1 + (m : ℕ[X]) * X + (m : ℕ[X]) * X ^ 2 := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have h2 : (2 : ZMod m) ≠ 0 := fun h => by
    have h' : ((2 : ℕ) : ZMod m) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 m).mp h')
    omega
  have hne : ∀ y : ZMod m, y ≠ y + 1 := fun y h => one_ne_zero (left_eq_add.mp h)
  let E : Finset (Finset (ZMod m)) := univ.image fun y => {y, y + 1}
  let V : Finset (Finset (ZMod m)) := univ.image singleton
  have hEc : ∀ s ∈ E, #s = 2 := fun s hs => by
    obtain ⟨y, -, rfl⟩ := mem_image.mp hs
    exact card_pair (hne y)
  have hVc : ∀ s ∈ V, #s = 1 := fun s hs => by
    obtain ⟨y, -, rfl⟩ := mem_image.mp hs
    exact card_singleton y
  have hE : #E = m := by
    rw [card_image_of_injective, Finset.card_univ, ZMod.card]
    intro y z h
    replace h : ({y, y + 1} : Finset (ZMod m)) = {z, z + 1} := h
    have h1 : y ∈ ({z, z + 1} : Finset (ZMod m)) := h ▸ mem_insert_self y _
    have h3 : y + 1 ∈ ({z, z + 1} : Finset (ZMod m)) :=
      h ▸ mem_insert_of_mem (mem_singleton_self (y + 1))
    rw [mem_insert, mem_singleton] at h1 h3
    rcases h1 with h1 | h1
    · exact h1
    · rcases h3 with h3 | h3
      · refine absurd ?_ h2
        rw [h1] at h3
        linear_combination h3
      · exact add_right_cancel h3
  have hV : #V = m := by
    rw [card_image_of_injective _ singleton_injective, Finset.card_univ, ZMod.card]
  have hd1 : Disjoint V E := disjoint_left.mpr fun s h1 h3 => by
    have := hVc s h1
    have := hEc s h3
    omega
  have hd2 : Disjoint {∅} (V ∪ E) := disjoint_left.mpr fun s h1 h3 => by
    rw [mem_singleton.mp h1] at h3
    rcases mem_union.mp h3 with h3 | h3
    · exact absurd (hVc _ h3) (by simp)
    · exact absurd (hEc _ h3) (by simp)
  refine ⟨{∅} ∪ (V ∪ E), ?_, ?_⟩
  · ext s
    simp only [polygon, mem_coe, mem_union, mem_singleton, Set.mem_ofPred_eq, V, E, mem_image,
      mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨0, empty_subset _⟩
      · exact ⟨y, singleton_subset_iff.mpr (mem_insert_self _ _)⟩
      · exact ⟨y, Subset.rfl⟩
    · rintro ⟨y, hy⟩
      rw [← mem_powerset, powerset_insert, mem_union, mem_image] at hy
      simp only [mem_powerset, subset_singleton_iff] at hy
      rcases hy with (h | h) | ⟨t, h | h, rfl⟩
      · exact .inl h
      · exact .inr (.inl ⟨y + 1, h.symm⟩)
      · exact .inr (.inl ⟨y, by rw [h]; rfl⟩)
      · exact .inr (.inr ⟨y, by rw [h]⟩)
  · rw [facePoly, sum_union hd2, sum_union hd1, sum_singleton, card_empty, pow_zero,
      Finset.sum_congr rfl fun s hs => by rw [hVc s hs],
      Finset.sum_congr (s₁ := E) rfl fun s hs => by rw [hEc s hs], sum_const, sum_const, hE, hV]
    simp only [nsmul_eq_mul, pow_one, add_assoc]

theorem coeff_cross (e j : ℕ) : ((1 + 2 * X : ℕ[X]) ^ e).coeff j = e.choose j * 2 ^ j := by
  have h : (1 + 2 * X : ℕ[X]) ^ e = ((1 + X) ^ e).comp (C 2 * X) := by
    rw [pow_comp, add_comp, one_comp, X_comp]
    rfl
  rw [h, comp_C_mul_X_coeff, coeff_one_add_X_pow, mul_comm, Nat.cast_id, mul_comm]

/-- The number of faces of dimension `k ≥ 1` of `S(1, d, n)`: with `m = n - 2 (d - 1)` it is
`C(d - 1, k + 1) 2^(k + 1) + (C(d - 1, k) 2^k + C(d - 1, k - 1) 2^(k - 1)) m`. -/
theorem faceNumber_flagSphere {d n : ℕ} (hn : 3 ≤ n - 2 * (d - 1)) (k : ℕ) :
    faceNumber (flagSphere d n) (k + 1) = (d - 1).choose (k + 2) * 2 ^ (k + 2) +
      ((d - 1).choose (k + 1) * 2 ^ (k + 1) + (d - 1).choose k * 2 ^ k) *
        (n - 2 * (d - 1)) := by
  obtain ⟨F, hF, hF'⟩ := exists_facePoly_crossPolytopeBoundary (d - 1)
  obtain ⟨G, hG, hG'⟩ := exists_facePoly_polygon hn
  have hc := coeff_cross (d - 1)
  rw [flagSphere, ← hF, ← hG, faceNumber_joinFaces, hF', hG']
  have h : (1 + 2 * X : ℕ[X]) ^ (d - 1) * (1 + ((n - 2 * (d - 1) : ℕ) : ℕ[X]) * X +
      ((n - 2 * (d - 1) : ℕ) : ℕ[X]) * X ^ 2) = (1 + 2 * X) ^ (d - 1) +
      C (n - 2 * (d - 1)) * ((1 + 2 * X) ^ (d - 1) * X) +
      C (n - 2 * (d - 1)) * ((1 + 2 * X) ^ (d - 1) * X ^ 2) := by
    rw [← C_eq_natCast, Nat.cast_id]
    ring
  rw [h, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X, coeff_mul_X_pow, hc, hc, hc]
  ring

/-- The sphere `S(1, d, n)` has `n` vertices. -/
theorem faceNumber_flagSphere_zero {d n : ℕ} (hn : 3 ≤ n - 2 * (d - 1)) :
    faceNumber (flagSphere d n) 0 = n := by
  obtain ⟨F, hF, hF'⟩ := exists_facePoly_crossPolytopeBoundary (d - 1)
  obtain ⟨G, hG, hG'⟩ := exists_facePoly_polygon hn
  rw [flagSphere, ← hF, ← hG, faceNumber_joinFaces, hF', hG', mul_add, mul_add, mul_one, coeff_add,
    coeff_add, ← mul_assoc, ← mul_assoc, zero_add, coeff_mul_X, coeff_mul_X_pow', ← C_eq_natCast,
    coeff_mul_C, coeff_cross, coeff_cross]
  simp
  omega

/-! ### Homology spheres -/

section Spheres

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)} {d : ℕ}

/-- A finite complex `S` is a **homology sphere** of dimension `d` over the integers if the reduced
homology of the link of every face `σ`, including the empty face, is that of the sphere of dimension
`d - |σ|`. The faces of the link have at most `d + 1 - |σ|` elements; so the homology in the top
degree is the group of the cycles on the faces with `d + 1 - |σ|` elements. The groups of chains are
indexed by the numbers of elements of the faces. -/
structure IsHomologySphere (d : ℕ) (S : Set (Finset α)) : Prop where
  isLowerSet : IsLowerSet S
  finite : S.Finite
  empty_mem : ∅ ∈ S
  card_le : ∀ s ∈ S, #s ≤ d + 1
  acyc : ∀ σ ∈ S, ∀ j < d + 1 - #σ, Acyc ℤ (Leray.link S σ) j
  cycles_equiv : ∀ σ ∈ S, Nonempty (((Finsupp.supported ℤ ℤ (faces (Leray.link S σ)
    (d + 1 - #σ)) ⊓ LinearMap.ker (bd ℤ) : Submodule ℤ (Finset α →₀ ℤ))) ≃ₗ[ℤ] ℤ)

/-- Two points form a homology sphere of dimension `0`. -/
theorem isHomologySphere_pair {a b : α} (hab : a ≠ b) :
    IsHomologySphere 0 ({∅, {a}, {b}} : Set (Finset α)) := by
  have hmem : ∀ s : Finset α, s ∈ ({∅, {a}, {b}} : Set (Finset α)) ↔ s = ∅ ∨ s = {a} ∨ s = {b} :=
    fun s => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hlow : IsLowerSet ({∅, {a}, {b}} : Set (Finset α)) := fun s t hts hs => by
    rw [hmem] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · exact .inl (subset_empty.mp hts)
    · exact (subset_singleton_iff.mp hts).imp_right .inl
    · exact (subset_singleton_iff.mp hts).imp_right .inr
  have hlink : ∀ c, c = a ∨ c = b → Leray.link ({∅, {a}, {b}} : Set (Finset α)) {c} = {∅} :=
    fun c hc => by
    ext s
    rw [mem_link, Set.mem_singleton_iff, disjoint_singleton_right]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : #(s ∪ {c}) ≤ 1 := by
        rcases (hmem _).mp h2 with h | h | h <;> rw [h] <;> simp
      rw [card_union_of_disjoint (disjoint_singleton_right.mpr h1), card_singleton] at h3
      exact card_eq_zero.mp (by omega)
    · rintro rfl
      refine ⟨notMem_empty c, (hmem _).mpr ?_⟩
      rcases hc with rfl | rfl <;> simp
  have hbd : ∀ (c : α) (r : ℤ), bd ℤ (Finsupp.single {c} r) = Finsupp.single ∅ r := fun c r => by
    rw [bd_single, bdFace, sum_singleton, sgn, pos, filter_eq_empty_iff.mpr fun x hx =>
      not_lt.mpr (mem_singleton.mp hx).ge]
    simp
  -- a module of chains is isomorphic to `ℤ` if one coefficient determines the chain
  have hequiv : ∀ (M : Submodule ℤ (Finset α →₀ ℤ)) (t : Finset α), (∀ z ∈ M, z t = 0 → z = 0) →
      (∃ z ∈ M, z t = 1) → Nonempty (M ≃ₗ[ℤ] ℤ) := fun M t h1 h2 => by
    obtain ⟨z, hz, hz1⟩ := h2
    refine ⟨LinearEquiv.ofBijective ((Finsupp.lapply t).domRestrict M) ⟨?_, fun r => ?_⟩⟩
    · rw [injective_iff_map_eq_zero]
      exact fun y hy => Subtype.ext (h1 y y.2 hy)
    · refine ⟨r • ⟨z, hz⟩, ?_⟩
      rw [map_smul]
      change r • z t = r
      rw [hz1, smul_eq_mul, mul_one]
  refine ⟨hlow, by simp, by simp, fun s hs => ?_, fun σ hσ j hj z hz hbz => ?_, fun σ hσ => ?_⟩
  · rcases (hmem s).mp hs with rfl | rfl | rfl <;> simp
  · -- reduced homology in degree `-1`
    obtain ⟨rfl, hσ0⟩ : j = 0 ∧ #σ = 0 := by omega
    rw [card_eq_zero.mp hσ0, Leray.link_empty] at hz ⊢
    refine ⟨Finsupp.single {a} (z ∅), (supp_iff ℤ).mpr fun s hs => ?_, ?_⟩
    · have : s = {a} := by
        by_contra h
        exact hs (Finsupp.single_eq_of_ne h)
      simp [this]
    · ext s
      rw [hbd]
      rcases eq_or_ne s ∅ with rfl | hs
      · simp
      · rw [Finsupp.single_eq_of_ne hs]
        by_contra h
        exact hs (card_eq_zero.mp ((supp_iff ℤ).mp hz s (Ne.symm h)).2)
  · rcases (hmem σ).mp hσ with rfl | hσ
    · rw [card_empty, Leray.link_empty]
      refine hequiv _ {a} (fun z hz hza => ?_) ⟨Finsupp.single {a} 1 - Finsupp.single {b} 1, ?_, ?_⟩
      · have hz1 := (supp_iff ℤ).mp hz.1
        have hzb : z = Finsupp.single {b} (z {b}) := by
          ext s
          rcases eq_or_ne s {b} with rfl | hs
          · simp
          · rw [Finsupp.single_eq_of_ne hs]
            by_contra h
            obtain ⟨h1, h2⟩ := hz1 s h
            rcases (hmem s).mp h1 with rfl | rfl | rfl
            · simp at h2
            · exact h hza
            · exact hs rfl
        have h0 : bd ℤ z = 0 := hz.2
        rw [hzb, hbd, Finsupp.single_eq_zero] at h0
        rw [hzb, h0, Finsupp.single_zero]
      · refine ⟨Submodule.sub_mem _ ?_ ?_, ?_⟩
        · exact Finsupp.single_mem_supported ℤ _ ⟨by simp, by simp⟩
        · exact Finsupp.single_mem_supported ℤ _ ⟨by simp, by simp⟩
        · change bd ℤ _ = 0
          rw [map_sub, hbd, hbd, sub_self]
      · rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, sub_zero]
        exact fun h => hab (singleton_injective h)
    · obtain ⟨c, hc, rfl⟩ : ∃ c, (c = a ∨ c = b) ∧ σ = {c} := by
        rcases hσ with rfl | rfl
        exacts [⟨a, .inl rfl, rfl⟩, ⟨b, .inr rfl, rfl⟩]
      rw [hlink c hc, card_singleton]
      refine hequiv _ ∅ (fun z hz hz0 => ?_) ⟨Finsupp.single ∅ 1, ⟨?_, ?_⟩, by simp⟩
      · ext s
        by_contra h
        have h1 := ((supp_iff ℤ).mp hz.1 s h).1
        exact h (by rw [Set.mem_singleton_iff.mp h1, hz0, Finsupp.zero_apply])
      · exact Finsupp.single_mem_supported ℤ _ ⟨by simp, by simp⟩
      · change bd ℤ _ = 0
        rw [bd_single, bdFace, sum_empty, smul_zero]

/-- The links of the vertices of a homology sphere of dimension `d + 1` are homology spheres of
dimension `d`. -/
theorem IsHomologySphere.link (hS : IsHomologySphere (d + 1) S) {v : α} (hv : {v} ∈ S) :
    IsHomologySphere d (Leray.link S {v}) := by
  have hcard : ∀ σ ∈ Leray.link S {v}, #(σ ∪ {v}) = #σ + 1 := fun σ hσ => by
    rw [card_union_of_disjoint hσ.1, card_singleton]
  have hlink : ∀ σ ∈ Leray.link S {v},
      Leray.link (Leray.link S {v}) σ = Leray.link S (σ ∪ {v}) := fun σ hσ => by
    ext t
    simp only [mem_link, disjoint_union_left, disjoint_union_right, union_assoc]
    have := (mem_link.mp hσ).1
    tauto
  refine ⟨isLowerSet_link hS.isLowerSet _, hS.finite.subset (link_subset hS.isLowerSet _), ?_,
    fun s hs => ?_, fun σ hσ j hj => ?_, fun σ hσ => ?_⟩
  · simpa [mem_link] using hv
  · have := hS.card_le _ hs.2
    rw [hcard s hs] at this
    omega
  · rw [hlink σ hσ]
    exact hS.acyc _ hσ.2 j (by rw [hcard σ hσ]; omega)
  · have := hS.cycles_equiv _ hσ.2
    rwa [← hlink σ hσ, hcard σ hσ, show d + 1 + 1 - (#σ + 1) = d + 1 - #σ by omega] at this

/-- Flag homology spheres of dimension `d` are in the class `C(1, d)`. -/
theorem IsHomologySphere.missingFaceClass (hS : IsHomologySphere d S)
    (hflag : ∀ t, IsMissingFace S t → #t ≤ 2) : MissingFaceClass ℤ 1 d S := by
  refine ⟨hS.isLowerSet, hS.finite, hS.card_le, fun h => ?_, hflag⟩
  obtain ⟨e⟩ := hS.cycles_equiv ∅ hS.empty_mem
  rw [card_empty, Nat.sub_zero, Leray.link_empty] at e
  set z := e.symm 1 with hz
  obtain ⟨y, hy, hyz⟩ := h z z.2.1 z.2.2
  have hy0 : y = 0 := by
    ext s
    by_contra hs
    obtain ⟨h1, h2⟩ := (supp_iff ℤ).mp hy s hs
    have := hS.card_le s h1
    omega
  rw [hy0, map_zero] at hyz
  have : z = 0 := Subtype.ext hyz.symm
  rw [hz, LinearEquiv.map_eq_zero_iff] at this
  exact one_ne_zero this

/-- The number of faces of dimension `k` in the link of a vertex. -/
theorem faceNumber_link (F : Finset (Finset α)) (v : α) (k : ℕ) :
    faceNumber (Leray.link (F : Set (Finset α)) {v}) k = #{s ∈ F | #s = k + 2 ∧ v ∈ s} := by
  rw [faceNumber, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun s _ => insert v s) ?_ ?_ ?_
  · rintro s ⟨⟨h1, h2⟩, h3⟩
    rw [disjoint_singleton_right] at h1
    rw [union_comm, ← insert_eq] at h2
    exact mem_coe.mpr (mem_filter.mpr ⟨h2, by rw [card_insert_of_notMem h1, h3],
      mem_insert_self v s⟩)
  · rintro s t ⟨⟨h1, -⟩, -⟩ ⟨⟨h2, -⟩, -⟩ h
    rw [disjoint_singleton_right] at h1 h2
    rw [← erase_insert h1, h, erase_insert h2]
  · intro s hs
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp (mem_coe.mp hs)
    refine ⟨s.erase v, ⟨⟨disjoint_singleton_right.mpr (notMem_erase v s), ?_⟩, ?_⟩, insert_erase h3⟩
    · rw [union_comm, ← insert_eq, insert_erase h3]
      exact h1
    · rw [card_erase_of_mem h3, h2]
      rfl

/-- **Double counting**: the sum of the numbers of faces of dimension `k` of the links of the
vertices is `(k + 2) f_{k + 1}`. -/
theorem sum_faceNumber_link {F : Finset (Finset α)} (hF : ∀ s ∈ F, ∀ t ⊆ s, t ∈ F) (k : ℕ) :
    ∑ v ∈ (F.sup id).filter ({·} ∈ F), faceNumber (Leray.link (F : Set (Finset α)) {v}) k =
      (k + 2) * faceNumber (F : Set (Finset α)) (k + 1) := by
  simp only [faceNumber_link]
  have h1 : ∀ v, #{s ∈ F | #s = k + 2 ∧ v ∈ s} = #{s ∈ {s ∈ F | #s = k + 2} | v ∈ s} := fun v => by
    rw [filter_filter]
  simp only [h1, Finset.card_filter]
  rw [sum_comm, faceNumber_coe, coeff_facePoly, mul_comm, ← smul_eq_mul, ← sum_const]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨h2, h3⟩ := mem_filter.mp hs
  rw [← Finset.card_filter, ← h3]
  congr 1
  ext v
  simp only [mem_filter, mem_sup, id_eq]
  refine ⟨fun h => h.2, fun h => ⟨⟨⟨s, h2, h⟩, hF s h2 _ (singleton_subset_iff.mpr h)⟩, h⟩⟩

/-- The number of vertices as the number of the `v` such that `{v}` is a face. -/
theorem card_vertices (F : Finset (Finset α)) :
    #((F.sup id).filter ({·} ∈ F)) = faceNumber (F : Set (Finset α)) 0 := by
  rw [faceNumber_coe, coeff_facePoly, zero_add]
  refine Finset.card_bij (fun v _ => {v}) (fun v hv => ?_) (fun _ _ _ _ h => singleton_injective h)
    fun s hs => ?_
  · exact mem_filter.mpr ⟨(mem_filter.mp hv).2, card_singleton v⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hs
    obtain ⟨v, rfl⟩ := card_eq_one.mp h2
    exact ⟨v, mem_filter.mpr ⟨mem_sup.mpr ⟨_, h1, mem_singleton_self v⟩, h1⟩, rfl⟩

/-- The recurrence for the face numbers of the spheres `S(1, d, n)` in terms of the coefficients
`a = 2^(j + 1) C(e, j + 1) + 2^j C(e, j)`. -/
theorem flagSphere_recurrence (e j : ℕ) (n : ℤ) :
    ((j : ℤ) + 3) * ((e + 1).choose (j + 3) * 2 ^ (j + 3) + ((e + 1).choose (j + 2) * 2 ^ (j + 2) +
      (e + 1).choose (j + 1) * 2 ^ (j + 1)) * (n - 2 * (e + 1))) =
    (e.choose (j + 1) * 2 ^ (j + 1) + e.choose j * 2 ^ j) *
        (2 * ((e + 1).choose 2 * 2 ^ 2 + ((e + 1).choose 1 * 2 + 1) * (n - 2 * (e + 1)))) +
      n * (e.choose (j + 2) * 2 ^ (j + 2) -
        (e.choose (j + 1) * 2 ^ (j + 1) + e.choose j * 2 ^ j) * (2 * e)) := by
  have hs : ∀ m k : ℕ, ((k : ℤ) + 1) * (m.choose (k + 1) : ℤ) = (m - k) * m.choose k :=
      fun m k => by
    rcases le_or_gt k m with h | h
    · have := Nat.choose_succ_right_eq m k
      have h1 : ((m.choose (k + 1) * (k + 1) : ℕ) : ℤ) = ((m.choose k * (m - k) : ℕ) : ℤ) := by
        rw [this]
      push_cast [h] at h1
      linear_combination h1
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self k))]
      simp
  have h1 := hs e j
  have h2 := hs e (j + 1)
  have h3 := hs e (j + 2)
  have h4 := hs (e + 1) 1
  rw [show 1 + 1 = 2 from rfl, Nat.choose_one_right] at h4
  rw [Nat.choose_one_right, Nat.choose_succ_succ' e (j + 2), Nat.choose_succ_succ' e (j + 1),
    Nat.choose_succ_succ' e j]
  push_cast at h1 h2 h3 h4 ⊢
  simp only [pow_succ]
  linear_combination 2 ^ j * (8 * h3 + (n - 2 * (e + 1)) * (4 * h2 + 2 * h1)) -
    4 * (2 * (e.choose (j + 1) : ℤ) + e.choose j) * 2 ^ j * h4

/-- **The reduction to the number of edges** (E. Nevo, *Remarks on missing faces and generalized
lower bounds on face numbers*, arXiv:0810.5487, Proposition 3.2). Suppose that
`f_1(S) ≥ f_1(S(1, d, n))` for all `d ≥ 1` and `n` and all flag homology spheres `S` of dimension
`d` with `n` vertices. Then `f_k(S) ≥ f_k(S(1, d, n))` for all `d ≥ 1`, `n`, `k` and all such `S`.
The vertices of all complexes are in a fixed linearly ordered set `α`. -/
theorem faceNumber_flagSphere_le_of_edges
    (hedges : ∀ (d : ℕ) (S : Set (Finset α)), 1 ≤ d → IsHomologySphere d S →
      (∀ t, IsMissingFace S t → #t ≤ 2) →
      faceNumber (flagSphere d (faceNumber S 0)) 1 ≤ faceNumber S 1)
    {d : ℕ} (hd : 1 ≤ d) {S : Set (Finset α)} (hS : IsHomologySphere d S)
    (hflag : ∀ t, IsMissingFace S t → #t ≤ 2) (k : ℕ) :
    faceNumber (flagSphere d (faceNumber S 0)) k ≤ faceNumber S k := by
  -- the number of vertices is at least `2 d + 2`
  have hvert : ∀ {d : ℕ} {S : Set (Finset α)}, IsHomologySphere d S →
      (∀ t, IsMissingFace S t → #t ≤ 2) → 2 * d + 2 ≤ faceNumber S 0 := fun {d S} hS hflag => by
    have := (hS.missingFaceClass hflag).le_faceNumber_zero (q := d) (r := 1) le_rfl le_rfl
      (by ring)
    omega
  have hform : ∀ (e n k : ℕ), 2 * e + 3 ≤ n → (faceNumber (flagSphere (e + 1) n) (k + 1) : ℤ) =
      e.choose (k + 2) * 2 ^ (k + 2) +
        (e.choose (k + 1) * 2 ^ (k + 1) + e.choose k * 2 ^ k) * (n - 2 * e) := fun e n k hn => by
    rw [faceNumber_flagSphere (by omega), Nat.add_sub_cancel]
    push_cast [show 2 * e ≤ n by omega]
    ring
  rcases k with _ | k
  · have := hvert hS hflag
    rw [faceNumber_flagSphere_zero (by omega)]
  induction k generalizing d S with
  | zero => exact hedges d S hd hS hflag
  | succ j ih =>
    have hn := hvert hS hflag
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    rcases e with _ | e
    · -- polygons have no faces of dimension two or more
      rw [faceNumber_flagSphere (by omega)]
      simp
    obtain ⟨F, rfl⟩ := hS.finite.exists_finset_coe
    have hlow : ∀ s ∈ F, ∀ t ⊆ s, t ∈ F := fun s hs t ht => hS.isLowerSet ht hs
    set V := (F.sup id).filter ({·} ∈ F) with hV
    set a : ℤ := e.choose (j + 1) * 2 ^ (j + 1) + e.choose j * 2 ^ j with ha
    set c : ℤ := e.choose (j + 2) * 2 ^ (j + 2) - a * (2 * e) with hc
    have ha0 : 0 ≤ a := by positivity
    -- the lower bound for the links of the vertices
    have hlink : ∀ v ∈ V, a * faceNumber (Leray.link (F : Set (Finset α)) {v}) 0 + c ≤
        faceNumber (Leray.link (F : Set (Finset α)) {v}) (j + 1) := fun v hv => by
      have h1 := hS.link (mem_coe.mpr (mem_filter.mp hv).2)
      have h2 : ∀ t, IsMissingFace (Leray.link (F : Set (Finset α)) {v}) t → #t ≤ 2 :=
        fun t ht => card_le_of_isMissingFace_of_link hS.isLowerSet (by omega) hflag ht
      have h3 := ih (by omega) h1 h2
      have h4 := hvert h1 h2
      have h5 := hform e (faceNumber (Leray.link (F : Set (Finset α)) {v}) 0) j (by omega)
      have h6 : (faceNumber (flagSphere (e + 1) (faceNumber (Leray.link (F : Set (Finset α)) {v})
        0)) (j + 1) : ℤ) ≤ faceNumber (Leray.link (F : Set (Finset α)) {v}) (j + 1) := by
        exact_mod_cast h3
      rw [h5] at h6
      linarith
    have hsum := Finset.sum_le_sum hlink
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_vertices, ← Nat.cast_sum,
      ← Nat.cast_sum, sum_faceNumber_link hlow, sum_faceNumber_link hlow] at hsum
    have hE := hform (e + 1) (faceNumber (F : Set (Finset α)) 0) 0 (by omega)
    have hE' : (faceNumber (flagSphere (e + 1 + 1) (faceNumber (F : Set (Finset α)) 0)) 1 : ℤ) ≤
        faceNumber (F : Set (Finset α)) 1 := by exact_mod_cast hedges _ _ hd hS hflag
    replace hE' := hE.symm.trans_le hE'
    have hT := hform (e + 1) (faceNumber (F : Set (Finset α)) 0) (j + 1) (by omega)
    have hrec := flagSphere_recurrence e j (faceNumber (F : Set (Finset α)) 0)
    have hfin : ((j : ℤ) + 3) * faceNumber (flagSphere (e + 1 + 1)
        (faceNumber (F : Set (Finset α)) 0)) (j + 1 + 1) ≤
          ((j : ℤ) + 3) * faceNumber (F : Set (Finset α)) (j + 1 + 1) := by
      rw [hT]
      push_cast at hsum hE' hrec ⊢
      have := mul_le_mul_of_nonneg_left hE' ha0
      simp only [Nat.choose_zero_right, Nat.cast_one] at this
      linarith
    exact_mod_cast le_of_mul_le_mul_left hfin (by positivity)

end Spheres

end TopComb.MissingFaces
