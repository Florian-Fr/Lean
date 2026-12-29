module

public import Mathlib.LinearAlgebra.Lagrange
public import TopComb.AlgebraicShifting.Betti
public import TopComb.AlgebraicShifting.GenericShift
public import TopComb.Leray.FaceNumbers

/-!
# Colorful face numbers of `d`-collapsible complexes

Let `S` be a `d`-collapsible complex whose vertices are colored by a map `c`, and suppose that a
face whose vertices all have the color `i` has at most `r i` vertices. For a vector `k` of numbers
let the sets of *type* `k` be the sets with exactly `k i` vertices of color `i`, for every `i`.
Choose a set `R` with `r i` vertices of color `i`, for every `i`.

* `TopComb.Leray.IsCollapsible.ncard_colorful_faces_le`: **the number of faces of type `k` is at
  most the number of sets of type `k` with at most `d` vertices outside `R`.**

The proof is a version of Kalai's argument with the exterior algebra of the vector space with basis
`e_v`, for the vertices `v`. A second basis `g_v` consists of the rows of a matrix with one
Vandermonde block for every color. The span of the elements `g_U`, for the sets `U` of type `k` with
at most `d` elements outside `R`, together with the elements `e_s` for the sets `s` of type `k` that
are not faces, contains `e_s` for every set `s` of type `k`: the faces are treated in the order in
which a `d`-collapsing sequence removes them.

## References

* D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
  arXiv:2010.15765.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
-/

@[expose] public section

noncomputable section

open Finset Module Submodule TopComb.AlgebraicShifting

namespace TopComb.Leray

/-! ### Products of vectors in the exterior algebra -/

section Products

variable {V L M : Type*} [LinearOrder V] [Field L] [AddCommGroup M] [Module L M]

/-- The product of the basis element of a set and of basis vectors is, up to sign, the basis element
of the union, or zero if a vertex occurs twice. -/
theorem basis_mul_prod_ι (b : Basis V L M) (l : List V) (s : Finset V) : ∃ ε : ℤˣ,
    b.ExteriorAlgebra s * (l.map fun v => ExteriorAlgebra.ι L (b v)).prod =
      if Disjoint s l.toFinset ∧ l.Nodup then ε • b.ExteriorAlgebra (s ∪ l.toFinset) else 0 := by
  induction l generalizing s with
  | nil => exact ⟨1, by simp⟩
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ← basis_singleton]
    by_cases hv : Disjoint s {v}
    · rw [basis_mul_of_disjoint b hv]
      obtain ⟨ε, h⟩ := ih (s ∪ {v})
      refine ⟨mulSign s {v} * ε, ?_⟩
      rw [smul_mul_assoc, h, List.toFinset_cons, insert_eq, union_assoc]
      have h1 : (Disjoint (s ∪ {v}) l.toFinset ∧ l.Nodup) ↔
          (Disjoint s ({v} ∪ l.toFinset) ∧ (v :: l).Nodup) := by
        rw [disjoint_union_left, disjoint_union_right, List.nodup_cons, disjoint_singleton_left,
          List.mem_toFinset]
        tauto
      simp only [h1]
      split_ifs
      · rw [smul_smul]
      · rw [smul_zero]
    · refine ⟨1, ?_⟩
      rw [basis_mul_of_not_disjoint b hv, zero_mul, ite_eq_right]
      intro h
      rw [List.toFinset_cons, insert_eq, disjoint_union_right] at h
      exact hv h.1.1

omit [LinearOrder V] in
/-- A product of vectors from spans of basis vectors belongs to a subspace if the products of these
basis vectors do. -/
theorem mul_prod_ι_mem {P : Submodule L (ExteriorAlgebra L M)} (b : Basis V L M)
    (l : List (M × Set V)) (y : ExteriorAlgebra L M) (hw : ∀ p ∈ l, p.1 ∈ span L (b '' p.2))
    (h : ∀ l' : List V, List.Forall₂ (fun p v => v ∈ p.2) l l' →
      y * (l'.map fun v => ExteriorAlgebra.ι L (b v)).prod ∈ P) :
    y * (l.map fun p => ExteriorAlgebra.ι L p.1).prod ∈ P := by
  induction l generalizing y with
  | nil => simpa using h [] .nil
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    have h1 : span L (b '' p.2) ≤ P.comap ((LinearMap.mulRight L
        (l.map fun p => ExteriorAlgebra.ι L p.1).prod).comp
          ((LinearMap.mulLeft L y).comp (ExteriorAlgebra.ι L))) := by
      rw [span_le]
      rintro _ ⟨v, hv, rfl⟩
      refine ih (y * ExteriorAlgebra.ι L (b v)) (fun q hq => hw q (List.mem_cons_of_mem p hq)) ?_
      intro l' hl'
      have := h (v :: l') (.cons hv hl')
      rwa [List.map_cons, List.prod_cons, ← mul_assoc] at this
    exact h1 (hw p List.mem_cons_self)

end Products

/-! ### Bases adapted to a coloring -/

section Bases

variable {α κ : Type*} [Fintype α]

/-- Positions of the vertices within their color classes, where the vertices in `R` come first. -/
theorem exists_position [DecidableEq κ] (c : α → κ) (R : Finset α) : ∃ p : α → ℕ,
    (∀ u v, c u = c v → p u = p v → u = v) ∧ (∀ v, p v < #{u | c u = c v}) ∧
      ∀ v ∈ R, p v < #{u ∈ R | c u = c v} := by
  classical
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let p : α → ℕ := fun v => if v ∈ R then #{u ∈ R | c u = c v ∧ u < v}
    else #{u ∈ R | c u = c v} + #{u | u ∉ R ∧ c u = c v ∧ u < v}
  have hR : ∀ v ∈ R, p v < #{u ∈ R | c u = c v} := by
    intro v hv
    simp only [p, hv, ite_true]
    refine card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
    · simp only [mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    · have := h (mem_filter.2 ⟨hv, rfl⟩)
      simp at this
  have hle : ∀ v ∉ R, #{u ∈ R | c u = c v} ≤ p v := fun v hv => by simp [p, hv]
  have hlt : ∀ u v, c u = c v → u < v → p u ≠ p v := by
    intro u v huv h
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · refine ne_of_lt ?_
      simp only [p, hu, hv, ite_true]
      refine card_lt_card ⟨fun a ha => ?_, fun h' => ?_⟩
      · simp only [mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.1.trans huv, ha.2.2.trans h⟩
      · have := h' (mem_filter.2 ⟨hu, huv, h⟩)
        simp at this
    · have h1 := hR u hu
      have h2 := hle v hv
      rw [huv] at h1
      omega
    · have h1 := hR v hv
      have h2 := hle u hu
      rw [huv] at h2
      omega
    · refine ne_of_lt ?_
      simp only [p, hu, hv, ite_false, huv]
      refine Nat.add_lt_add_left (card_lt_card ⟨fun a ha => ?_, fun h' => ?_⟩) _
      · simp only [mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.trans h⟩
      · have := h' (mem_filter.2 ⟨mem_univ u, hu, huv, h⟩)
        simp at this
  refine ⟨p, fun u v huv h => ?_, fun v => ?_, hR⟩
  · rcases lt_trichotomy u v with h' | h' | h'
    · exact absurd h (hlt u v huv h')
    · exact h'
    · exact absurd h.symm (hlt v u huv.symm h')
  · by_cases hv : v ∈ R
    · refine (hR v hv).trans_le (card_le_card fun u hu => ?_)
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact hu.2
    · simp only [p, hv, ite_false]
      rw [← card_union_of_disjoint (disjoint_left.2 fun u hu hu' => by
        simp only [mem_filter] at hu hu'
        exact hu'.2.1 hu.1)]
      refine card_lt_card ⟨fun u hu => ?_, fun h' => ?_⟩
      · simp only [mem_union, mem_filter, mem_univ, true_and] at hu ⊢
        tauto
      · have := h' (mem_filter.2 ⟨mem_univ v, rfl⟩)
        simp [hv] at this

/-- **A basis in general position for every color.** For a coloring `c` and a set `R` of vertices
there is a basis `g` of the space of functions on the vertices such that every `g t` is supported on
the vertices of the color of `t`, and such that the vectors `g t`, for the `t ∈ R` of color `i`,
span a vector with arbitrary values on any set `D` of vertices of color `i` that is not larger than
the set of these `t`. -/
theorem exists_colored_basis [DecidableEq α] [DecidableEq κ] (c : α → κ) (R : Finset α) :
    ∃ g : Basis α ℚ (α → ℚ),
      (∀ v, Pi.basisFun ℚ α v ∈ span ℚ (g '' {t | c t = c v})) ∧
      ∀ (v : α) (D : Finset α), (∀ u ∈ D, c u = c v) → #D ≤ #{t ∈ R | c t = c v} → v ∈ D →
        ∃ h ∈ span ℚ (g '' {t | t ∈ R ∧ c t = c v}),
          h - Pi.basisFun ℚ α v ∈ span ℚ (Pi.basisFun ℚ α '' {u | u ∉ D ∧ c u = c v}) := by
  classical
  obtain ⟨p, hp, hpn, hpR⟩ := exists_position c R
  let x : α → ℚ := fun v => ((Fintype.equivFin α v : ℕ) : ℚ)
  have hx : Function.Injective x := fun u v h =>
    (Fintype.equivFin α).injective (Fin.ext (Nat.cast_injective h))
  let g : α → α → ℚ := fun t u => if c u = c t then x u ^ p t else 0
  -- the value at `u` of a combination of the vectors of one color is the value of a polynomial
  have hg : LinearIndependent ℚ g := by
    rw [Fintype.linearIndependent_iff]
    intro a ha v
    let q : Polynomial ℚ := ∑ t with c t = c v, Polynomial.C (a t) * Polynomial.X ^ p t
    have hq : q = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := {u | c u = c v})
        (v := x) hx.injOn ?_ fun u hu => ?_
      · refine (Polynomial.degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun t ht => ?_)
        refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 ?_)
        rw [← (mem_filter.1 ht).2]
        exact hpn t
      · have h1 := congrFun ha u
        rw [Finset.sum_apply] at h1
        simp only [Pi.smul_apply, smul_eq_mul, g, Pi.zero_apply] at h1
        simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h1, sum_filter]
        refine sum_congr rfl fun t _ => ?_
        by_cases h : c t = c v
        · rw [ite_eq_left h, ite_eq_left ((mem_filter.1 hu).2.trans h.symm)]
        · rw [ite_eq_right h, ite_eq_right fun h' => h (h'.symm.trans (mem_filter.1 hu).2),
            mul_zero]
    have h1 := congrArg (fun q : Polynomial ℚ => q.coeff (p v)) hq
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h1
    rw [sum_eq_single v] at h1
    · simpa using h1
    · intro t ht htv
      rw [ite_eq_right fun h => htv (hp t v (mem_filter.1 ht).2 h.symm), mul_zero]
    · intro h
      simp at h
  let G : Basis α ℚ (α → ℚ) := basisOfLinearIndependentOfCardEqFinrank' g hg (by simp)
  have hG : ⇑G = g := coe_basisOfLinearIndependentOfCardEqFinrank' g hg _
  -- the combination with the coefficients of a polynomial
  have key : ∀ (v : α) (T : Finset α), (∀ t ∈ T, c t = c v) → (∀ n < #T, ∃ t ∈ T, p t = n) →
      ∀ q : Polynomial ℚ, q.degree < #T →
        (fun u => if c u = c v then q.eval (x u) else 0) ∈ span ℚ (g '' T) := by
    intro v T hT hT' q hq
    have h1 : (fun u => if c u = c v then q.eval (x u) else 0) =
        ∑ n ∈ range #T, q.coeff n • fun u => if c u = c v then x u ^ n else 0 := by
      funext u
      rw [Finset.sum_apply]
      by_cases hu : c u = c v
      · simp only [hu, ite_true, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne q 0 with rfl | h0
        · simp
        · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 hq) _
      · simp [hu]
    rw [h1]
    refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ ?_
    obtain ⟨t, ht, rfl⟩ := hT' n (mem_range.1 hn)
    refine subset_span ⟨t, ht, ?_⟩
    funext u
    simp only [g, hT t ht]
  have hsurj : ∀ (v : α) (T : Finset α), (∀ t ∈ T, c t = c v) → (∀ t ∈ T, p t < #T) →
      ∀ n < #T, ∃ t ∈ T, p t = n := by
    intro v T hT hT' n hn
    have h1 : T.image p = range #T := eq_of_subset_of_card_le
      (fun m hm => by
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hm
        exact mem_range.2 (hT' t ht))
      (by rw [card_range, card_image_of_injOn fun a ha b hb h =>
        hp a b ((hT a ha).trans (hT b hb).symm) h])
    exact mem_image.1 (h1 ▸ mem_range.2 hn)
  -- Lagrange interpolation on a set of vertices of the color of `v`
  have hint : ∀ (v : α) (D T : Finset α), (∀ u ∈ D, c u = c v) → v ∈ D → #D ≤ #T →
      (∀ t ∈ T, c t = c v) → (∀ t ∈ T, p t < #T) →
      ∃ h ∈ span ℚ (g '' T), (∀ u, c u ≠ c v → h u = 0) ∧ h v = 1 ∧ ∀ u ∈ D, u ≠ v → h u = 0 := by
    intro v D T hD hv hc hT hT'
    refine ⟨_, key v T hT (hsurj v T hT hT') (Lagrange.basis D x v) ?_, fun u hu => ?_, ?_,
      fun u hu huv => ?_⟩
    · rw [Lagrange.degree_basis hx.injOn hv]
      have := card_pos.2 ⟨v, hv⟩
      exact Nat.cast_lt.2 (by omega)
    · simp [hu]
    · simp only [ite_true]
      exact Lagrange.eval_basis_self hx.injOn hv
    · simp only [hD u hu, ite_true]
      exact Lagrange.eval_basis_of_ne huv.symm hu
  refine ⟨G, fun v => ?_, fun v D hD hc hv => ?_⟩
  · obtain ⟨h, h1, h2, h3, h4⟩ := hint v {u | c u = c v} {u | c u = c v} (by simp) (by simp) le_rfl
      (by simp) (fun t ht => by
        have := hpn t
        rwa [(mem_filter.1 ht).2] at this)
    have : Pi.basisFun ℚ α v = h := by
      funext u
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs with huv
      · rw [huv, h3]
      · by_cases hu : c u = c v
        · exact (h4 u (by simpa using hu) huv).symm
        · exact (h2 u hu).symm
    rw [this, hG]
    exact span_mono (Set.image_mono fun t ht => by simpa using ht) h1
  · obtain ⟨h, h1, h2, h3, h4⟩ := hint v D {t ∈ R | c t = c v} hD hv hc (by simp) (fun t ht => by
        have := hpR t (mem_filter.1 ht).1
        rwa [(mem_filter.1 ht).2] at this)
    refine ⟨h, by rw [hG]; exact span_mono (Set.image_mono fun t ht => by simpa using ht) h1, ?_⟩
    rw [← (Pi.basisFun ℚ α).sum_repr (h - Pi.basisFun ℚ α v)]
    refine Submodule.sum_mem _ fun u _ => ?_
    rw [Pi.basisFun_repr, Pi.sub_apply, Pi.basisFun_apply, Pi.single_apply]
    by_cases hu : u ∉ D ∧ c u = c v
    · exact Submodule.smul_mem _ _ (subset_span ⟨u, hu, rfl⟩)
    · suffices h u - (if u = v then 1 else 0) = 0 by
        rw [this, zero_smul]
        exact zero_mem _
      split_ifs with huv
      · rw [huv, h3, sub_self]
      · rw [sub_zero]
        by_cases hcu : c u = c v
        · exact h4 u (by by_contra h'; exact hu ⟨h', hcu⟩) huv
        · exact h2 u hcu

end Bases

/-! ### The bound for the number of faces of a given type -/

section Bound

variable {α κ : Type*} [Fintype α] [LinearOrder α]

omit [Fintype α] [LinearOrder α] in
theorem map_eq_map_of_forall₂ {c : α → κ} {l l' : List α}
    (h : List.Forall₂ (fun v t => c t = c v) l l') : l'.map c = l.map c := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h]

omit [Fintype α] [LinearOrder α] in
theorem exists_append_of_forall₂ {β γ δ : Type*} {f : β → δ} {f' : γ → δ} {Q : δ → α → Prop}
    {l₁ : List β} {l₂ : List γ} {l' : List α} (h : List.Forall₂ Q (l₁.map f ++ l₂.map f') l') :
    ∃ l₁' l₂', l' = l₁' ++ l₂' ∧ List.Forall₂ (fun v t => Q (f v) t) l₁ l₁' ∧
      List.Forall₂ (fun v t => Q (f' v) t) l₂ l₂' := by
  induction l₁ generalizing l' with
  | nil => exact ⟨[], l', rfl, .nil, List.forall₂_map_left_iff.1 h⟩
  | cons v l₁ ih =>
    obtain ⟨u, l', hu, hl', rfl⟩ := List.forall₂_cons_left_iff.1 h
    obtain ⟨l₁', l₂', rfl, h1, h2⟩ := ih hl'
    exact ⟨u :: l₁', l₂', rfl, .cons hu h1, h2⟩

omit [Fintype α] in
/-- If the products of the elements `e u` with a vertex `u` outside `τ` belong to a subspace, then
vectors `e v` may be replaced by vectors that differ from them by combinations of such `e u`. -/
theorem mul_prod_basis_mem {P : Submodule ℚ (ExteriorAlgebra ℚ (α → ℚ))}
    (e : Basis α ℚ (α → ℚ)) (c : α → κ) {m : Multiset κ} {σ τ : Finset α} {w : α → α → ℚ}
    (hP : ∀ s : Finset α, s.val.map c = m → σ ⊆ s → ¬ s ⊆ τ → e.ExteriorAlgebra s ∈ P)
    (he : ∀ v, e v ∈ span ℚ (e '' {t | c t = c v})) (l : List α)
    (hw : ∀ v ∈ l, w v - e v ∈ span ℚ (e '' {u | u ∉ τ ∧ c u = c v})) (s : Finset α) (hs : σ ⊆ s)
    (hm : s.val.map c + (l.map c : Multiset κ) = m)
    (h : e.ExteriorAlgebra s * (l.map fun v => ExteriorAlgebra.ι ℚ (w v)).prod ∈ P) :
    e.ExteriorAlgebra s * (l.map fun v => ExteriorAlgebra.ι ℚ (e v)).prod ∈ P := by
  induction l generalizing s with
  | nil => simpa using h
  | cons v l ih =>
    have hw' : ∀ v ∈ l, w v ∈ span ℚ (e '' {t | c t = c v}) := fun u hu => by
      have h1 := add_mem (span_mono (Set.image_mono (s := {t | t ∉ τ ∧ c t = c u})
        fun t ht => ht.2) (hw u (List.mem_cons_of_mem v hu))) (he u)
      rwa [sub_add_cancel] at h1
    -- the product with the difference of the first vectors
    have h1 : e.ExteriorAlgebra s * (((w v - e v, {u | u ∉ τ ∧ c u = c v}) ::
        l.map fun u => (w u, {t | c t = c u})).map fun p => ExteriorAlgebra.ι ℚ p.1).prod ∈ P := by
      refine mul_prod_ι_mem e _ _ (fun p hp => ?_) fun l' hl' => ?_
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact hw v List.mem_cons_self
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
          exact hw' u hu
      · obtain ⟨u, l', hu, hl₂, rfl⟩ := List.forall₂_cons_left_iff.1 hl'
        obtain ⟨ε, h2⟩ := basis_mul_prod_ι e (u :: l') s
        rw [h2]
        split_ifs with h3
        · rw [units_smul_mem_iff]
          refine hP _ ?_ (hs.trans subset_union_left) fun h4 => hu.1 (h4 (by simp))
          have h4 : l'.map c = l.map c :=
            map_eq_map_of_forall₂ (List.forall₂_map_left_iff (R := fun (p : (α → ℚ) × Set α) v =>
              v ∈ p.2) (f := fun u => (w u, {t | c t = c u})).1 hl₂)
          rw [← disjUnion_eq_union _ _ h3.1, disjUnion_val, Multiset.map_add, ← hm,
            List.toFinset_val, h3.2.dedup, Multiset.map_coe, List.map_cons, List.map_cons, h4,
            hu.2]
        · exact zero_mem _
    rw [List.map_cons, List.prod_cons] at h
    rw [List.map_cons, List.prod_cons, List.map_map] at h1
    have h2 := sub_mem h h1
    rw [← mul_sub, show (l.map ((fun p : (α → ℚ) × Set α => ExteriorAlgebra.ι ℚ p.1) ∘
      fun u => (w u, {t | c t = c u}))) = l.map fun v => ExteriorAlgebra.ι ℚ (w v) from rfl,
      ← sub_mul, map_sub, sub_sub_cancel, ← mul_assoc, ← basis_singleton] at h2
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ← basis_singleton]
    by_cases hv : Disjoint s {v}
    · rw [basis_mul_of_disjoint e hv, smul_mul_assoc, units_smul_mem_iff] at h2 ⊢
      refine ih (fun u hu => hw u (List.mem_cons_of_mem v hu)) _ (hs.trans subset_union_left) ?_ h2
      rw [← disjUnion_eq_union _ _ hv, disjUnion_val, Multiset.map_add, ← hm, add_assoc]
      rfl
    · rw [basis_mul_of_not_disjoint e hv, zero_mul]
      exact zero_mem _

/-- The induction along a `d`-collapsing sequence: the elements `e s`, for the sets `s` of type `m`
that are not faces, and the elements `g s`, for the sets `s` of type `m` with at most `d` elements
outside `R`, span all elements `e s` for sets `s` of type `m`. -/
theorem IsCollapsible.basis_mem_span [DecidableEq κ] {d : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (c : α → κ) {R : Finset α}
    (hr : ∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ #{v ∈ R | c v = i}) {m : Multiset κ}
    (hm : d < m.card) {g : Basis α ℚ (α → ℚ)}
    (hg : ∀ v, Pi.basisFun ℚ α v ∈ span ℚ (g '' {t | c t = c v}))
    (hg' : ∀ (v : α) (D : Finset α), (∀ u ∈ D, c u = c v) → #D ≤ #{t ∈ R | c t = c v} → v ∈ D →
      ∃ h ∈ span ℚ (g '' {t | t ∈ R ∧ c t = c v}),
        h - Pi.basisFun ℚ α v ∈ span ℚ (Pi.basisFun ℚ α '' {u | u ∉ D ∧ c u = c v}))
    {P : Submodule ℚ (ExteriorAlgebra ℚ (α → ℚ))}
    (hP : ∀ s : Finset α, s.val.map c = m → s ∉ S → (Pi.basisFun ℚ α).ExteriorAlgebra s ∈ P)
    (hP' : ∀ s : Finset α, s.val.map c = m → #{v ∈ s | v ∉ R} ≤ d → g.ExteriorAlgebra s ∈ P)
    (s : Finset α) (hs : s.val.map c = m) : (Pi.basisFun ℚ α).ExteriorAlgebra s ∈ P := by
  set e := Pi.basisFun ℚ α with he
  replace h := h.exists_steps hS
  induction h using Relation.ReflTransGen.head_induction_on generalizing s with
  | refl => exact hP s hs (Set.notMem_empty s)
  | @head S S' hstep _ ih =>
    refine ih (hstep.isLowerSet hS) (fun t ht => hr t ?_) s hs fun s hs hsS' => ?_
    · obtain ⟨σ, τ, -, -, -, -, rfl⟩ := hstep
      exact ht.1
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    by_cases hsS : s ∈ S
    swap
    · exact hP s hs hsS
    have hσs : σ ⊆ s := by
      by_contra h
      exact hsS' ⟨hsS, h⟩
    have hsτ := hu s hsS hσs
    have hcard : #s = m.card := by rw [← hs, Multiset.card_map]; rfl
    replace hc : #σ = d := by
      rcases hc with hc | ⟨rfl, hc⟩
      · exact hc
      · have := card_le_card hsτ
        omega
    -- the vectors of the span of `R` that agree with `e v` on `τ`
    have h1 : ∀ v ∈ s, ∃ h ∈ span ℚ (g '' {t | t ∈ R ∧ c t = c v}),
        h - e v ∈ span ℚ (e '' {u | u ∉ τ ∧ c u = c v}) := by
      intro v hv
      obtain ⟨h, h1, h2⟩ := hg' v {u ∈ τ | c u = c v} (by simp) (hr _ (hS (filter_subset _ τ) hτ) _
        (by simp)) (mem_filter.2 ⟨hsτ hv, rfl⟩)
      have h3 : {u | u ∉ ({u ∈ τ | c u = c v} : Finset α) ∧ c u = c v} ⊆
          {u | u ∉ τ ∧ c u = c v} := fun u hu => ⟨fun h => hu.1 (mem_filter.2 ⟨h, hu.2⟩), hu.2⟩
      exact ⟨h, h1, span_mono (Set.image_mono h3) h2⟩
    choose! w hw hw' using h1
    -- the product of `e σ` and of these vectors
    have hsplit : (σ.toList.map c : Multiset κ) + ((s \ σ).toList.map c : Multiset κ) = m := by
      rw [← Multiset.map_coe, ← Multiset.map_coe, ← Multiset.map_add, coe_toList, coe_toList, ← hs,
        ← disjUnion_val _ _ disjoint_sdiff]
      congr 2
      rw [disjUnion_eq_union, union_sdiff_of_subset hσs]
    have h2 : e.ExteriorAlgebra σ *
        ((s \ σ).toList.map fun v => ExteriorAlgebra.ι ℚ (w v)).prod ∈ P := by
      let l : List ((α → ℚ) × Set α) := (σ.toList.map fun v => (e v, {t | c t = c v})) ++
        (s \ σ).toList.map fun v => (w v, {t | t ∈ R ∧ c t = c v})
      have h3 : g.ExteriorAlgebra ∅ * (l.map fun p => ExteriorAlgebra.ι ℚ p.1).prod ∈ P := by
        refine mul_prod_ι_mem g _ _ (fun p hp => ?_) fun l' hl' => ?_
        · rcases List.mem_append.1 hp with hp | hp
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
            exact hg u
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
            exact hw u (sdiff_subset (mem_toList.1 hu))
        · obtain ⟨ε, h4⟩ := basis_mul_prod_ι g l' ∅
          rw [h4]
          split_ifs with h5
          swap
          · exact zero_mem _
          rw [units_smul_mem_iff, empty_union]
          obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := exists_append_of_forall₂ hl'
          refine hP' _ ?_ ?_
          · rw [List.toFinset_val, h5.2.dedup, Multiset.map_coe, List.map_append, ← hsplit,
              Multiset.coe_add]
            rw [map_eq_map_of_forall₂ hl₁, map_eq_map_of_forall₂ (hl₂.imp fun a b h => h.2)]
          · rw [← hc, ← length_toList σ, hl₁.length_eq]
            refine (card_le_card fun u hu => ?_).trans (List.toFinset_card_le l₁)
            rw [mem_filter, List.mem_toFinset, List.mem_append] at hu
            rw [List.mem_toFinset]
            refine hu.1.resolve_right fun h6 => hu.2 ?_
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h6
            exact ((List.forall₂_iff_get.1 hl₂).2 i (hl₂.length_eq ▸ hi) hi).1
      have h4 : g.ExteriorAlgebra ∅ = e.ExteriorAlgebra ∅ := by
        rw [basis_eq_prod_sort, basis_eq_prod_sort]
        simp
      rw [h4, List.map_append, List.prod_append, ← mul_assoc, List.map_map, List.map_map] at h3
      obtain ⟨ε, h5⟩ := basis_mul_prod_ι e σ.toList ∅
      rw [ite_eq_left ⟨by simp, nodup_toList σ⟩, toList_toFinset, empty_union] at h5
      have h6 : e.ExteriorAlgebra ∅ * (σ.toList.map ((fun p : (α → ℚ) × Set α =>
          ExteriorAlgebra.ι ℚ p.1) ∘ fun v => (e v, {t | c t = c v}))).prod =
            ε • e.ExteriorAlgebra σ := h5
      rw [h6, smul_mul_assoc, units_smul_mem_iff] at h3
      exact h3
    have h3 := mul_prod_basis_mem e c (m := m) (σ := σ) (τ := τ) (w := w) (fun t ht hσt htτ => ?_)
      (fun v => subset_span ⟨v, rfl, rfl⟩) (s \ σ).toList
      (fun v hv => hw' v (sdiff_subset (mem_toList.1 hv))) σ Subset.rfl ?_ h2
    · obtain ⟨ε, h4⟩ := basis_mul_prod_ι e (s \ σ).toList σ
      rw [ite_eq_left ⟨by rw [toList_toFinset]; exact disjoint_sdiff, nodup_toList _⟩,
        toList_toFinset, union_sdiff_of_subset hσs] at h4
      rwa [h4, units_smul_mem_iff] at h3
    · exact hP t ht fun h => htτ (hu t h hσt)
    · rw [← hsplit, ← Multiset.map_coe c σ.toList, coe_toList]

end Bound

/-- If the elements `e t` of a basis, for `t ∈ T`, belong to the span of the elements `e x`, for
`x ∈ X`, and of the vectors `u y`, for `y ∈ Y`, then `|T| ≤ |X| + |Y|`. -/
theorem card_le_card_add_card_of_mem_span {K E ι ι' : Type*} [Field K] [AddCommGroup E] [Module K E]
    (e : Basis ι K E) (u : ι' → E) {T X : Finset ι} {Y : Finset ι'}
    (h : ∀ t ∈ T, e t ∈ span K (e '' X ∪ u '' Y)) : #T ≤ #X + #Y := by
  classical
  have h1 : LinearIndependent K fun t : T => e t := e.linearIndependent.comp _ Subtype.val_injective
  have h2 : e '' X ∪ u '' Y = ((X.image e ∪ Y.image u : Finset E) : Set E) := by push_cast; rfl
  rw [h2] at h
  have := FiniteDimensional.span_of_finite K (X.image e ∪ Y.image u).finite_toSet
  calc #T = finrank K (span K (Set.range fun t : T => e t)) := by
        rw [finrank_span_eq_card h1, Fintype.card_coe]
    _ ≤ finrank K (span K ((X.image e ∪ Y.image u : Finset E) : Set E)) :=
        Submodule.finrank_mono (span_le.2 (by rintro _ ⟨t, rfl⟩; exact h t t.2))
    _ ≤ #(X.image e ∪ Y.image u) := finrank_span_finset_le_card _
    _ ≤ #X + #Y := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- **The number of colorful faces of a `d`-collapsible complex** (D. Bulavka, A. Goodarzi, M.
Tancer, *Optimal bounds for the colorful fractional Helly theorem*, arXiv:2010.15765, Theorem 10).
Let `S` be a `d`-collapsible complex, let `c` be a coloring of its vertices, and let `R` be a set of
vertices such that every face whose vertices all have the color `i` has at most as many vertices as
there are vertices of color `i` in `R`. Then for all numbers `k i` the number of faces with exactly
`k i` vertices of color `i`, for every `i`, is at most the number of sets of this type that have at
most `d` vertices outside `R`. -/
theorem IsCollapsible.ncard_colorful_faces_le {α κ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq κ] {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S) (h : IsCollapsible d S)
    (c : α → κ) {R : Finset α}
    (hr : ∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ #{v ∈ R | c v = i}) (k : κ → ℕ) :
    {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i}.ncard ≤
      {s : Finset α | (∀ i, #{v ∈ s | c v = i} = k i) ∧ #{v ∈ s | v ∉ R} ≤ d}.ncard := by
  classical
  by_cases hex : ∃ s₀ : Finset α, ∀ i, #{v ∈ s₀ | c v = i} = k i
  swap
  · have h0 : {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = k i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => hex ⟨s, hs.2⟩
    rw [h0, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨s₀, hs₀⟩ := hex
  have htype : ∀ s : Finset α, (∀ i, #{v ∈ s | c v = i} = k i) ↔ s.val.map c = s₀.val.map c := by
    intro s
    have h1 : ∀ (t : Finset α) i, (t.val.map c).count i = #{v ∈ t | c v = i} := fun t i => by
      rw [Multiset.count_map, card_def, filter_val]
      simp only [eq_comm]
    rw [Multiset.ext]
    simp only [h1, hs₀]
  have hcard : ∀ s : Finset α, s.val.map c = s₀.val.map c → #s = #s₀ := fun s hs => by
    simpa using congrArg Multiset.card hs
  simp only [htype]
  rcases le_or_gt #s₀ d with hd | hd
  · exact Set.ncard_le_ncard (fun s hs => ⟨hs.2, (card_filter_le _ _).trans
      ((hcard s hs.2).trans_le hd)⟩) (Set.toFinite _)
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  obtain ⟨g, hg, hg'⟩ := exists_colored_basis c R
  let e := Pi.basisFun ℚ α
  let T : Finset (Finset α) := {s | s.val.map c = s₀.val.map c}
  let X : Finset (Finset α) := {s ∈ T | s ∉ S}
  let Y : Finset (Finset α) := {s ∈ T | #{v ∈ s | v ∉ R} ≤ d}
  have h2 : #T ≤ #X + #Y := by
    refine card_le_card_add_card_of_mem_span e.ExteriorAlgebra g.ExteriorAlgebra fun s hs => ?_
    refine h.basis_mem_span hS c hr (m := s₀.val.map c) (by simpa using hd) hg hg'
      (fun s hs hsS => ?_) (fun s hs hsR => ?_) s (mem_filter.1 hs).2
    · exact subset_span (.inl ⟨s, mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ s, hs⟩, hsS⟩),
        rfl⟩)
    · exact subset_span (.inr ⟨s, mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ s, hs⟩, by
        convert hsR⟩), rfl⟩)
  have h3 : {s | s ∈ S ∧ s.val.map c = s₀.val.map c} = (({s ∈ T | s ∈ S} : Finset (Finset α)) :
      Set (Finset α)) := by
    ext s
    simp [T, and_comm]
  have h4 : {s : Finset α | s.val.map c = s₀.val.map c ∧ #{v ∈ s | v ∉ R} ≤ d} =
      (Y : Set (Finset α)) := by
    ext s
    simp [Y, T]
  rw [h3, h4, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have h5 : #{s ∈ T | s ∈ S} + #X = #T := card_filter_add_card_filter_not _
  omega

end TopComb.Leray
