module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TopComb.Arrangement.Zaslavsky.Regions

/-!
# Simplicial cones in the arrangement of a family of linear forms

Let `l i` be a finite family of linear forms on a vector space `V` over an ordered field. A family
`b` of vectors spans a *simplicial cone of the arrangement* if no hyperplane `ker (l i)` meets the
interior of the cone, and every facet of the cone lies in one of the hyperplanes.

* `AffineArrangement.exists_simplicialCone_pos`: if the hyperplanes have only the origin in common
  and the form `φ` vanishes on no ray of the arrangement, then there is a simplicial cone on which
  `φ` is positive. In the affine space `φ = 1` this is a bounded simplex that is not cut.
* `AffineArrangement.exists_top_simplicialCone`: for a form `t ≠ 0` and any form `ψ` there is a
  simplicial cone of the arrangement on the hyperplane `ker t` that remains, together with a ray `p`
  of the arrangement, a cone that is not cut. The form `ψ` is nonnegative on the cone in `ker t`,
  and `p` is a point with `t p = 1` on which `ψ` is largest among the rays.

The first result is proved by induction on the dimension: in a ray `p` closest to one of the
hyperplanes, a simplicial cone of the hyperplanes through `p` is cut off by this hyperplane. For the
second result `ψ` is replaced by a form close to it that is not zero on the finitely many rays.

## References

* R. W. Shannon, *Simplicial cells in arrangements of hyperplanes*, Geom. Dedicata 8 (1979),
  179–187.
* J.-P. Roudneff, B. Sturmfels, *Simplicial cells in arrangements and mutations of oriented
  matroids*, Geom. Dedicata 27 (1988), 153–170.
-/

@[expose] public section

open Module Set

namespace TopComb.AffineArrangement

universe u w

section Defs

variable {ι κ K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- The linear forms `l i` have only the zero vector as a common zero. -/
def HasTrivialKernel (l : ι → V →ₗ[K] K) : Prop := ∀ x, (∀ i, l i x = 0) → x = 0

/-- The vector `p` spans a one-dimensional intersection of hyperplanes `ker (l i)`. -/
def IsRayVector (l : ι → V →ₗ[K] K) (p : V) : Prop :=
  p ≠ 0 ∧ ∀ x, (∀ i, l i p = 0 → l i x = 0) → ∃ c : K, x = c • p

/-- The vectors `b k` span a simplicial cone of the arrangement of the hyperplanes `ker (l i)`: no
hyperplane separates two of the vectors, and for every `k` there is a hyperplane that contains all
the vectors except `b k`. -/
structure IsSimplicialCone (l : ι → V →ₗ[K] K) (b : κ → V) : Prop where
  /-- No form takes values of both signs on the vectors. -/
  sign : ∀ i, (∀ k, 0 ≤ l i (b k)) ∨ ∀ k, l i (b k) ≤ 0
  /-- Every facet of the cone lies in a hyperplane of the arrangement. -/
  wall : ∀ k, ∃ i, l i (b k) ≠ 0 ∧ ∀ m, m ≠ k → l i (b m) = 0

end Defs

variable {ι κ K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {l : ι → V →ₗ[K] K} {b : κ → V} {p : V}

theorem IsSimplicialCone.linearIndependent (h : IsSimplicialCone l b) : LinearIndependent K b := by
  classical
  rw [linearIndependent_iff']
  intro s c hc k hk
  obtain ⟨i, hi, h0⟩ := h.wall k
  have h1 := congrArg (l i) hc
  rw [map_sum, map_zero, Finset.sum_eq_single k (fun m _ hm => by rw [map_smul, h0 m hm, smul_zero])
    (fun h' => absurd hk h'), map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_right hi

/-- The vectors of a simplicial cone of full dimension are a basis. -/
theorem IsSimplicialCone.span_eq_top [Fintype κ] [FiniteDimensional K V] (h : IsSimplicialCone l b)
    (hκ : Fintype.card κ = finrank K V) : Submodule.span K (range b) = ⊤ :=
  h.linearIndependent.span_eq_top_of_card_eq_finrank' hκ

theorem IsSimplicialCone.exists_eq_sum [Fintype κ] [FiniteDimensional K V]
    (h : IsSimplicialCone l b) (hκ : Fintype.card κ = finrank K V) (x : V) :
    ∃ c : κ → K, x = ∑ k, c k • b k := by
  have hx : x ∈ Submodule.span K (range b) := h.span_eq_top hκ ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  exact ⟨c, hc.symm⟩

/-- The vectors that span a simplicial cone of full dimension are rays of the arrangement. -/
theorem IsSimplicialCone.isRayVector [Fintype κ] [FiniteDimensional K V] (h : IsSimplicialCone l b)
    (hκ : Fintype.card κ = finrank K V) (k : κ) : IsRayVector l (b k) := by
  classical
  refine ⟨h.linearIndependent.ne_zero k, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := h.exists_eq_sum hκ x
  refine ⟨c k, Finset.sum_eq_single k (fun m _ hm => ?_) fun h' => absurd (Finset.mem_univ k) h'⟩
  obtain ⟨i, hi, h0⟩ := h.wall m
  have h1 := hx i (h0 k hm.symm)
  rw [map_sum, Finset.sum_eq_single m (fun j _ hj => by rw [map_smul, h0 j hj, smul_zero])
    (fun h' => absurd (Finset.mem_univ m) h'), map_smul, smul_eq_mul] at h1
  rw [(mul_eq_zero.1 h1).resolve_right hi, zero_smul]

omit [LinearOrder K] in
theorem HasTrivialKernel.exists_ne_zero (h : HasTrivialKernel l) {x : V} (hx : x ≠ 0) :
    ∃ i, l i x ≠ 0 := by
  by_contra! h'
  exact hx (h x h')

omit [LinearOrder K] in
/-- If the forms have only the zero vector as a common zero, then every form different from zero is
not zero on some ray. -/
theorem HasTrivialKernel.exists_isRayVector [FiniteDimensional K V] (h : HasTrivialKernel l)
    {t : V →ₗ[K] K} (ht : t ≠ 0) : ∃ p, IsRayVector l p ∧ t p ≠ 0 := by
  -- a flat of least dimension on which `t` is not zero
  let F : V → Submodule K V := fun x => ⨅ i : {i // l i x = 0}, LinearMap.ker (l i)
  have hF : ∀ x y, y ∈ F x ↔ ∀ i, l i x = 0 → l i y = 0 := fun x y => by
    simp [F, Submodule.mem_iInf]
  obtain ⟨x₀, hx₀⟩ : ∃ x, t x ≠ 0 := by
    by_contra! h'
    exact ht (LinearMap.ext h')
  obtain ⟨p, hp, hmin⟩ := (measure fun x => finrank K (F x)).wf.has_min {x | t x ≠ 0} ⟨x₀, hx₀⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp (map_zero t)
  -- any two vectors of the flat on which `t` is not zero have the same zeros
  have key : ∀ y ∈ F p, t y ≠ 0 → ∀ i, l i y = 0 → l i p = 0 := by
    intro y hy hty i hi
    have h1 : F y ≤ F p := fun z hz => (hF p z).2 fun j hj => (hF y z).1 hz j ((hF p y).1 hy j hj)
    have h2 : F y = F p := Submodule.eq_of_le_of_finrank_le h1 (not_lt.1 (hmin y hty))
    exact (hF y p).1 (h2 ▸ (hF p p).2 fun _ h => h) i hi
  -- hence `t` has no zero in the flat
  have h0 : ∀ y ∈ F p, t y = 0 → y = 0 := by
    intro y hy hty
    by_contra hy0
    obtain ⟨i, hi⟩ := h.exists_ne_zero hy0
    have h1 : l i p ≠ 0 := fun h1 => hi ((hF p y).1 hy i h1)
    refine h1 (key (p - (l i p / l i y) • y) ?_ ?_ i ?_)
    · exact (F p).sub_mem ((hF p p).2 fun _ h => h) ((F p).smul_mem _ hy)
    · rwa [map_sub, map_smul, hty, smul_zero, sub_zero]
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self]
  refine ⟨p, ⟨hp0, fun x hx => ⟨t x / t p, ?_⟩⟩, hp⟩
  have hx' : x ∈ F p := (hF p x).2 hx
  rw [← sub_eq_zero]
  refine h0 _ ((F p).sub_mem hx' ((F p).smul_mem _ ((hF p p).2 fun _ h => h))) ?_
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp, sub_self]

section Local

/-! ### The arrangement near a ray -/

/-- The forms that vanish at `p`, restricted to the kernel of `φ`. -/
abbrev localForms (l : ι → V →ₗ[K] K) (p : V) (φ : V →ₗ[K] K) :
    {i // l i p = 0} → LinearMap.ker φ →ₗ[K] K := fun i => (l i).domRestrict (LinearMap.ker φ)

variable {φ : V →ₗ[K] K}

omit [LinearOrder K] in
theorem sub_smul_mem_ker (hφ : φ p = 1) (x : V) : x - φ x • p ∈ LinearMap.ker φ := by
  rw [LinearMap.mem_ker, map_sub, map_smul, hφ, smul_eq_mul, mul_one, sub_self]

omit [LinearOrder K] in
theorem IsRayVector.hasTrivialKernel_localForms (hp : IsRayVector l p) (hφ : φ p = 1) :
    HasTrivialKernel (localForms l p φ) := by
  rintro ⟨x, hx⟩ h
  obtain ⟨c, rfl⟩ := hp.2 x fun i hi => h ⟨i, hi⟩
  rw [LinearMap.mem_ker, map_smul, hφ, smul_eq_mul, mul_one] at hx
  exact Subtype.ext (by simp [hx])

omit [LinearOrder K] in
/-- A vector `x` that vanishes with `p` and with a ray `r` near `p` is a combination of both. -/
theorem exists_eq_add_smul (hφ : φ p = 1) {r : LinearMap.ker φ}
    (hr : IsRayVector (localForms l p φ) r) {x : V}
    (hx : ∀ i, l i p = 0 → l i r = 0 → l i x = 0) : ∃ c : K, x = φ x • p + c • (r : V) := by
  obtain ⟨c, hc⟩ := hr.2 ⟨_, sub_smul_mem_ker hφ x⟩ fun i hi => by
    change l i (x - φ x • p) = 0
    rw [map_sub, map_smul, i.2, smul_zero, sub_zero]
    exact hx i i.2 hi
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [Submodule.coe_smul] at this
  rw [← this, add_sub_cancel]

omit [LinearOrder K] in
/-- The point in which a line through `p`, in the direction of a ray near `p`, meets another
hyperplane, is a ray of the arrangement. -/
theorem isRayVector_add_smul (hφ : φ p = 1) {r : LinearMap.ker φ}
    (hr : IsRayVector (localForms l p φ) r) {i : ι} {s : K} (hi : l i r ≠ 0)
    (h0 : l i (p + s • (r : V)) = 0) : IsRayVector l (p + s • (r : V)) := by
  have hφr : φ r = 0 := r.2
  refine ⟨fun h => ?_, fun x hx => ⟨φ x, ?_⟩⟩
  · have := congrArg φ h
    rw [map_add, map_smul, hφ, hφr, smul_zero, add_zero, map_zero] at this
    exact one_ne_zero this
  · obtain ⟨c, hc⟩ := exists_eq_add_smul hφ hr (x := x) fun m hm hmr =>
      hx m (by rw [map_add, map_smul, hm, hmr, smul_zero, add_zero])
    have h1 := hx i h0
    rw [hc, map_add, map_smul, map_smul] at h1
    rw [map_add, map_smul] at h0
    have h2 : (c - φ x * s) * l i r = 0 := by
      simp only [smul_eq_mul] at h0 h1
      linear_combination h1 - φ x * h0
    have h3 : c = φ x * s := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hi)
    conv_lhs => rw [hc, h3]
    rw [smul_add, smul_smul]

omit [LinearOrder K] in
/-- A ray near `p` in a hyperplane `ker t` that does not contain `p` is a ray of the arrangement
extended by this hyperplane. -/
theorem isRayVector_of_localForms (hφ : φ p = 1) {r : LinearMap.ker φ}
    (hr : IsRayVector (localForms l p φ) r) {t : V →ₗ[K] K} (hp : t p ≠ 0) (ht : t r = 0) {x : V}
    (hx : ∀ i, l i r = 0 → l i x = 0) (hxt : t x = 0) : ∃ c : K, x = c • (r : V) := by
  obtain ⟨c, hc⟩ := exists_eq_add_smul hφ hr (x := x) fun i _ h => hx i h
  refine ⟨c, ?_⟩
  rw [hc, map_add, map_smul, map_smul, ht, smul_zero, add_zero] at hxt
  have h1 : φ x = 0 := (mul_eq_zero.1 hxt).resolve_right hp
  rwa [h1, zero_smul, zero_add] at hc

end Local

section Finiteness

variable [Finite ι]

omit [LinearOrder K] in
/-- There are finitely many vectors such that every ray is a multiple of one of them. -/
theorem exists_finite_rays (l : ι → V →ₗ[K] K) :
    ∃ N : Set V, N.Finite ∧ 0 ∉ N ∧ ∀ p, IsRayVector l p → ∃ q ∈ N, ∃ c : K, c ≠ 0 ∧ p = c • q := by
  classical
  let f : Set ι → V := fun S =>
    if h : ∃ q, IsRayVector l q ∧ {i | l i q = 0} = S then h.choose else 0
  refine ⟨range f \ {0}, (finite_range f).subset sdiff_subset, fun h => h.2 rfl, fun p hp => ?_⟩
  have h : ∃ q, IsRayVector l q ∧ {i | l i q = 0} = {i | l i p = 0} := ⟨p, hp, rfl⟩
  have hf : f {i | l i p = 0} = h.choose := dite_eq_left h
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨c, hc⟩ := h1.2 p fun i hi => h2.subset hi
  refine ⟨_, ⟨⟨_, hf⟩, h1.1⟩, c, ?_, hc⟩
  rintro rfl
  exact hp.1 (by rw [hc, zero_smul])

omit [LinearOrder K] in
/-- Only finitely many rays have a given nonzero value under a linear form. -/
theorem finite_isRayVector (l : ι → V →ₗ[K] K) (t : V →ₗ[K] K) :
    {p | IsRayVector l p ∧ t p = 1}.Finite := by
  refine Finite.of_finite_image (f := fun p => {i | l i p = 0}) (toFinite _) ?_
  rintro p ⟨hp, hpt⟩ q ⟨hq, hqt⟩ h
  obtain ⟨c, hc⟩ := hp.2 q fun i hi => h.subset hi
  rw [hc, map_smul, hpt, smul_eq_mul, mul_one] at hqt
  rw [hc, hqt, one_smul]

end Finiteness

variable [IsStrictOrderedRing K]

/-- For a linear form `ψ` and a finite set of vectors different from zero there is a linear form
that is not zero on these vectors, and that has the sign of `ψ` where `ψ` is not zero. -/
theorem exists_form_near (ψ : V →ₗ[K] K) {N : Set V} (hN : N.Finite) (h0 : 0 ∉ N) :
    ∃ φ : V →ₗ[K] K, ∀ q ∈ N, φ q ≠ 0 ∧ (0 < ψ q → 0 < φ q) ∧ (ψ q < 0 → φ q < 0) := by
  have := hN.to_subtype
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  obtain ⟨f, hf⟩ := exists_dual_forall_apply_ne_zero (K := K) (fun q : N => (q : V))
    fun q hq => h0 (hq ▸ q.2)
  suffices h : ∀ S : Set V, S.Finite → S ⊆ N → ∃ ε > (0 : K), ∀ c, |c| ≤ ε → ∀ q ∈ S,
      ψ q ≠ 0 → SignType.sign (ψ q + c * f q) = SignType.sign (ψ q) by
    obtain ⟨ε, hε, h⟩ := h N hN Subset.rfl
    refine ⟨ψ + ε • f, fun q hq => ?_⟩
    have h1 := h ε (abs_of_pos hε).le q hq
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun h2 => ?_, fun h2 => ?_, fun h2 => ?_⟩
    · by_cases h3 : ψ q = 0
      · rw [h3, zero_add] at h2
        exact hf ⟨q, hq⟩ ((mul_eq_zero.1 h2).resolve_left hε.ne')
      · rw [h2, sign_zero, eq_comm, sign_eq_zero_iff] at h1
        exact h3 (h1 h3)
    · rw [← sign_eq_one_iff, h1 h2.ne', sign_eq_one_iff]
      exact h2
    · rw [← sign_eq_neg_one_iff, h1 h2.ne, sign_eq_neg_one_iff]
      exact h2
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨1, one_pos, fun _ _ q hq => absurd hq (notMem_empty q)⟩
  | @insert a S _ _ ih =>
    intro hSN
    obtain ⟨ε, hε, h⟩ := ih ((subset_insert a S).trans hSN)
    by_cases ha : ψ a = 0
    · refine ⟨ε, hε, fun c hc q hq hq0 => ?_⟩
      rcases hq with rfl | hq
      · exact absurd ha hq0
      · exact h c hc q hq hq0
    · obtain ⟨δ, hδ, h'⟩ := exists_pos_sign_add ha (f a)
      refine ⟨min ε δ, lt_min hε hδ, fun c hc q hq hq0 => ?_⟩
      rcases hq with rfl | hq
      · exact h' c (hc.trans (min_le_right _ _))
      · exact h c (hc.trans (min_le_left _ _)) q hq hq0

private theorem exists_simplicialCone_pos_aux (d : ℕ) : ∀ {ι : Type u} {V : Type w} [Finite ι]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {l : ι → V →ₗ[K] K} {φ : V →ₗ[K] K},
    finrank K V = d → HasTrivialKernel l → (∀ p, IsRayVector l p → φ p ≠ 0) →
      ∃ b : Fin d → V, IsSimplicialCone l b ∧ ∀ k, 0 < φ (b k) := by
  induction d with
  | zero =>
    intro ι V _ _ _ _ l φ _ _ _
    exact ⟨Fin.elim0, ⟨fun i => Or.inl fun k => k.elim0, fun k => k.elim0⟩, fun k => k.elim0⟩
  | succ d ih =>
    intro ι V _ _ _ _ l φ hd hl hφ
    -- a form of the family
    obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
      have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
      exact exists_ne 0
    obtain ⟨g, hgx⟩ := hl.exists_ne_zero hx
    have hg0 : l g ≠ 0 := fun h => hgx (by rw [h, LinearMap.zero_apply])
    -- the ray closest to its hyperplane
    have hfin : {p | (IsRayVector l p ∧ φ p = 1) ∧ l g p ≠ 0}.Finite :=
      (finite_isRayVector l φ).subset fun p hp => hp.1
    obtain ⟨p, ⟨⟨hp, hp1⟩, hgp⟩, hmin⟩ := hfin.exists_minimalFor (fun p => |l g p|) _ (by
      obtain ⟨q, hq, hgq⟩ := hl.exists_isRayVector hg0
      have h1 := hφ q hq
      refine ⟨(φ q)⁻¹ • q, ⟨⟨smul_ne_zero (inv_ne_zero h1) hq.1, fun x hx => ?_⟩, ?_⟩, ?_⟩
      · obtain ⟨c, hc⟩ := hq.2 x fun i hi => hx i (by rw [map_smul, hi, smul_zero])
        exact ⟨c * φ q, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ h1, mul_one, hc]⟩
      · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h1]
      · rw [map_smul, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero h1) hgq)
    -- the form of the family, positive at `p`
    obtain ⟨G, hG, hGp⟩ : ∃ G : V →ₗ[K] K, (∀ y, |G y| = |l g y| ∧ (G y = 0 ↔ l g y = 0)) ∧
        0 < G p := by
      rcases hgp.lt_or_gt with h | h
      · exact ⟨-l g, fun y => ⟨abs_neg _, neg_eq_zero⟩, neg_pos.2 h⟩
      · exact ⟨l g, fun y => ⟨rfl, Iff.rfl⟩, h⟩
    -- the induction hypothesis for the hyperplanes through `p`
    have hW : finrank K (LinearMap.ker φ) = d := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun c =>
        ⟨c • p, by rw [map_smul, hp1, smul_eq_mul, mul_one]⟩
      rw [h2, finrank_top, finrank_self, hd] at h1
      omega
    obtain ⟨r, hr, hrG⟩ := ih (l := localForms l p φ) (φ := (-G).domRestrict (LinearMap.ker φ)) hW
      (hp.hasTrivialKernel_localForms hp1) (fun w hw hGw => by
        have h1 : l g w = 0 := ((hG w).2.1 (neg_eq_zero.1 hGw))
        refine hφ (w : V) ⟨fun h => hw.1 (Subtype.ext h), fun x hx => ?_⟩ w.2
        exact isRayVector_of_localForms hp1 hw hgp h1 hx (hx g h1))
    have hrG' : ∀ k, G (r k) < 0 := fun k => neg_pos.1 (hrG k)
    have hray : ∀ k, IsRayVector (localForms l p φ) (r k) :=
      hr.isRayVector (by rw [Fintype.card_fin, hW])
    let a : Fin d → K := fun k => G p / -G (r k)
    have ha : ∀ k, 0 < a k := fun k => div_pos hGp (neg_pos.2 (hrG' k))
    have haG : ∀ k, G p + a k * G (r k) = 0 := fun k => by
      have := (hrG' k).ne
      simp only [a]
      field_simp
      ring
    -- no hyperplane separates `p` from the points on the hyperplane of `g`
    have hsep : ∀ i k, l i p ≠ 0 → 0 ≤ l i p * l i (p + a k • (r k : V)) := by
      intro i k hi
      by_contra! hlt
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hik : l i (r k) ≠ 0 := by
        intro h
        rw [h, mul_zero, add_zero] at hlt
        exact absurd hlt (not_lt.2 (mul_self_nonneg _))
      have hneg : l i p * l i (r k) < 0 := by
        have h1 := mul_self_pos.2 hi
        have h2 : a k * (l i p * l i (r k)) < 0 := by linarith
        exact (mul_neg_iff.1 h2).elim (fun h => h.2) fun h => absurd h.1 (ha k).not_gt
      let s : K := -(l i p) / l i (r k)
      have hs : l i p + s * l i (r k) = 0 := by simp only [s]; field_simp; ring
      have hs0 : 0 < s := by
        have h1 : s * (l i p * l i (r k)) = -(l i p * l i p) := by linear_combination l i p * hs
        have h2 := mul_self_pos.2 hi
        exact (pos_iff_pos_of_mul_pos (a := s) (b := -(l i p * l i (r k)))
          (by linarith)).2 (neg_pos.2 hneg)
      have hsa : s < a k := by
        have h1 : (a k - s) * (l i p * l i (r k)) < 0 := by
          have h2 : l i p * (l i p + s * l i (r k)) = 0 := by rw [hs, mul_zero]
          linarith
        by_contra! h3
        exact absurd h1 (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h3) hneg.le))
      have hz : IsRayVector l (p + s • (r k : V)) := isRayVector_add_smul hp1 (hray k) hik (by
        rw [map_add, map_smul, smul_eq_mul, hs])
      have hGz : G (p + s • (r k : V)) = G p + s * G (r k) := by
        rw [map_add, map_smul, smul_eq_mul]
      have h1 : 0 < G (p + s • (r k : V)) := by
        rw [hGz]
        have := mul_lt_mul_of_neg_right hsa (hrG' k)
        linarith [haG k]
      have h2 : G (p + s • (r k : V)) < G p := by
        rw [hGz]
        linarith [mul_neg_of_pos_of_neg hs0 (hrG' k)]
      have h3 := hmin ⟨⟨hz, by
        rw [map_add, map_smul, hp1, show φ (r k) = 0 from (r k).2, smul_zero, add_zero]⟩,
        fun h => h1.ne' ((hG _).2.2 h)⟩ (by
          simp only
          rw [← (hG _).1, ← (hG _).1, abs_of_pos h1, abs_of_pos hGp]
          exact h2.le)
      simp only [← (hG _).1, abs_of_pos h1, abs_of_pos hGp] at h3
      exact absurd h2 (not_lt.2 h3)
    refine ⟨Fin.cons p fun k => p + a k • (r k : V), ⟨fun i => ?_, fun k => ?_⟩, fun k => ?_⟩
    · by_cases hi : l i p = 0
      · have h1 : ∀ k, l i (p + a k • (r k : V)) = a k * l i (r k) := fun k => by
          rw [map_add, map_smul, hi, zero_add, smul_eq_mul]
        rcases hr.sign ⟨i, hi⟩ with h | h
        · refine Or.inl (Fin.cases hi.ge fun k => ?_)
          rw [Fin.cons_succ, h1]
          exact mul_nonneg (ha k).le (h k)
        · refine Or.inr (Fin.cases hi.le fun k => ?_)
          rw [Fin.cons_succ, h1]
          exact mul_nonpos_of_nonneg_of_nonpos (ha k).le (h k)
      · rcases Ne.lt_or_gt hi with h | h
        · refine Or.inr (Fin.cases h.le fun k => ?_)
          rw [Fin.cons_succ]
          exact nonpos_of_mul_nonneg_right (hsep i k hi) h
        · refine Or.inl (Fin.cases h.le fun k => ?_)
          rw [Fin.cons_succ]
          exact nonneg_of_mul_nonneg_right (hsep i k hi) h
    · induction k using Fin.cases with
      | zero =>
        refine ⟨g, hgp, Fin.cases (fun h => absurd rfl h) fun m _ => ?_⟩
        rw [Fin.cons_succ, ← (hG _).2, map_add, map_smul, smul_eq_mul]
        exact haG m
      | succ k =>
        obtain ⟨i, hi, h0⟩ := hr.wall k
        refine ⟨i, ?_, Fin.cases (fun _ => i.2) fun m hm => ?_⟩
        · rw [Fin.cons_succ, map_add, map_smul, i.2, zero_add]
          exact mul_ne_zero (ha k).ne' hi
        · rw [Fin.cons_succ, map_add, map_smul, i.2, zero_add]
          exact mul_eq_zero_of_right _ (h0 m fun h => hm (by rw [h]))
    · refine Fin.cases (by rw [Fin.cons_zero, hp1]; exact one_pos) (fun k => ?_) k
      rw [Fin.cons_succ, map_add, map_smul, hp1, show φ (r k) = 0 from (r k).2, smul_zero, add_zero]
      exact one_pos

/-- **A bounded simplex in an affine arrangement.** If the forms `l i` have only the zero vector as
a common zero, and `φ` vanishes on no ray of the arrangement, then the arrangement has a simplicial
cone of full dimension on which `φ` is positive. -/
theorem exists_simplicialCone_pos [Finite ι] [FiniteDimensional K V] {φ : V →ₗ[K] K}
    (hl : HasTrivialKernel l) (hφ : ∀ p, IsRayVector l p → φ p ≠ 0) :
    ∃ b : Fin (finrank K V) → V, IsSimplicialCone l b ∧ ∀ k, 0 < φ (b k) :=
  exists_simplicialCone_pos_aux _ rfl hl hφ

/-- **The top of an affine arrangement.** Let the forms `l i` have only the zero vector as a common
zero, let `t ≠ 0` and let `ψ` be any form. In the affine space `t = 1` there is a vertex `p` of the
arrangement on which `ψ` is largest, and a simplicial cone with apex `p` that is not cut by the
arrangement and on which `ψ` is largest at a point of infinity: the directions `r k` of its edges
lie in `ker t`, and `ψ` is nonnegative on them. -/
theorem exists_top_simplicialCone [Finite ι] [FiniteDimensional K V] {n : ℕ}
    (hn : finrank K V = n + 1) (hl : HasTrivialKernel l) {t : V →ₗ[K] K} (ht : t ≠ 0)
    (ψ : V →ₗ[K] K) :
    ∃ (p : V) (r : Fin n → V), IsRayVector l p ∧ t p = 1 ∧ (∀ k, t (r k) = 0) ∧
      (∀ q, IsRayVector l q → t q = 1 → ψ q ≤ ψ p) ∧ (∀ k, 0 ≤ ψ (r k)) ∧
      (∀ i, (0 ≤ l i p ∧ ∀ k, 0 ≤ l i (r k)) ∨ (l i p ≤ 0 ∧ ∀ k, l i (r k) ≤ 0)) ∧
      ∀ k, ∃ i, l i p = 0 ∧ l i (r k) ≠ 0 ∧ ∀ m, m ≠ k → l i (r m) = 0 := by
  -- the rays of the arrangement, extended by `t`, and the differences of the vertices
  let lt : Option ι → V →ₗ[K] K := fun o => o.elim t l
  obtain ⟨N, hN, hN0, hNr⟩ := exists_finite_rays lt
  have hP := finite_isRayVector l t
  set P := {p | IsRayVector l p ∧ t p = 1} with hPdef
  obtain ⟨φ, hφ⟩ := exists_form_near ψ
    ((hN.union ((hP.prod hP).image fun x => x.1 - x.2)).subset
      (sdiff_subset (t := {0}))) fun h => h.2 rfl
  have hφN : ∀ q ∈ N, φ q ≠ 0 ∧ (0 < ψ q → 0 < φ q) ∧ (ψ q < 0 → φ q < 0) := fun q hq =>
    hφ q ⟨Or.inl hq, fun h => hN0 (h ▸ hq)⟩
  have hray : ∀ q, IsRayVector lt q → φ q ≠ 0 ∧ (0 < φ q → 0 ≤ ψ q) := by
    intro q hq
    obtain ⟨q', hq', c, hc, rfl⟩ := hNr q hq
    obtain ⟨h1, h2, h3⟩ := hφN q' hq'
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine ⟨mul_ne_zero hc h1, fun h => ?_⟩
    by_contra! h4
    rcases mul_neg_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact absurd h (mul_neg_of_pos_of_neg h5 (h3 h6)).not_gt
    · exact absurd h (mul_neg_of_neg_of_pos h5 (h2 h6)).not_gt
  -- the vertex on which `φ` is largest
  obtain ⟨p, ⟨hp, hpt⟩, hmax⟩ := hP.exists_maximalFor φ _ (by
    obtain ⟨q, hq, h1⟩ := hl.exists_isRayVector ht
    refine ⟨(t q)⁻¹ • q, ⟨smul_ne_zero (inv_ne_zero h1) hq.1, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨c, hc⟩ := hq.2 x fun i hi => hx i (by rw [map_smul, hi, smul_zero])
      exact ⟨c * t q, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ h1, mul_one, hc]⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h1])
  have hmax' : ∀ q, IsRayVector l q → t q = 1 → φ q ≤ φ p := fun q hq hqt => by
    by_contra! h
    exact absurd (hmax ⟨hq, hqt⟩ h.le) (not_le.2 h)
  have hW : finrank K (LinearMap.ker t) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker t
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective ht), finrank_top, finrank_self, hn] at h1
    omega
  have hlt : ∀ w : LinearMap.ker t, IsRayVector (localForms l p t) w → IsRayVector lt w :=
    fun w hw => ⟨fun h => hw.1 (Subtype.ext h), fun x hx => isRayVector_of_localForms hpt hw
      (hpt ▸ one_ne_zero) w.2 (fun i hi => hx (some i) hi) (hx none w.2)⟩
  obtain ⟨r, hr, hrφ⟩ := exists_simplicialCone_pos_aux n (l := localForms l p t)
    (φ := φ.domRestrict (LinearMap.ker t)) hW (hp.hasTrivialKernel_localForms hpt)
    fun w hw => (hray w (hlt w hw)).1
  have hrr : ∀ k, IsRayVector (localForms l p t) (r k) :=
    hr.isRayVector (by rw [Fintype.card_fin, hW])
  have hsep : ∀ i k, l i p ≠ 0 → 0 ≤ l i p * l i (r k) := by
    intro i k hi
    by_contra! hneg
    have hik : l i (r k) ≠ 0 := right_ne_zero_of_mul hneg.ne
    let s : K := -(l i p) / l i (r k)
    have hs : l i p + s * l i (r k) = 0 := by simp only [s]; field_simp; ring
    have hs0 : 0 < s := by
      have h1 : s * (l i p * l i (r k)) = -(l i p * l i p) := by linear_combination l i p * hs
      have h2 := mul_self_pos.2 hi
      exact (pos_iff_pos_of_mul_pos (a := s) (b := -(l i p * l i (r k)))
        (by linarith)).2 (neg_pos.2 hneg)
    have hz : IsRayVector l (p + s • (r k : V)) := isRayVector_add_smul hpt (hrr k) hik (by
      rw [map_add, map_smul, smul_eq_mul, hs])
    have h1 := hmax' _ hz (by
      rw [map_add, map_smul, hpt, show t (r k) = 0 from (r k).2, smul_zero, add_zero])
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : 0 < φ (r k) := hrφ k
    linarith [mul_pos hs0 h2]
  refine ⟨p, fun k => r k, hp, hpt, fun k => (r k).2, fun q hq hqt => ?_,
    fun k => (hray _ (hlt _ (hrr k))).2 (hrφ k), fun i => ?_, fun k => ?_⟩
  · by_contra! h
    have h1 : 0 < ψ (q - p) := by rwa [map_sub, sub_pos]
    have h2 := (hφ (q - p) ⟨Or.inr ⟨(q, p), ⟨⟨hq, hqt⟩, hp, hpt⟩, rfl⟩, fun h => by
      rw [h, map_zero] at h1
      exact h1.false⟩).2.1 h1
    rw [map_sub, sub_pos] at h2
    exact absurd (hmax' q hq hqt) (not_le.2 h2)
  · by_cases hi : l i p = 0
    · exact (hr.sign ⟨i, hi⟩).imp (fun h => ⟨hi.ge, h⟩) fun h => ⟨hi.le, h⟩
    · rcases Ne.lt_or_gt hi with h | h
      · exact Or.inr ⟨h.le, fun k => nonpos_of_mul_nonneg_right (hsep i k hi) h⟩
      · exact Or.inl ⟨h.le, fun k => nonneg_of_mul_nonneg_right (hsep i k hi) h⟩
  · obtain ⟨i, hi, h0⟩ := hr.wall k
    exact ⟨i, i.2, hi, h0⟩

end TopComb.AffineArrangement
