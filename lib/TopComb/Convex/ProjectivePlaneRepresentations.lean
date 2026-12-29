module

public import TopComb.Combinatorics.ProjectivePlaneExpansion
public import TopComb.Combinatorics.ProjectivePlaneIncidences
public import TopComb.Convex.PositiveFractionSelection
public import TopComb.Leray.UnionClosedFaces
public import TopComb.VanKampen.Representability

/-!
# Finite projective planes are not representable by convex sets

A family of subsets `F i` of a set `X` is *representable by convex sets* in `ℝ^d` if there are
convex sets `C i` in `ℝ^d` such that finitely many of the sets `C i` have a common point if and only
if the corresponding sets `F i` have a common point. M. Tancer, *Non-representability of finite
projective planes by convex sets*, Proc. Amer. Math. Soc. 138 (2010), 3285–3291 (arXiv:0908.4038),
shows that the lines of a projective plane of large order are not representable in `ℝ^d`.

* `TopComb.IsRepresentableByConvexSets`: the definition;
  `TopComb.isRepresentableByConvexSets_card`: every family of subsets of a set with `n` elements is
  representable in `ℝ^n`, so the dimension has to be fixed in the theorem;
* `TopComb.exists_forall_not_isRepresentableByConvexSets`: **Theorem 1.1**;
* `TopComb.collinearComplex`: the simplicial complex of the collinear sets of points;
  `TopComb.isCollapsible_two_collinearComplex`,
  `TopComb.exists_forall_not_isRepresentable_collinearComplex`: **Corollary 1.2**, this complex is
  `2`-collapsible and, for a large order, not `d`-representable;
* `TopComb.exists_isCollapsible_two_not_isRepresentable`,
  `TopComb.not_exists_forall_isCollapsible_isRepresentable`: for every `d` there are
  `2`-collapsible complexes that are not `d`-representable, and so there is no function `f` such
  that all `d`-collapsible complexes are `f d`-representable. This answers a question of N. Alon,
  G. Kalai, J. Matoušek and R. Meshulam.

The proof follows the paper: a representation gives a point `x p` for every point `p` of the plane.
By the positive-fraction selection lemma there are a point `a` and `d + 1` large sets of points of
the plane such that `a` is in the convex hull of the points `x p` for every choice of one point `p`
in each of these sets. Almost all lines meet all of these sets, so `a` belongs to almost all of the
convex sets, but the plane has no point on so many lines. The selection lemma of the library is for
points in arbitrary position, so that the convex sets can be used as they are.
-/

@[expose] public section

open Finset Configuration

namespace TopComb

/-! ### Representations by convex sets -/

/-- The sets `F i` are **representable by convex sets** in `ℝ^d` if there are convex sets `C i` such
that for every nonempty finite set `s` of indices the sets `C i`, `i ∈ s`, have a common point if
and only if the sets `F i`, `i ∈ s`, have a common point. -/
def IsRepresentableByConvexSets {ι X : Type*} (F : ι → Set X) (d : ℕ) : Prop :=
  ∃ C : ι → Set (Fin d → ℝ), (∀ i, Convex ℝ (C i)) ∧
    ∀ s : Finset ι, s.Nonempty → ((⋂ i ∈ s, C i).Nonempty ↔ (⋂ i ∈ s, F i).Nonempty)

/-- Every family of subsets of `{1, …, n}` is representable by convex sets in `ℝ^n`: take the
convex hulls of the corresponding sets of unit vectors. -/
theorem isRepresentableByConvexSets_card {ι : Type*} {n : ℕ} (F : ι → Set (Fin n)) :
    IsRepresentableByConvexSets F n := by
  classical
  refine ⟨fun i => convexHull ℝ ((fun p => Pi.single p (1 : ℝ)) '' F i),
    fun i => convex_convexHull ℝ _, fun s hs => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    rw [Set.mem_iInter₂] at hx
    have h1 : ∀ i ∈ s, ∑ p, x p = 1 ∧ ∀ p ∉ F i, x p = 0 := fun i hi => by
      have h2 : Convex ℝ {x : Fin n → ℝ | ∑ p, x p = 1 ∧ ∀ p ∉ F i, x p = 0} := by
        rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b - - hab
        refine ⟨?_, fun p hp => by simp [hy' p hp, hz' p hp]⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hy, hz, mul_one, mul_one, hab]
      refine convexHull_min ?_ h2 (hx i hi)
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨by simp, fun p' hp' => Pi.single_eq_of_ne ?_ 1⟩
      rintro rfl
      exact hp' hp
    obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero ((h1 i₀ hi₀).1.trans_ne one_ne_zero)
    refine ⟨p, Set.mem_iInter₂.2 fun i hi => ?_⟩
    by_contra h
    exact hp ((h1 i hi).2 p h)
  · rintro ⟨p, hp⟩
    rw [Set.mem_iInter₂] at hp
    exact ⟨Pi.single p 1, Set.mem_iInter₂.2 fun i hi =>
      subset_convexHull ℝ _ ⟨p, hp i hi, rfl⟩⟩

/-- **Finite projective planes of large order are not representable by convex sets** (M. Tancer,
*Non-representability of finite projective planes by convex sets*, arXiv:0908.4038, Theorem 1.1):
for every `d` there is a number `q₀` such that the lines of a finite projective plane of order
`q ≥ q₀` are not representable by convex sets in `ℝ^d`. -/
theorem exists_forall_not_isRepresentableByConvexSets (d : ℕ) : ∃ q₀ : ℕ,
    ∀ {𝓟 𝓛 : Type*} [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛] [Finite 𝓟] [Finite 𝓛],
      q₀ ≤ ProjectivePlane.order 𝓟 𝓛 →
        ¬ IsRepresentableByConvexSets (fun l : 𝓛 => {p : 𝓟 | p ∈ l}) d := by
  classical
  obtain ⟨c, hc, hsel⟩ := exists_positive_fraction_selection d
  refine ⟨⌈1 + (d + 1) / c⌉₊, fun {𝓟 𝓛} _ _ _ _ hq ⟨C, hC, hrep⟩ => ?_⟩
  have := Fintype.ofFinite 𝓟
  have := Fintype.ofFinite 𝓛
  set q := ProjectivePlane.order 𝓟 𝓛
  have hn : (Fintype.card 𝓟 : ℝ) = q ^ 2 + q + 1 := by
    exact_mod_cast ProjectivePlane.card_points 𝓟 𝓛
  have hn' : (Fintype.card 𝓛 : ℝ) = q ^ 2 + q + 1 := by
    exact_mod_cast ProjectivePlane.card_lines 𝓟 𝓛
  have hn0 : (0 : ℝ) < Fintype.card 𝓟 := by rw [hn]; positivity
  -- a point of the space for every point of the plane
  have hx : ∀ p : 𝓟, ∃ x : Fin d → ℝ, ∀ l : 𝓛, p ∈ l → x ∈ C l := fun p => by
    have h1 : 0 < lineCount 𝓛 p := by
      have := ProjectivePlane.two_lt_lineCount 𝓛 p
      omega
    have h2 : ({l : 𝓛 | p ∈ l} : Finset 𝓛).Nonempty := by
      rw [lineCount, Nat.card_pos_iff] at h1
      obtain ⟨⟨l, hl⟩⟩ := h1.1
      exact ⟨l, by simpa using hl⟩
    obtain ⟨x, hx⟩ := (hrep _ h2).2 ⟨p, by simp⟩
    exact ⟨x, fun l hl => Set.mem_iInter₂.1 hx l (by simpa using hl)⟩
  choose x hx using hx
  obtain ⟨a, Z, hZ, ha⟩ := hsel (E := Fin d → ℝ) (V := 𝓟) (by simp) fun _ => x
  -- the lines that meet all sets `Z i`
  let M : Fin (d + 1) → Finset 𝓛 := fun i => {l | ∀ p ∈ Z i, p ∉ l}
  let G : Finset 𝓛 := {l | ∀ i, ∃ p ∈ Z i, p ∈ l}
  have haG : ∀ l ∈ G, a ∈ C l := fun l hl => by
    simp only [G, mem_filter, mem_univ, true_and] at hl
    choose v hv hvl using hl
    refine convexHull_min ?_ (hC l) (ha v hv)
    rintro _ ⟨i, rfl⟩
    exact hx _ l (hvl i)
  have hG : (#G : ℝ) ≤ q + 1 := by
    rcases G.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨p, hp⟩ := (hrep G h).1 ⟨a, Set.mem_iInter₂.2 haG⟩
      rw [Set.mem_iInter₂] at hp
      have h1 : #G ≤ lineCount 𝓛 p := by
        rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact card_le_card fun l hl => by simpa using hp l hl
      rw [ProjectivePlane.lineCount_eq 𝓛 p] at h1
      exact_mod_cast h1
  have hs : √(Fintype.card 𝓟 : ℝ) ≤ q + 1 := by
    rw [Real.sqrt_le_left (by positivity), hn]
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hM : ∀ i, (#(M i) : ℝ) ≤ (q + 1) / c := fun i => by
    have h1 : (0 : ℝ) < #(Z i) := (mul_pos hc hn0).trans_le (hZ i)
    have h2 := card_filter_forall_notMem_le_div (𝓛 := 𝓛) (card_pos.1 (by exact_mod_cast h1))
    refine h2.trans ?_
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn0.ne', ← Real.sqrt_eq_rpow]
    rw [div_le_div_iff₀ h1 hc]
    calc √(Fintype.card 𝓟 : ℝ) * Fintype.card 𝓟 * c
        = √(Fintype.card 𝓟 : ℝ) * (c * Fintype.card 𝓟) := by ring
      _ ≤ (q + 1) * #(Z i) := by gcongr; exact hZ i
  have hcov : (univ : Finset 𝓛) ⊆ G ∪ univ.biUnion M := fun l _ => by
    by_contra h
    simp only [G, M, mem_union, mem_filter, mem_univ, true_and, mem_biUnion, not_or, not_exists,
      not_forall, not_not] at h
    obtain ⟨⟨i, hi⟩, h2⟩ := h
    obtain ⟨p, hp, hpl⟩ := h2 i
    exact hi p ⟨hp, hpl⟩
  have hsum : (Fintype.card 𝓛 : ℝ) ≤ (q + 1) + (d + 1) * ((q + 1) / c) := by
    have h1 : Fintype.card 𝓛 ≤ #G + ∑ i, #(M i) :=
      (card_le_card hcov).trans ((card_union_le _ _).trans (by gcongr; exact card_biUnion_le))
    have h2 : ∑ i, (#(M i) : ℝ) ≤ (d + 1) * ((q + 1) / c) := by
      refine (sum_le_sum fun i _ => hM i).trans ?_
      simp
    have h3 : (Fintype.card 𝓛 : ℝ) ≤ #G + ∑ i, (#(M i) : ℝ) := by exact_mod_cast h1
    linarith
  have hq' : 1 + (d + 1) / c ≤ (q : ℝ) := Nat.ceil_le.1 hq
  rw [hn'] at hsum
  have h1 : (q + 1 : ℝ) + (d + 1) * ((q + 1) / c) = (1 + (d + 1) / c) * (q + 1) := by ring
  rw [h1] at hsum
  nlinarith [mul_le_mul_of_nonneg_right hq' (by positivity : (0 : ℝ) ≤ q + 1)]

/-! ### The complex of collinear sets -/

/-- The simplicial complex of the nonempty sets of points of `𝓟` that are contained in a line. -/
def collinearComplex (𝓟 𝓛 : Type*) [Membership 𝓟 𝓛] : PreAbstractSimplicialComplex 𝓟 where
  faces := {s | s.Nonempty ∧ ∃ l : 𝓛, ∀ p ∈ s, p ∈ l}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h p hp => h p (hts hp)⟩⟩

theorem mem_collinearComplex {𝓟 𝓛 : Type*} [Membership 𝓟 𝓛] {s : Finset 𝓟} :
    s ∈ collinearComplex 𝓟 𝓛 ↔ s.Nonempty ∧ ∃ l : 𝓛, ∀ p ∈ s, p ∈ l := Iff.rfl

/-- **The complex of collinear sets is `2`-collapsible** (arXiv:0908.4038, Corollary 1.2, first
part). The empty set is a face of a complex in this statement. -/
theorem isCollapsible_two_collinearComplex (𝓟 𝓛 : Type*) [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛]
    [Finite 𝓟] : Leray.IsCollapsible 2 (insert ∅ (collinearComplex 𝓟 𝓛).faces) := by
  classical
  have h1 : insert ∅ (collinearComplex 𝓟 𝓛).faces = {s | ∃ l : 𝓛, ∀ p ∈ s, p ∈ l} := by
    ext s
    constructor
    · rintro (rfl | hs)
      · obtain ⟨_, _, _, l, _⟩ := ProjectivePlane.exists_config (P := 𝓟) (L := 𝓛)
        exact ⟨l, by simp⟩
      · exact hs.2
    · exact fun hs => s.eq_empty_or_nonempty.imp id fun h => ⟨h, hs⟩
  rw [h1]
  refine Leray.isCollapsible_of_union_mem (fun _ _ hts ⟨l, hl⟩ => ⟨l, fun p hp => hl p (hts hp)⟩)
    (Set.toFinite _) ?_
  rintro s ⟨l, hl⟩ t ⟨m, hm⟩ hst
  obtain ⟨p, hp, p', hp', hne⟩ := one_lt_card.1 hst
  rw [mem_inter] at hp hp'
  obtain rfl := (Nondegenerate.eq_or_eq (hl p hp.1) (hl p' hp'.1) (hm p hp.2)
    (hm p' hp'.2)).resolve_left hne
  exact ⟨l, fun p hp => (mem_union.1 hp).elim (hl p) (hm p)⟩

/-- **The complex of collinear sets is not `d`-representable** if the order of the finite projective
plane is large (arXiv:0908.4038, Corollary 1.2, second part). -/
theorem exists_forall_not_isRepresentable_collinearComplex (d : ℕ) : ∃ q₀ : ℕ,
    ∀ {𝓟 𝓛 : Type*} [Membership 𝓟 𝓛] [ProjectivePlane 𝓟 𝓛] [Finite 𝓟] [Finite 𝓛],
      q₀ ≤ ProjectivePlane.order 𝓟 𝓛 → ¬ IsRepresentable (collinearComplex 𝓟 𝓛) d := by
  obtain ⟨q₀, h⟩ := exists_forall_not_isRepresentableByConvexSets d
  refine ⟨q₀, fun {𝓟 𝓛} _ _ _ _ hq ⟨C, hC, hrep⟩ => ?_⟩
  have : Finite (Dual 𝓟) := ‹Finite 𝓟›
  have : Finite (Dual 𝓛) := ‹Finite 𝓛›
  refine h (𝓟 := Dual 𝓛) (𝓛 := Dual 𝓟) ((ProjectivePlane.Dual.order 𝓟 𝓛).symm ▸ hq)
    ⟨C, hC, fun s hs => ?_⟩
  have h1 : (s.Nonempty ∧ ∃ l : 𝓛, ∀ p : 𝓟, p ∈ s → p ∈ l) ↔ _ := hrep s
  constructor
  · intro h2
    obtain ⟨-, l, hl⟩ := h1.2 ⟨hs, h2⟩
    exact ⟨l, Set.mem_iInter₂.2 hl⟩
  · rintro ⟨l, hl⟩
    exact (h1.1 ⟨hs, l, Set.mem_iInter₂.1 hl⟩).2

/-- **`2`-collapsible complexes that are not `d`-representable** exist for every `d`
(M. Tancer, arXiv:0908.4038). -/
theorem exists_isCollapsible_two_not_isRepresentable (d : ℕ) :
    ∃ (V : Type) (_ : Finite V) (K : PreAbstractSimplicialComplex V),
      Leray.IsCollapsible 2 (insert ∅ K.faces) ∧ ¬ IsRepresentable K d := by
  obtain ⟨q₀, h⟩ := exists_forall_not_isRepresentable_collinearComplex d
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes q₀
  obtain ⟨𝓟, 𝓛, _, _, _, _, ho, -, -⟩ := exists_projectivePlane_order_eq hp.isPrimePow
  exact ⟨𝓟, inferInstance, collinearComplex 𝓟 𝓛, isCollapsible_two_collinearComplex 𝓟 𝓛,
    h (hq.trans_eq ho.symm)⟩

/-- **Collapsibility does not bound the dimension of a representation**: for `d ≥ 2` there is no
number `m` such that all `d`-collapsible finite simplicial complexes are `m`-representable
(M. Tancer, arXiv:0908.4038). This answers a question of N. Alon, G. Kalai, J. Matoušek and
R. Meshulam. -/
theorem not_exists_forall_isCollapsible_isRepresentable {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ m : ℕ, ∀ (V : Type) [Finite V] (K : PreAbstractSimplicialComplex V),
      Leray.IsCollapsible d (insert ∅ K.faces) → IsRepresentable K m := by
  rintro ⟨m, h⟩
  obtain ⟨V, _, K, h1, h2⟩ := exists_isCollapsible_two_not_isRepresentable m
  exact h2 (h V K (h1.mono hd))

end TopComb
