module

public import TopComb.Convex.HyperplaneTransversal
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The ham sandwich theorem for point sets in general position

Corollary 3.1.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003): if the
disjoint finite sets `A₁, …, A_d ⊆ ℝ^d` are in general position (here: any at most `d + 1` points
of their union are affinely independent), there is a hyperplane with exactly `⌊|Aᵢ|/2⌋` points of
`Aᵢ` in each open half-space, and so at most one point of `Aᵢ` on it
(`exists_bisecting_hyperplane_of_generalPosition`).

As in the book, we start from a bisecting hyperplane `⟪u, x⟫ = c`
(`TopComb.Transversal.exists_bisecting_hyperplane`). The points on it are affinely independent, so
an affine function `x ↦ ⟪w, x⟫ + e` takes any prescribed values `1, -1, 0` on them
(`exists_inner_add_eq`); tilting the hyperplane to `⟪u + εw, x⟫ = c - εe` for small `ε > 0` moves
each of them to the prescribed side and keeps every other point on its side.

`affineIndependent_of_card_hyperplane_le` relates this general position to the book's: if no
hyperplane contains more than `d` of the points and there are at least `d + 1` points, any at most
`d + 1` of them are affinely independent.
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace TopComb.Transversal

variable {d : ℕ}

/-- `d + 1` affinely independent points of `ℝ^d` do not lie on a hyperplane. -/
theorem not_forall_inner_eq_of_affineIndependent {S : Finset (Pt d)} (hS : S.card = d + 1)
    (hind : AffineIndependent ℝ ((↑) : S → Pt d)) {u : Pt d} (hu : u ≠ 0) (c : ℝ) :
    ¬ ∀ x ∈ S, ⟪u, x⟫ = c := by
  intro hall
  have htop : affineSpan ℝ (Set.range ((↑) : S → Pt d)) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe, hS,
      finrank_euclideanSpace_fin]
  let φ : Pt d →ᵃ[ℝ] ℝ := (innerₛₗ ℝ u).toAffineMap
  let H : AffineSubspace ℝ (Pt d) := (AffineSubspace.mk' c ⊥).comap φ
  have hmem : ∀ x, x ∈ H ↔ ⟪u, x⟫ = c := fun x => by
    simp [H, φ, AffineSubspace.mem_comap, AffineSubspace.mem_mk', sub_eq_zero]
  have hle : affineSpan ℝ (Set.range ((↑) : S → Pt d)) ≤ H := by
    rw [affineSpan_le]
    rintro _ ⟨x, rfl⟩
    exact (hmem x).mpr (hall x x.2)
  rw [htop] at hle
  have h1 := (hmem (((c + 1) / ⟪u, u⟫) • u)).mp (hle (AffineSubspace.mem_top ℝ _ _))
  have hu' : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu
  rw [inner_smul_right, div_mul_cancel₀ _ hu'] at h1
  linarith

/-- An affine function on `ℝ^d` is `x ↦ ⟪w, x⟫ + φ 0`. -/
theorem exists_inner_add_eq_affineMap (φ : Pt d →ᵃ[ℝ] ℝ) : ∃ w : Pt d, ∀ x, φ x = ⟪w, x⟫ + φ 0 := by
  refine ⟨(InnerProductSpace.toDual ℝ (Pt d)).symm (LinearMap.toContinuousLinearMap φ.linear),
    fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  have := φ.linear_apply_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at this
  linarith

/-- An affine function takes prescribed values on affinely independent points. -/
theorem exists_inner_add_eq {B : Finset (Pt d)} (hB : AffineIndependent ℝ ((↑) : B → Pt d))
    (σ : Pt d → ℝ) : ∃ (w : Pt d) (e : ℝ), ∀ b ∈ B, ⟪w, b⟫ + e = σ b := by
  classical
  obtain ⟨t, hBt, ht, hspan⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top (k := ℝ) (s := (B : Set (Pt d))) hB
  let b : AffineBasis t ℝ (Pt d) := ⟨fun p => p, ht, by rwa [Subtype.range_coe]⟩
  choose W hW using fun p : t => exists_inner_add_eq_affineMap (b.coord p)
  have hB' : ∀ p ∈ B, p ∈ t := fun p hp => hBt hp
  refine ⟨∑ p ∈ B.attach, σ p • W ⟨p, hB' p p.2⟩,
    ∑ p ∈ B.attach, σ p * b.coord ⟨p, hB' p p.2⟩ 0, fun x hx => ?_⟩
  rw [sum_inner, ← Finset.sum_add_distrib]
  have key : ∀ p ∈ B.attach, ⟪σ p • W ⟨p, hB' p p.2⟩, x⟫ + σ p * b.coord ⟨p, hB' p p.2⟩ 0 =
      σ p * b.coord ⟨p, hB' p p.2⟩ x := fun p _ => by
    rw [inner_smul_left, hW _ x]
    simp only [conj_trivial]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_eq_single ⟨x, hx⟩]
  · have : b.coord ⟨x, hB' x hx⟩ x = 1 := b.coord_apply_eq ⟨x, hB' x hx⟩
    rw [this, mul_one]
  · intro p _ hp
    have : b.coord ⟨p, hB' p p.2⟩ x = 0 :=
      b.coord_apply_ne (i := ⟨p, hB' p p.2⟩) (j := ⟨x, hB' x hx⟩) fun h =>
        hp (Subtype.ext (by simpa using congrArg Subtype.val h))
    rw [this, mul_zero]
  · simp

/-- The two open sides and the hyperplane partition a finite set. -/
theorem card_sides_add (S : Finset (Pt d)) (u : Pt d) (c : ℝ) :
    (S.filter fun x => c < ⟪u, x⟫).card + (S.filter fun x => ⟪u, x⟫ < c).card +
      (S.filter fun x => ⟪u, x⟫ = c).card = S.card := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy ⟪u, x⟫ c with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

/-- General position of a finite set of `ℝ^d`: any at most `d + 1` of its points are affinely
independent. -/
def InGeneralPosition (U : Finset (Pt d)) : Prop :=
  ∀ S ⊆ U, S.card ≤ d + 1 → AffineIndependent ℝ ((↑) : S → Pt d)

/-- **Ham sandwich theorem, general position version** (Corollary 3.1.3 of J. Matoušek, *Using
the Borsuk–Ulam Theorem*): for disjoint finite sets `A₁, …, A_d ⊆ ℝ^d` (`d ≥ 1`) whose union is in
general position, some hyperplane has exactly `⌊|Aᵢ|/2⌋` points of `Aᵢ` in each open half-space
and at most one point of `Aᵢ` on it. -/
theorem exists_bisecting_hyperplane_of_generalPosition (hd : 1 ≤ d) (A : Fin d → Finset (Pt d))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hgp : InGeneralPosition (Finset.univ.biUnion A)) :
    ∃ (u : Pt d) (c : ℝ), u ≠ 0 ∧ ∀ i,
      ((A i).filter fun x => c < ⟪u, x⟫).card = (A i).card / 2 ∧
      ((A i).filter fun x => ⟪u, x⟫ < c).card = (A i).card / 2 ∧
      ((A i).filter fun x => ⟪u, x⟫ = c).card ≤ 1 := by
  classical
  obtain ⟨u, c, hu, hbis⟩ := exists_bisecting_hyperplane hd A
  set U := Finset.univ.biUnion A with hU
  have hAU : ∀ i, A i ⊆ U := fun i => Finset.subset_biUnion_of_mem A (Finset.mem_univ i)
  -- the points on the hyperplane are affinely independent
  set B := U.filter fun x => ⟪u, x⟫ = c
  have hBcard : B.card ≤ d + 1 := by
    by_contra h
    obtain ⟨S, hSB, hS⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ B.card by omega)
    exact not_forall_inner_eq_of_affineIndependent hS
      (hgp S (hSB.trans (Finset.filter_subset _ _)) hS.le) hu c
      fun x hx => (Finset.mem_filter.mp (hSB hx)).2
  have hBind := hgp B (Finset.filter_subset _ _) hBcard
  -- the points of each `Aᵢ` on the hyperplane that go up (`P i`) and down (`N i`)
  have hchoose : ∀ i, ∃ P N : Finset (Pt d), P ⊆ (A i).filter (fun x => ⟪u, x⟫ = c) ∧
      N ⊆ (A i).filter (fun x => ⟪u, x⟫ = c) ∧ Disjoint P N ∧
      P.card + ((A i).filter fun x => c < ⟪u, x⟫).card = (A i).card / 2 ∧
      N.card + ((A i).filter fun x => ⟪u, x⟫ < c).card = (A i).card / 2 := by
    intro i
    have hsplit := card_sides_add (A i) u c
    have h1 := (hbis i).1
    have h2 := (hbis i).2
    obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq
      (s := (A i).filter fun x => ⟪u, x⟫ = c)
      (n := (A i).card / 2 - ((A i).filter fun x => c < ⟪u, x⟫).card) (by omega)
    obtain ⟨N, hN, hNc⟩ := Finset.exists_subset_card_eq
      (s := ((A i).filter fun x => ⟪u, x⟫ = c) \ P)
      (n := (A i).card / 2 - ((A i).filter fun x => ⟪u, x⟫ < c).card)
      (by rw [Finset.card_sdiff_of_subset hP]; omega)
    refine ⟨P, N, hP, hN.trans Finset.sdiff_subset,
      Finset.disjoint_of_subset_right hN Finset.disjoint_sdiff, by omega, by omega⟩
  choose P N hP hN hPN hPc hNc using hchoose
  have hmemP : ∀ i x, x ∈ P i → x ∈ A i ∧ ⟪u, x⟫ = c := fun i x hx =>
    Finset.mem_filter.mp (hP i hx)
  have hmemN : ∀ i x, x ∈ N i → x ∈ A i ∧ ⟪u, x⟫ = c := fun i x hx =>
    Finset.mem_filter.mp (hN i hx)
  have huniq : ∀ i j x, x ∈ A i → x ∈ A j → i = j := fun i j x hi hj => by
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj hij) hi hj
  let σ : Pt d → ℝ := fun x =>
    if ∃ i, x ∈ P i then 1 else if ∃ i, x ∈ N i then -1 else 0
  obtain ⟨w, e, hwe⟩ := exists_inner_add_eq hBind σ
  -- the size of the tilt
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ x ∈ U, ⟪u, x⟫ ≠ c → δ ≤ |⟪u, x⟫ - c| := by
    by_cases hne : (U.filter fun x => ⟪u, x⟫ ≠ c).Nonempty
    · refine ⟨(U.filter fun x => ⟪u, x⟫ ≠ c).inf' hne fun x => |⟪u, x⟫ - c|, ?_, ?_⟩
      · show 0 < _
        rw [Finset.lt_inf'_iff]
        intro x hx
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hx).2)
      · intro x hx hxc
        exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hx, hxc⟩)
    · refine ⟨1, one_pos, fun x hx hxc => absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩ hne⟩
  set M : ℝ := 1 + ∑ x ∈ U, |⟪w, x⟫ + e|
  have hM : ∀ x ∈ U, |⟪w, x⟫ + e| < M := fun x hx => by
    have := Finset.single_le_sum (f := fun x => |⟪w, x⟫ + e|) (fun _ _ => abs_nonneg _) hx
    simp only [M]
    linarith
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ x ∈ U, |⟪w, x⟫ + e| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [M]
    linarith
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set ε : ℝ := min (δ / (2 * M)) (‖u‖ / (2 * (‖w‖ + 1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεM : ε * M ≤ δ / 2 := by
    have := min_le_left (δ / (2 * M)) (‖u‖ / (2 * (‖w‖ + 1)))
    calc ε * M ≤ δ / (2 * M) * M := by gcongr
      _ = δ / 2 := by field_simp
  have hεw : ε * ‖w‖ < ‖u‖ := by
    have := min_le_right (δ / (2 * M)) (‖u‖ / (2 * (‖w‖ + 1)))
    have h1 : ε * ‖w‖ ≤ ‖u‖ / (2 * (‖w‖ + 1)) * ‖w‖ := by gcongr
    have h2 : ‖u‖ / (2 * (‖w‖ + 1)) * ‖w‖ < ‖u‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    linarith
  refine ⟨u + ε • w, c - ε * e, ?_, fun i => ?_⟩
  · intro h0
    have : u = -(ε • w) := eq_neg_of_add_eq_zero_left h0
    have hn : ‖u‖ = ε * ‖w‖ := by rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    linarith
  have hval : ∀ x, ⟪u + ε • w, x⟫ - (c - ε * e) = (⟪u, x⟫ - c) + ε * (⟪w, x⟫ + e) := fun x => by
    rw [inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    ring
  -- off the hyperplane, the sides do not change
  have hoff : ∀ x ∈ U, ⟪u, x⟫ ≠ c →
      ((c - ε * e < ⟪u + ε • w, x⟫ ↔ c < ⟪u, x⟫) ∧ (⟪u + ε • w, x⟫ < c - ε * e ↔ ⟪u, x⟫ < c)) := by
    intro x hx hxc
    have h1 := hδU x hx hxc
    have h2 : |ε * (⟪w, x⟫ + e)| ≤ ε * M := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hM x hx).le hε.le
    have h3 := hval x
    rcases lt_or_gt_of_ne hxc with hlt | hgt
    · rw [abs_of_neg (by linarith)] at h1
      have := (abs_le.mp h2).2
      constructor <;> constructor <;> intro h <;> linarith
    · rw [abs_of_pos (by linarith)] at h1
      have := (abs_le.mp h2).1
      constructor <;> constructor <;> intro h <;> linarith
  -- on the hyperplane, the prescribed sides
  have hon : ∀ x ∈ A i, ⟪u, x⟫ = c →
      ((c - ε * e < ⟪u + ε • w, x⟫ ↔ x ∈ P i) ∧ (⟪u + ε • w, x⟫ < c - ε * e ↔ x ∈ N i)) := by
    intro x hx hxc
    have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hAU i hx, hxc⟩
    have h1 : ⟪u + ε • w, x⟫ - (c - ε * e) = ε * σ x := by
      rw [hval x, hxc, sub_self, zero_add, hwe x hxB]
    have hPi : (∃ j, x ∈ P j) ↔ x ∈ P i := ⟨fun ⟨j, hj⟩ => by
      rwa [huniq i j x hx (hmemP j x hj).1], fun h => ⟨i, h⟩⟩
    have hNi : (∃ j, x ∈ N j) ↔ x ∈ N i := ⟨fun ⟨j, hj⟩ => by
      rwa [huniq i j x hx (hmemN j x hj).1], fun h => ⟨i, h⟩⟩
    have hnot : x ∈ P i → x ∉ N i := fun h h' => Finset.disjoint_left.mp (hPN i) h h'
    by_cases hp : x ∈ P i
    · have hσ : σ x = 1 := by simp only [σ]; exact ite_eq_left (hPi.mpr hp)
      rw [hσ, mul_one] at h1
      exact ⟨⟨fun _ => hp, fun _ => by linarith⟩,
        ⟨fun _ => by linarith, fun h => absurd h (hnot hp)⟩⟩
    · by_cases hn : x ∈ N i
      · have hσ : σ x = -1 := by
          simp only [σ]
          rw [ite_eq_right (fun h => hp (hPi.mp h))]
          exact ite_eq_left (hNi.mpr hn)
        rw [hσ] at h1
        exact ⟨⟨fun _ => by linarith, fun h => absurd h hp⟩, ⟨fun _ => hn, fun _ => by linarith⟩⟩
      · have hσ : σ x = 0 := by
          simp only [σ]
          rw [ite_eq_right (fun h => hp (hPi.mp h))]
          exact ite_eq_right (fun h => hn (hNi.mp h))
        rw [hσ, mul_zero] at h1
        exact ⟨⟨fun _ => by linarith, fun h => absurd h hp⟩, ⟨fun _ => by linarith,
          fun h => absurd h hn⟩⟩
  have hpos : ((A i).filter fun x => c - ε * e < ⟪u + ε • w, x⟫) =
      ((A i).filter fun x => c < ⟪u, x⟫) ∪ P i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      by_cases hxc : ⟪u, x⟫ = c
      · exact Or.inr ((hon x hx hxc).1.mp h)
      · exact Or.inl ⟨hx, (hoff x (hAU i hx) hxc).1.mp h⟩
    · rintro (⟨hx, h⟩ | h)
      · exact ⟨hx, (hoff x (hAU i hx) h.ne').1.mpr h⟩
      · obtain ⟨hx, hxc⟩ := hmemP i x h
        exact ⟨hx, (hon x hx hxc).1.mpr h⟩
  have hneg : ((A i).filter fun x => ⟪u + ε • w, x⟫ < c - ε * e) =
      ((A i).filter fun x => ⟪u, x⟫ < c) ∪ N i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      by_cases hxc : ⟪u, x⟫ = c
      · exact Or.inr ((hon x hx hxc).2.mp h)
      · exact Or.inl ⟨hx, (hoff x (hAU i hx) hxc).2.mp h⟩
    · rintro (⟨hx, h⟩ | h)
      · exact ⟨hx, (hoff x (hAU i hx) h.ne).2.mpr h⟩
      · obtain ⟨hx, hxc⟩ := hmemN i x h
        exact ⟨hx, (hon x hx hxc).2.mpr h⟩
  have hdP : Disjoint ((A i).filter fun x => c < ⟪u, x⟫) (P i) :=
    Finset.disjoint_left.mpr fun x hx hxP =>
      (Finset.mem_filter.mp hx).2.ne' (hmemP i x hxP).2
  have hdN : Disjoint ((A i).filter fun x => ⟪u, x⟫ < c) (N i) :=
    Finset.disjoint_left.mpr fun x hx hxN =>
      (Finset.mem_filter.mp hx).2.ne (hmemN i x hxN).2
  have hcp : ((A i).filter fun x => c - ε * e < ⟪u + ε • w, x⟫).card = (A i).card / 2 := by
    rw [hpos, Finset.card_union_of_disjoint hdP]
    have := hPc i
    omega
  have hcn : ((A i).filter fun x => ⟪u + ε • w, x⟫ < c - ε * e).card = (A i).card / 2 := by
    rw [hneg, Finset.card_union_of_disjoint hdN]
    have := hNc i
    omega
  refine ⟨hcp, hcn, ?_⟩
  have := card_sides_add (A i) (u + ε • w) (c - ε * e)
  omega

/-- The book's general position implies affine independence of small subsets: if no hyperplane
contains more than `d` points of `U` and `U` has at least `d + 1` points, then any at most `d + 1`
points of `U` are affinely independent. -/
theorem inGeneralPosition_of_card_hyperplane_le {U : Finset (Pt d)} (hU : d + 1 ≤ U.card)
    (h : ∀ u : Pt d, u ≠ 0 → ∀ c, (U.filter fun x => ⟪u, x⟫ = c).card ≤ d) :
    InGeneralPosition U := by
  classical
  intro S hSU hS
  by_contra hdep
  obtain ⟨T, hST, hTU, hT⟩ := Finset.exists_subsuperset_card_eq hSU hS hU
  have hTdep : ¬ AffineIndependent ℝ ((↑) : T → Pt d) := fun hT' =>
    hdep (hT'.mono (Finset.coe_subset.mpr hST))
  have hcard : Fintype.card T = d + 1 := by rw [Fintype.card_coe, hT]
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ hcard] at hTdep
  push Not at hTdep
  set K := vectorSpan ℝ (Set.range ((↑) : T → Pt d))
  have hK : K ≠ ⊤ := fun hK => by
    rw [hK, finrank_top, finrank_euclideanSpace_fin] at hTdep
    exact lt_irrefl _ hTdep
  have hKo : Kᗮ ≠ ⊥ := fun h0 => hK (Submodule.orthogonal_eq_bot_iff.mp h0)
  obtain ⟨u, huK, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  obtain ⟨t₀, ht₀⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hall : ∀ t ∈ T, ⟪u, t⟫ = ⟪u, t₀⟫ := fun t ht => by
    have hmem : t -ᵥ t₀ ∈ K :=
      vsub_mem_vectorSpan ℝ ⟨⟨t, ht⟩, rfl⟩ ⟨⟨t₀, ht₀⟩, rfl⟩
    have := (Submodule.mem_orthogonal' K u).mp huK _ hmem
    rw [vsub_eq_sub, inner_sub_right] at this
    linarith
  have hle := h u hu ⟪u, t₀⟫
  have hsub : T ⊆ U.filter fun x => ⟪u, x⟫ = ⟪u, t₀⟫ := fun t ht =>
    Finset.mem_filter.mpr ⟨hTU ht, hall t ht⟩
  have := Finset.card_le_card hsub
  omega

end TopComb.Transversal
