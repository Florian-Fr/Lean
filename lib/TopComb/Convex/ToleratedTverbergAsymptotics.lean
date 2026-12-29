module

public import PaperLib.Geometry.Convex.Tverberg
public import TopComb.Por.Ramsey
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The tolerated Tverberg theorem for large tolerance

A partition of a finite set `X ⊆ ℝ^d` into `r` parts has *tolerance* `t` if the convex hulls of the
parts have a common point after the removal of any `t` points. Let `N(d, t, r)` be the least number
such that every set of at least `N(d, t, r)` points of `ℝ^d` has a partition into `r` parts with
tolerance `t`. For fixed `d ≥ 1` and `r ≥ 1`

`N(d, t, r) = r t + o(t)`  for `t → ∞`:

* `TopComb.toleratedTverbergNumber_sub_isLittleO`: **the theorem** of N. García-Colín, M. Raggi and
  E. Roldán-Pensado, *A note on the tolerated Tverberg theorem*, arXiv:1606.01559;
* `TopComb.mul_add_one_le_toleratedTverbergNumber`: the lower bound `r (t + 1) ≤ N(d, t, r)`;
* `TopComb.exists_toleratedTverbergNumber_le`: an upper bound for every `t`.

As in the paper, a large set contains many disjoint homogeneous sequences by the theorem of Ramsey,
a homogeneous sequence has an alternating partition with large tolerance by the centerpoint theorem,
and the tolerances of disjoint sets add up. The homogeneous sequences used here are those for which
the Radon partition of any `d + 2` members can be chosen with the same indices
(`TopComb.exists_radonHomogeneous`), so that sets in general position and orientations are not
needed.
-/

@[expose] public section

open Finset Module Asymptotics Filter

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m r : ℕ}

/-! ### Homogeneous sequences -/

/-- The points `y (b, i)`, in the lexicographic order of the pairs `(b, i)`, are divided into `m`
blocks of `r` points. The sequence is *Radon homogeneous* for a set `I` of indices if for any
`d + 2` points of different blocks, in their order, the convex hull of the points with indices in
`I` meets the convex hull of the other points. Here `d` is the dimension of the space. -/
def IsRadonHomogeneous (y : Fin m × Fin r → E) (I : Set (Fin (finrank ℝ E + 2))) : Prop :=
  ∀ (b : Fin (finrank ℝ E + 2) → Fin m) (i : Fin (finrank ℝ E + 2) → Fin r), StrictMono b →
    (convexHull ℝ ((fun k => y (b k, i k)) '' I) ∩
      convexHull ℝ ((fun k => y (b k, i k)) '' Iᶜ)).Nonempty

/-- Any `d + 2` points have a Radon partition. -/
theorem exists_radon_index (z : Fin (finrank ℝ E + 2) → E) :
    ∃ I, (convexHull ℝ (z '' I) ∩ convexHull ℝ (z '' Iᶜ)).Nonempty := by
  refine Convex.radon_partition (𝕜 := ℝ) fun h => ?_
  have h1 := h.card_le_finrank_succ
  have h2 := (vectorSpan ℝ (Set.range z)).finrank_le
  rw [Fintype.card_fin] at h1
  omega

variable (E) in
/-- **Homogeneous sequences** (in place of the order-type homogeneous sets of the paper): for all
`m` and `r` there is `M` such that among any `M` points there are `m r` points that form a Radon
homogeneous sequence of `m` blocks. The points are indexed by natural numbers. -/
theorem exists_radonHomogeneous (m r : ℕ) :
    ∃ M : ℕ, ∀ (x : ℕ → E) (A : Finset ℕ), M ≤ #A →
      ∃ g : Fin m × Fin r → ℕ, Function.Injective g ∧ (∀ p, g p ∈ A) ∧
        ∃ I, IsRadonHomogeneous (fun p => x (g p)) I := by
  classical
  obtain ⟨M, hM⟩ := ramsey_finset (finrank ℝ E + 2) (Set (Fin (finrank ℝ E + 2))) (m * r)
  refine ⟨M, fun x A hA => ?_⟩
  choose R hR using fun z : Fin (finrank ℝ E + 2) → E => exists_radon_index z
  obtain ⟨H, hHA, hH, I, hI⟩ := hM A hA fun T =>
    if h : #T = finrank ℝ E + 2 then R fun k => x (T.orderEmbOfFin h k) else ∅
  let e := H.orderEmbOfFin hH
  refine ⟨fun p => e (finProdFinEquiv p), e.injective.comp finProdFinEquiv.injective,
    fun p => hHA (H.orderEmbOfFin_mem hH _), I, fun b i hb => ?_⟩
  let f : Fin (finrank ℝ E + 2) → ℕ := fun k => e (finProdFinEquiv (b k, i k))
  have hf : StrictMono f := fun k l hkl => by
    refine e.strictMono (Fin.lt_def.2 ?_)
    have h1 : (b k : ℕ) + 1 ≤ b l := hb hkl
    have h2 := (i k).2
    simp only [finProdFinEquiv_apply_val]
    nlinarith
  have hT : #(univ.image f) = finrank ℝ E + 2 := by
    rw [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  have h1 := hI (univ.image f) (image_subset_iff.2 fun k _ => H.orderEmbOfFin_mem hH _) hT
  rw [dite_eq_left hT, ← orderEmbOfFin_unique hT (fun k => mem_image_of_mem f (mem_univ k)) hf]
    at h1
  rw [← h1]
  exact hR fun k => x (f k)

/-- **The tolerance of the alternating partition** (compare Lemma 3.2 and Theorem 3.4 of
arXiv:1606.01559): if a Radon homogeneous sequence of `m` blocks of `r` points is divided into `r`
parts such that the `i`th part contains the `i`th point of every block, then the convex hulls of the
parts have a common point after the removal of any `m - (d + 1)(d + 2)` points. -/
theorem IsRadonHomogeneous.exists_mem_convexHull {y : Fin m × Fin r → E}
    {I : Set (Fin (finrank ℝ E + 2))} (hy : IsRadonHomogeneous y I) (C : Finset (Fin m × Fin r))
    (hC : #C + (finrank ℝ E + 1) * (finrank ℝ E + 2) ≤ m) :
    ∃ o, ∀ i, o ∈ convexHull ℝ (y '' {p | p ∉ C ∧ p.2 = i}) := by
  classical
  -- the blocks that contain no removed point
  let G : Finset (Fin m) := univ \ C.image Prod.fst
  have hG : (finrank ℝ E + 1) * (finrank ℝ E + 2) ≤ #G := by
    have h1 : #(univ : Finset (Fin m)) - #(C.image Prod.fst) ≤ #G := le_card_sdiff _ _
    have h2 : #(C.image Prod.fst) ≤ #C := card_image_le
    rw [card_univ, Fintype.card_fin] at h1
    omega
  have hGC : ∀ b ∈ G, ∀ j, (b, j) ∉ C := fun b hb j h =>
    (mem_sdiff.1 hb).2 (mem_image.2 ⟨_, h, rfl⟩)
  obtain ⟨o, ho⟩ := Convex.exists_isCenterpoint fun p : G × Fin r => y (p.1, p.2)
  refine ⟨o, fun i => ?_⟩
  by_contra hoi
  have hr : 0 < r := (Nat.zero_le _).trans_lt i.2
  obtain ⟨φ, u, hu, huo⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.toFinite (y '' {p | p ∉ C ∧ p.2 = i})).isCompact_convexHull ℝ).isClosed hoi
  -- the blocks with a point on the side of the centerpoint
  let T : Finset (Fin m) := {b ∈ G | ∃ j, φ o ≤ φ (y (b, j))}
  have hT : finrank ℝ E + 2 ≤ #T := by
    have h1 := Convex.isCenterpoint_iff_finrank.1 ho φ.toLinearMap
    have h2 : Nat.card {p : G × Fin r // φ o ≤ φ (y (p.1, p.2))} ≤ #T * r := by
      have h3 : Fintype.card (T × Fin r) = #T * r := by simp
      rw [Nat.card_eq_fintype_card, ← h3]
      refine Fintype.card_le_of_injective (fun p => (⟨p.1.1, mem_filter.2
        ⟨p.1.1.2, p.1.2, p.2⟩⟩, p.1.2)) fun p q h => ?_
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Subtype.ext h.1) h.2)
    have h3 : #G * r ≤ (finrank ℝ E + 1) * (#T * r) := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      simpa using h1
    rw [← mul_assoc] at h3
    have h4 := hG.trans (Nat.le_of_mul_le_mul_right h3 hr)
    exact Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos _)
  obtain ⟨T', hT'T, hT'⟩ := exists_subset_card_eq hT
  let b := T'.orderEmbOfFin hT'
  have hb : ∀ k, b k ∈ T := fun k => hT'T (T'.orderEmbOfFin_mem hT' k)
  choose j hj using fun k => (mem_filter.1 (hb k)).2
  obtain ⟨z, hz, hz'⟩ := hy b (fun k => if k ∈ I then j k else i) b.strictMono
  have h1 : u < φ z := by
    refine convexHull_min (t := {v | u < φ v}) ?_ (convex_halfSpace_gt φ.isLinear u) hz
    rintro _ ⟨k, hk, rfl⟩
    simp only [hk, ite_true]
    exact huo.trans_le (hj k)
  have h2 : φ z < u := by
    refine convexHull_min (t := {v | φ v < u}) ?_ (convex_halfSpace_lt φ.isLinear u) hz'
    rintro _ ⟨k, hk, rfl⟩
    have hk : k ∉ I := hk
    simp only [hk, ite_false]
    exact hu _ (subset_convexHull ℝ _ ⟨(b k, i), ⟨hGC _ (mem_filter.1 (hb k)).1 i, rfl⟩, rfl⟩)
  exact lt_asymm h1 h2

/-! ### Tolerant partitions of large sets -/

variable (E) in
/-- **Tolerant partitions of large families** (compare Lemma 3.6 of arXiv:1606.01559): let
`c = (d + 1)(d + 2) ≤ m`. If a family contains at least `M + q m r` points, where `M` depends only
on `m`, `r` and the space, it has a partition into `r` parts whose convex hulls have a common point
after the removal of fewer than `q (m + 1 - c)` points. -/
theorem exists_tolerant_coloring (hr : 0 < r) (m : ℕ)
    (hm : (finrank ℝ E + 1) * (finrank ℝ E + 2) ≤ m) :
    ∃ M : ℕ, ∀ (x : ℕ → E) (q : ℕ) (A : Finset ℕ), M + q * (m * r) ≤ #A →
      ∃ κ : ℕ → Fin r, ∀ C : Finset ℕ,
        #C < q * (m + 1 - (finrank ℝ E + 1) * (finrank ℝ E + 2)) →
        ∃ o, ∀ i, o ∈ convexHull ℝ (x '' {a | a ∈ A ∧ a ∉ C ∧ κ a = i}) := by
  classical
  obtain ⟨M, hM⟩ := exists_radonHomogeneous E m r
  refine ⟨M, fun x q => ?_⟩
  induction q with
  | zero => exact fun A _ => ⟨fun _ => ⟨0, hr⟩, fun C hC => by simp at hC⟩
  | succ q ih =>
    intro A hA
    obtain ⟨g, hg, hgA, I, hI⟩ := hM x A (by omega)
    have hcard : #(univ.image g) = m * r := by
      rw [card_image_of_injective _ hg, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    obtain ⟨κ, hκ⟩ := ih (A \ univ.image g) (by
      rw [card_sdiff_of_subset (image_subset_iff.2 fun p _ => hgA p), hcard]
      rw [Nat.add_one_mul] at hA
      omega)
    refine ⟨fun a => if h : ∃ p, g p = a then h.choose.2 else κ a, fun C hC => ?_⟩
    have hκg : ∀ p, (if h : ∃ p', g p' = g p then h.choose.2 else κ (g p)) = p.2 := fun p => by
      have h : ∃ p', g p' = g p := ⟨p, rfl⟩
      rw [dite_eq_left h, hg h.choose_spec]
    by_cases h1 : #({p | g p ∈ C} : Finset (Fin m × Fin r)) +
        (finrank ℝ E + 1) * (finrank ℝ E + 2) ≤ m
    · obtain ⟨o, ho⟩ := hI.exists_mem_convexHull _ h1
      refine ⟨o, fun i => convexHull_mono ?_ (ho i)⟩
      rintro _ ⟨p, ⟨hp, rfl⟩, rfl⟩
      exact ⟨g p, ⟨hgA p, fun h => hp (by simpa using h), hκg p⟩, rfl⟩
    · obtain ⟨o, ho⟩ := hκ (C \ univ.image g) (by
        have h2 : #(C \ univ.image g) + #({p | g p ∈ C} : Finset (Fin m × Fin r)) ≤ #C := by
          rw [← card_image_of_injective _ hg, ← card_union_of_disjoint]
          · refine card_le_card (union_subset sdiff_subset ?_)
            intro a ha
            obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
            simpa using hp
          · refine disjoint_left.2 fun a ha ha' => (mem_sdiff.1 ha).2 ?_
            obtain ⟨p, -, rfl⟩ := mem_image.1 ha'
            exact mem_image_of_mem g (mem_univ p)
        rw [Nat.add_one_mul] at hC
        omega)
      refine ⟨o, fun i => convexHull_mono (Set.image_mono fun a ha => ?_) (ho i)⟩
      obtain ⟨haA, haC, hai⟩ := ha
      obtain ⟨haA, hag⟩ := mem_sdiff.1 haA
      have hno : ¬ ∃ p, g p = a := fun ⟨p, hp⟩ => hag (hp ▸ mem_image_of_mem g (mem_univ p))
      refine ⟨haA, fun h => haC (mem_sdiff.2 ⟨h, hag⟩), ?_⟩
      simp only [dite_eq_right hno]
      exact hai

/-- A finite set `X` has a *partition into `r` parts with tolerance `t`*: the convex hulls of the
parts have a common point after the removal of any at most `t` points. -/
def HasTolerantPartition [DecidableEq E] (X : Finset E) (r t : ℕ) : Prop :=
  ∃ P : Fin r → Finset E, (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ univ.biUnion P = X ∧
    ∀ Y : Finset E, #Y ≤ t → (⋂ i, convexHull ℝ ((P i \ Y : Finset E) : Set E)).Nonempty

omit [FiniteDimensional ℝ E] in
/-- Every part of a partition with tolerance `t` has more than `t` points. -/
theorem HasTolerantPartition.mul_add_one_le_card [DecidableEq E] {X : Finset E} {t : ℕ}
    (h : HasTolerantPartition X r t) : r * (t + 1) ≤ #X := by
  obtain ⟨P, hd, rfl, h⟩ := h
  rw [card_biUnion fun i _ j _ hij => hd i j hij]
  have h1 : ∀ i ∈ (univ : Finset (Fin r)), t + 1 ≤ #(P i) := fun i _ => by
    by_contra! hlt
    obtain ⟨o, ho⟩ := h (P i) (by omega)
    simpa using Set.mem_iInter.1 ho i
  simpa using card_nsmul_le_sum _ _ _ h1

variable (E) in
/-- **Tolerant partitions of large sets**: let `c = (d + 1)(d + 2) ≤ m`, where `d` is the dimension
of the space. There is `M`, which depends only on `m`, `r` and the space, such that every set of at
least `M + q m r` points has a partition into `r` parts with tolerance `t` if
`t < q (m + 1 - c)`. -/
theorem exists_forall_hasTolerantPartition [DecidableEq E] (hr : 0 < r) (m : ℕ)
    (hm : (finrank ℝ E + 1) * (finrank ℝ E + 2) ≤ m) :
    ∃ M : ℕ, ∀ (X : Finset E) (q t : ℕ), M + q * (m * r) ≤ #X →
      t < q * (m + 1 - (finrank ℝ E + 1) * (finrank ℝ E + 2)) → HasTolerantPartition X r t := by
  obtain ⟨M, hM⟩ := exists_tolerant_coloring E hr m hm
  refine ⟨M, fun X q t hX ht => ?_⟩
  let x : ℕ → E := fun n => if h : n < #X then X.equivFin.symm ⟨n, h⟩ else 0
  have hx : ∀ n (h : n < #X), x n = X.equivFin.symm ⟨n, h⟩ := fun n h => dite_eq_left h
  have hinj : ∀ a < #X, ∀ b < #X, x a = x b → a = b := fun a ha b hb hab => by
    rw [hx a ha, hx b hb] at hab
    exact congrArg Fin.val (X.equivFin.symm.injective (Subtype.ext hab))
  obtain ⟨κ, hκ⟩ := hM x q (range #X) (by simpa using hX)
  refine ⟨fun i => {a ∈ range #X | κ a = i}.image x, fun i j hij => ?_, ?_, fun Y hY => ?_⟩
  · refine disjoint_left.2 fun v hv hv' => hij ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    obtain ⟨b, hb, hab⟩ := mem_image.1 hv'
    simp only [mem_filter, mem_range] at ha hb
    rw [← ha.2, ← hb.2, hinj b hb.1 a ha.1 hab]
  · ext v
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨_, a, ⟨ha, -⟩, rfl⟩
      rw [hx a ha]
      exact (X.equivFin.symm ⟨a, ha⟩).2
    · intro hv
      refine ⟨_, X.equivFin ⟨v, hv⟩, ⟨(X.equivFin ⟨v, hv⟩).2, rfl⟩, ?_⟩
      rw [hx _ (X.equivFin ⟨v, hv⟩).2]
      simp
  · have hcard : #{a ∈ range #X | x a ∈ Y} ≤ #Y := by
      refine card_le_card_of_injOn x (fun a ha => (mem_filter.1 ha).2) fun a ha b hb hab => ?_
      exact hinj a (mem_range.1 (mem_filter.1 ha).1) b (mem_range.1 (mem_filter.1 hb).1) hab
    obtain ⟨o, ho⟩ := hκ {a ∈ range #X | x a ∈ Y} ((hcard.trans hY).trans_lt ht)
    refine ⟨o, Set.mem_iInter.2 fun i => convexHull_mono ?_ (ho i)⟩
    rintro _ ⟨a, ⟨ha, haY, hai⟩, rfl⟩
    refine mem_coe.2 (mem_sdiff.2 ⟨mem_image_of_mem x (mem_filter.2 ⟨ha, hai⟩), fun h => ?_⟩)
    exact haY (mem_filter.2 ⟨ha, h⟩)

/-! ### The tolerated Tverberg number -/

/-- The *tolerated Tverberg number* `N(d, t, r)`: the least `N` such that every set of at least `N`
points of `ℝ^d` has a partition into `r` parts with tolerance `t`. -/
noncomputable def toleratedTverbergNumber (d t r : ℕ) : ℕ :=
  sInf {N | ∀ X : Finset (Fin d → ℝ), N ≤ #X → HasTolerantPartition X r t}

variable {d t : ℕ}

/-- Tolerant partitions of large sets in `ℝ^d` (`exists_forall_hasTolerantPartition`). -/
theorem exists_forall_of_toleratedTverberg (d : ℕ) (hr : 0 < r) (m : ℕ)
    (hm : (d + 1) * (d + 2) ≤ m) :
    ∃ M : ℕ, ∀ q t : ℕ, t < q * (m + 1 - (d + 1) * (d + 2)) →
      ∀ X : Finset (Fin d → ℝ), M + q * (m * r) ≤ #X → HasTolerantPartition X r t := by
  have hd : finrank ℝ (Fin d → ℝ) = d := by simp
  obtain ⟨M, hM⟩ := exists_forall_hasTolerantPartition (Fin d → ℝ) hr m (by rwa [hd])
  rw [hd] at hM
  exact ⟨M, fun q t ht X hX => hM X q t hX ht⟩

/-- The number `N(d, t, r)` is finite: it has the property in its definition. -/
theorem toleratedTverbergNumber_le_iff (hr : 0 < r) {n : ℕ} :
    toleratedTverbergNumber d t r ≤ n ↔
      ∀ X : Finset (Fin d → ℝ), n ≤ #X → HasTolerantPartition X r t := by
  refine ⟨fun h X hX => ?_, fun h => Nat.sInf_le h⟩
  obtain ⟨M, hM⟩ := exists_forall_of_toleratedTverberg d hr _ le_rfl
  have hne : {N | ∀ X : Finset (Fin d → ℝ), N ≤ #X → HasTolerantPartition X r t}.Nonempty :=
    ⟨_, hM (t + 1) t (by rw [Nat.add_sub_cancel_left]; omega)⟩
  exact Nat.sInf_mem hne X (h.trans hX)

/-- An upper bound for `N(d, t, r)` for every `t`: let `c = (d + 1)(d + 2) ≤ m`. There is `M`, which
depends only on `d`, `m` and `r`, such that `N(d, t, r) ≤ M + q m r` if `t < q (m + 1 - c)`. -/
theorem exists_toleratedTverbergNumber_le (d : ℕ) (hr : 0 < r) (m : ℕ)
    (hm : (d + 1) * (d + 2) ≤ m) :
    ∃ M : ℕ, ∀ q t : ℕ, t < q * (m + 1 - (d + 1) * (d + 2)) →
      toleratedTverbergNumber d t r ≤ M + q * (m * r) := by
  obtain ⟨M, hM⟩ := exists_forall_of_toleratedTverberg d hr m hm
  exact ⟨M, fun q t ht => Nat.sInf_le (hM q t ht)⟩

/-- **The lower bound** `r (t + 1) ≤ N(d, t, r)` for `d ≥ 1`: every part of a partition with
tolerance `t` has more than `t` points. -/
theorem mul_add_one_le_toleratedTverbergNumber (hd : 1 ≤ d) (hr : 0 < r) (t : ℕ) :
    r * (t + 1) ≤ toleratedTverbergNumber d t r := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨X, hX⟩ := Infinite.exists_subset_card_eq (Fin d → ℝ) (toleratedTverbergNumber d t r)
  rw [← hX]
  exact ((toleratedTverbergNumber_le_iff hr).1 le_rfl X hX.ge).mul_add_one_le_card

/-- For every `ε > 0` and all large `t`, `N(d, t, r) ≤ (r + ε) t`. -/
theorem eventually_toleratedTverbergNumber_le (d : ℕ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, (toleratedTverbergNumber d t r : ℝ) ≤ (r + ε) * t := by
  set c := (d + 1) * (d + 2) with hc
  obtain ⟨m', hm'⟩ := exists_nat_ge ((r + ε / 2) * c / (ε / 2))
  set m := max m' c with hm
  have hcm : c ≤ m := le_max_right _ _
  obtain ⟨M, hM⟩ := exists_toleratedTverbergNumber_le d hr m hcm
  -- the ratio `m r / (m + 1 - c)` is close to `r`
  set s := m + 1 - c with hs
  have hs0 : 0 < s := by omega
  have hsR : (s : ℝ) = m + 1 - c := by
    rw [hs, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hratio : (m * r : ℝ) ≤ (r + ε / 2) * s := by
    have h1 : (r + ε / 2) * c ≤ ε / 2 * m := by
      rw [div_le_iff₀' (by positivity)] at hm'
      refine hm'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact_mod_cast le_max_left _ _
    have h2 : (0 : ℝ) < r + ε / 2 := by positivity
    rw [hsR]
    nlinarith
  obtain ⟨t₀, ht₀⟩ := exists_nat_ge ((M + m * r : ℝ) / (ε / 2))
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have h1 : (toleratedTverbergNumber d t r : ℝ) ≤ M + (t / s + 1 : ℕ) * (m * r) := by
    exact_mod_cast hM (t / s + 1) t (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hs0)
  have h2 : ((t / s : ℕ) : ℝ) * (m * r) ≤ (r + ε / 2) * t := by
    have h3 : ((t / s : ℕ) : ℝ) * s ≤ t := by exact_mod_cast Nat.div_mul_le_self t s
    calc ((t / s : ℕ) : ℝ) * (m * r) ≤ (t / s : ℕ) * ((r + ε / 2) * s) :=
          mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      _ = (r + ε / 2) * ((t / s : ℕ) * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : (M + m * r : ℝ) ≤ ε / 2 * t := by
    rw [div_le_iff₀' (by positivity)] at ht₀
    exact ht₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity))
  push_cast at h1
  linarith

/-- **The tolerated Tverberg theorem for large tolerance** (Theorem 1.1 of N. García-Colín,
M. Raggi and E. Roldán-Pensado, *A note on the tolerated Tverberg theorem*, arXiv:1606.01559): for
fixed `r` and `d`, `N(d, t, r) = r t + o(t)`. -/
theorem toleratedTverbergNumber_sub_isLittleO (hd : 1 ≤ d) (hr : 1 ≤ r) :
    (fun t : ℕ => (toleratedTverbergNumber d t r : ℝ) - r * t) =o[atTop] fun t : ℕ => (t : ℝ) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [eventually_toleratedTverbergNumber_le d hr hε] with t ht
  have h1 : (r * (t + 1) : ℝ) ≤ toleratedTverbergNumber d t r := by
    exact_mod_cast mul_add_one_le_toleratedTverbergNumber hd hr t
  have h2 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end TopComb
