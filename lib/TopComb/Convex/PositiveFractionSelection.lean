module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import PaperLib.Topology.Dimension.GeneralPosition
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import TopComb.Combinatorics.WeakHypergraphRegularity
import TopComb.Convex.SecondSelection
import TopComb.Convex.SpannedHyperplanes
import TopComb.KSets.GenericExtensions
import TopComb.OrderTypes.ConvexPosition
import TopComb.OrderTypes.SameTypeLemma

/-!
# The positive-fraction selection lemma

For every `d` there is a constant `c > 0` with the following property. Let `d + 1` families of `n`
points each be given in a real vector space of dimension `d`. Then there are a point `a` and
subfamilies of at least `c n` points of each family such that `a` lies in the convex hull of every
choice of one point from each of the subfamilies.

* `TopComb.exists_positive_fraction_selection`: **the positive-fraction selection lemma**, for
  points in arbitrary position.
* `TopComb.exists_subset_forall_mem_or_forall_notMem`: for points in general position and a further
  point `a` there are subfamilies of proportional size such that all of these simplices contain `a`,
  or none of them.

By the selection lemma some point `a` lies in a positive fraction of the simplices with one vertex
in each family. If the points are in general position and `n` is large, then `a` is in the interior
of a positive fraction of the simplices, and it can be moved into general position with respect to
the given points. By the weak regularity lemma for hypergraphs there are subfamilies of
proportional size such that large parts of them always span a simplex that contains `a`. By the
same-type lemma such parts can be chosen such that all simplices contain `a`, or none, and hence
all contain `a`. Points in arbitrary position are limits of points in general position. Some choice
of the subfamilies occurs infinitely often, and the points `a` have a point of accumulation.

## References

* J. Pach, *A Tverberg-type result on multicolored simplices*, Comput. Geom. 10 (1998), 71–76.
* I. Bárány, Z. Füredi, L. Lovász, *On the number of halving planes*, Combinatorica 10 (1990),
  175–183.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 9.5.1.
-/

public section

namespace TopComb

open Finset Function Module OrderTypes PartiteHypergraph

variable {d : ℕ} {V : Type*}

/-! ### All simplices or none -/

/-- **All simplices or none.** Let `d + 1` families of points of `ℝ^d` and a point `a` be together
in general position. From finite parts `Y i` of the families one can choose `Z i ⊆ Y i` with
`|Z i| ≥ 2 ^ (-(2 ^ d - 1) (d + 1)) |Y i|` such that all simplices with one vertex in each `Z i`
contain `a`, or none of them. -/
theorem exists_subset_forall_mem_or_forall_notMem {a : EuclideanSpace ℝ (Fin d)}
    {p : Fin (d + 1) × V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition fun o : Option (Fin (d + 1) × V) => o.elim a p)
    (Y : Fin (d + 1) → Finset V) :
    ∃ Z : Fin (d + 1) → Finset V, (∀ i, Z i ⊆ Y i) ∧
      (∀ i, #(Y i) ≤ 2 ^ ((2 ^ d - 1) * (d + 1)) * #(Z i)) ∧
        ((∀ v : Fin (d + 1) → V, (∀ i, v i ∈ Z i) →
          a ∈ convexHull ℝ (Set.range fun i => p (i, v i))) ∨
        ∀ v : Fin (d + 1) → V, (∀ i, v i ∈ Z i) →
          a ∉ convexHull ℝ (Set.range fun i => p (i, v i))) := by
  classical
  rcases d.eq_zero_or_pos with rfl | hd
  · refine ⟨Y, fun _ => Subset.rfl, fun i => by simp, .inl fun v _ => ?_⟩
    rw [Subsingleton.elim a (p (0, v 0))]
    exact subset_convexHull ℝ _ ⟨0, rfl⟩
  set q : Option (Fin (d + 1) × V) → EuclideanSpace ℝ (Fin d) := fun o => o.elim a p with hq
  have hqinj : Injective q := hp.injective hd
  have hpinj : Injective p := fun x y hxy =>
    Option.some_injective _ (hqinj (a₁ := some x) (a₂ := some y) hxy)
  let f : Fin (d + 1) → V ↪ EuclideanSpace ℝ (Fin d) := fun i =>
    ⟨fun v => p (i, v), fun v w h => (Prod.ext_iff.1 (hpinj h)).2⟩
  -- the sets of points
  let X : Option (Fin (d + 1)) → Finset (EuclideanSpace ℝ (Fin d)) := fun o =>
    o.elim {a} fun i => (Y i).map (f i)
  have hXq : ∀ o, ∀ x ∈ X o, ∃ z, q z = x ∧ z.map Prod.fst = o := by
    rintro (_ | i) x hx
    · exact ⟨none, (mem_singleton.1 hx).symm, rfl⟩
    · obtain ⟨v, -, rfl⟩ := mem_map.1 hx
      exact ⟨some (i, v), rfl, rfl⟩
  have hdisj : Pairwise (Disjoint on X) := by
    intro o o' hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨z, hz, rfl⟩ := hXq o x hx
    obtain ⟨z', hz', rfl⟩ := hXq o' x hx'
    rw [hqinj (hz.trans hz'.symm)]
  have hgp : Transversal.InGeneralPosition (univ.biUnion X) := by
    rw [inGeneralPosition_iff_family]
    have h1 : ∀ x : univ.biUnion X, ∃ z, q z = x := fun x => by
      obtain ⟨o, -, hx⟩ := mem_biUnion.1 x.2
      obtain ⟨z, hz, -⟩ := hXq o x hx
      exact ⟨z, hz⟩
    choose g hg using h1
    have h2 : Injective g := fun x y hxy => Subtype.ext (by rw [← hg, ← hg, hxy])
    have h3 := hp.comp_injective h2
    rwa [show (q ∘ g) = Subtype.val from funext hg] at h3
  obtain ⟨W, hWX, hWcard, hW⟩ := exists_subset_hasSameTypeTransversals hdisj hgp
  simp only [Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel, Nat.choose_succ_self_right]
    at hWcard
  have haW : a ∈ W none := by
    have h1 : (W none).Nonempty := by
      rw [← card_pos]
      refine Nat.pos_of_ne_zero fun h => ?_
      have h2 := hWcard none
      rw [h, mul_zero] at h2
      simp [X] at h2
    obtain ⟨x, hx⟩ := h1
    rwa [← mem_singleton.1 (hWX none hx)]
  let Z : Fin (d + 1) → Finset V := fun i => {v ∈ Y i | f i v ∈ W (some i)}
  have hZ : ∀ i, (Z i).map (f i) = W (some i) := by
    intro i
    ext x
    simp only [mem_map, Z, mem_filter]
    refine ⟨fun ⟨v, hv, hx⟩ => hx ▸ hv.2, fun hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_map.1 (hWX (some i) hx)
    exact ⟨v, ⟨hv, hx⟩, rfl⟩
  refine ⟨Z, fun i => filter_subset _ _, fun i => ?_, ?_⟩
  · have h1 := hWcard (some i)
    rw [← hZ, card_map] at h1
    simpa [X] using h1
  -- the order type determines which simplices contain the point
  have key : ∀ v w : Fin (d + 1) → V, (∀ i, v i ∈ Z i) → (∀ i, w i ∈ Z i) →
      a ∈ convexHull ℝ (Set.range fun i => p (i, v i)) →
        a ∈ convexHull ℝ (Set.range fun i => p (i, w i)) := by
    intro v w hv hw hav
    let y : (Fin (d + 1) → V) → Option (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) := fun v o =>
      o.elim a fun i => p (i, v i)
    have hy : ∀ v : Fin (d + 1) → V, (∀ i, v i ∈ Z i) → ∀ o, y v o ∈ (W o : Set _) := by
      rintro v hv (_ | i)
      · exact haW
      · exact (mem_filter.1 (hv i)).2
    have himage : ∀ v, y v '' Set.range some = Set.range fun i => p (i, v i) := fun v => by
      rw [← Set.range_comp]
      rfl
    have hspan : affineSpan ℝ (Set.range (y v)) = ⊤ := by
      have h1 : AffineIndependent ℝ fun i => p (i, v i) :=
        affineIndependent_comp_of_inGeneralPosition hp (g := fun i => some (i, v i))
          (fun i j hij => (Prod.ext_iff.1 (Option.some_injective _ hij)).1) (by simp)
      have h2 := h1.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
      rw [eq_top_iff, ← h2]
      refine affineSpan_mono ℝ ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
    have h1 := (mem_convexHull_image_iff_of_orderType_eq (hW (hy v hv) (hy w hw)) hspan
      (Set.range some) none).1 (by rw [himage]; exact hav)
    rwa [himage] at h1
  by_cases h : ∃ v : Fin (d + 1) → V, (∀ i, v i ∈ Z i) ∧
      a ∈ convexHull ℝ (Set.range fun i => p (i, v i))
  · obtain ⟨v, hv, hav⟩ := h
    exact .inl fun w hw => key v w hv hw hav
  · exact .inr fun v hv hav => h ⟨v, hv, hav⟩

/-! ### Points in general position -/

/-- For points in general position all but `d (d + 1) ^ d n ^ d` of the simplices with one vertex in
each family that contain a point `a` contain it in the interior. -/
private theorem ncard_mem_convexHull_le [Fintype V] {p : Fin (d + 1) × V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanSpace.InGeneralPosition p) (a : EuclideanSpace ℝ (Fin d)) :
    {v : Fin (d + 1) → V | a ∈ convexHull ℝ (Set.range fun i => p (i, v i))}.ncard ≤
      {v : Fin (d + 1) → V | a ∈ interior (convexHull ℝ (Set.range fun i => p (i, v i)))}.ncard +
        d * ((d + 1) * Fintype.card V) ^ d := by
  classical
  let S : (Fin (d + 1) → V) → Finset (Fin (d + 1) × V) := fun v => univ.image fun i => (i, v i)
  have hS : Injective S := fun v w h => funext fun i => by
    have h1 : (i, v i) ∈ S w := h ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.1 h1
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 hj
    exact h2.symm
  have hSp : ∀ v, p '' (S v : Set (Fin (d + 1) × V)) = Set.range fun i => p (i, v i) := fun v => by
    rw [coe_image, coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  have hScard : ∀ v, #(S v) = d + 1 := fun v => by
    rw [card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).1, card_univ, Fintype.card_fin]
  have h1 := ncard_mem_frontier_le (by simp) hp a
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  have h2 : {v : Fin (d + 1) → V |
      a ∈ frontier (convexHull ℝ (Set.range fun i => p (i, v i)))}.ncard ≤
      {T : Finset (Fin (d + 1) × V) | #T = d + 1 ∧
        a ∈ frontier (convexHull ℝ (p '' (T : Set (Fin (d + 1) × V))))}.ncard :=
    Set.ncard_le_ncard_of_injOn S (fun v hv => ⟨hScard v, by rw [hSp]; exact hv⟩) hS.injOn
      (Set.toFinite _)
  refine (Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (h2.trans h1) _))
  by_cases h : a ∈ interior (convexHull ℝ (Set.range fun i => p (i, v i)))
  · exact .inl h
  · exact .inr ⟨subset_closure hv, h⟩

/-- The positive-fraction selection lemma for points in general position in `ℝ^d`. -/
private theorem exists_of_inGeneralPosition (d : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ {V : Type*} [Fintype V] {p : Fin (d + 1) × V → EuclideanSpace ℝ (Fin d)},
      EuclideanSpace.InGeneralPosition p → ∃ (a : EuclideanSpace ℝ (Fin d))
        (Z : Fin (d + 1) → Finset V), (∀ i, c * Fintype.card V ≤ #(Z i)) ∧
          ∀ v : Fin (d + 1) → V, (∀ i, v i ∈ Z i) →
            a ∈ convexHull ℝ (Set.range fun i => p (i, v i)) := by
  classical
  obtain ⟨t, hdt, -, ht⟩ := exists_prime_or_succ_prime d
  set K : ℝ := (selectionConstant d t : ℝ) with hK
  have hK0 : 0 < K := Nat.cast_pos.2 (selectionConstant_pos hdt)
  set N : ℕ := (2 ^ d - 1) * (d + 1) with hN
  set β : ℝ := 1 / (2 * K) with hβ
  have hβ0 : 0 < β := by positivity
  set ε : ℝ := 1 / 2 ^ (N + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero N) 2
  set M : ℝ := 2 * K * (d * (d + 1) ^ d) + 1 with hM
  have hM0 : 0 < M := by positivity
  set γ : ℝ := β ^ (1 / ε ^ (d + 1)) with hγ
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos hβ0 _
  refine ⟨min (1 / M) (ε * γ), by positivity, fun {V} _ {p} hp => ?_⟩
  set n := Fintype.card V with hn
  rcases le_or_gt (n : ℝ) M with hnM | hnM
  · -- few points
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · refine ⟨0, fun _ => ∅, fun i => ?_, fun v _ => (hV.false (v 0)).elim⟩
      rw [hn, Fintype.card_eq_zero]
      simp
    · refine ⟨p (0, v₀), fun _ => {v₀}, fun i => ?_, fun v hv => ?_⟩
      · rw [card_singleton, Nat.cast_one]
        calc min (1 / M) (ε * γ) * n ≤ 1 / M * M := by
              gcongr
              exact min_le_left _ _
          _ = 1 := one_div_mul_cancel hM0.ne'
      · exact subset_convexHull ℝ _ ⟨0, by simp [mem_singleton.1 (hv 0)]⟩
  have hn0 : (0 : ℝ) < n := hM0.trans hnM
  -- a point in many simplices
  obtain ⟨a, ha⟩ := exists_div_mul_le_ncard_tuples (by simp) hdt ht (fun i v => p (i, v))
    (univ : Finset (Fin (d + 1) → V)) zero_le_one (by simp)
  simp only [mem_univ, true_and, one_pow] at ha
  let H : Finset (Fin (d + 1) → V) :=
    {v | a ∈ interior (convexHull ℝ (Set.range fun i => p (i, v i)))}
  have hH : β * (n : ℝ) ^ (d + 1) ≤ #H := by
    have h1 := ha.trans (Nat.cast_le.2 (ncard_mem_convexHull_le hp a))
    have h2 : {v : Fin (d + 1) → V |
        a ∈ interior (convexHull ℝ (Set.range fun i => p (i, v i)))}.ncard = #H := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [H]
    rw [h2] at h1
    push_cast at h1
    have h3 : (d * ((d + 1) * n) ^ d : ℝ) ≤ β * (n : ℝ) ^ (d + 1) := by
      have h4 : (d * (d + 1) ^ d : ℝ) ≤ β * n := by
        rw [hβ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
      calc (d * ((d + 1) * n) ^ d : ℝ) = d * (d + 1) ^ d * (n : ℝ) ^ d := by
            rw [mul_pow]
            ring
        _ ≤ β * n * (n : ℝ) ^ d := by gcongr
        _ = _ := by ring
    have h5 : 1 / K * (n : ℝ) ^ (d + 1) = 2 * (β * (n : ℝ) ^ (d + 1)) := by
      rw [hβ]
      field_simp
    rw [← hK, ← hn] at h1
    linarith
  -- the point is moved into general position
  obtain ⟨b, hb, hbp⟩ := KSets.exists_inGeneralPosition_option hp
    (U := ⋂ v ∈ H, interior (convexHull ℝ (Set.range fun i => p (i, v i))))
    (isOpen_biInter_finset fun _ _ => isOpen_interior)
    ⟨a, Set.mem_iInter₂.2 fun v hv => (mem_filter.1 hv).2⟩
  -- the regular subfamilies
  have hdens : β ≤ density H fun _ => (univ : Finset V) := by
    rw [density, edgesOn_univ, le_div_iff₀ (prod_pos fun _ _ => by simpa using hn0)]
    simpa using hH
  obtain ⟨Y, s, -, hYs, hs, -, hY⟩ := exists_regular_subsets H (n := n) (fun _ => card_univ) hβ0
    hdens hε0 hε2
  obtain ⟨Z, hZY, hZcard, hZ⟩ := exists_subset_forall_mem_or_forall_notMem hbp Y
  have hZε : ∀ i, ε * s ≤ #(Z i) := by
    intro i
    have h1 : (s : ℝ) ≤ 2 ^ N * #(Z i) := by
      rw [← hYs i]
      exact_mod_cast hZcard i
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), pow_succ]
    nlinarith [(Nat.cast_nonneg #(Z i) : (0 : ℝ) ≤ _), pow_pos (two_pos (α := ℝ)) N]
  refine ⟨b, Z, fun i => le_trans ?_ (hZε i), ?_⟩
  · calc min (1 / M) (ε * γ) * n ≤ ε * γ * n := by
          gcongr
          exact min_le_right _ _
      _ = ε * (γ * n) := mul_assoc _ _ _
      _ ≤ ε * s := by gcongr
  · refine hZ.resolve_right fun h => ?_
    obtain ⟨v, hv⟩ := hY Z hZY hZε
    obtain ⟨hvH, hvZ⟩ := mem_edgesOn.1 hv
    exact h v hvZ (interior_subset (Set.mem_iInter₂.1 hb v hvH))

/-! ### Points in arbitrary position -/

/-- The convex hulls of nearby points are close. -/
private theorem convexHull_subset_cthickening {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ι → E} {δ : ℝ} (h : ∀ i, dist (x i) (y i) ≤ δ) :
    convexHull ℝ (Set.range x) ⊆ Metric.cthickening δ (convexHull ℝ (Set.range y)) := by
  refine convexHull_min ?_ ((convex_convexHull ℝ _).cthickening δ)
  rintro _ ⟨i, rfl⟩
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (subset_convexHull ℝ _ ⟨i, rfl⟩) (h i)

/-- The positive-fraction selection lemma in `ℝ^d`. -/
private theorem exists_euclideanSpace (d : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ {V : Type*} [Fintype V] (p : Fin (d + 1) → V → EuclideanSpace ℝ (Fin d)),
      ∃ (a : EuclideanSpace ℝ (Fin d)) (Z : Fin (d + 1) → Finset V),
        (∀ i, c * Fintype.card V ≤ #(Z i)) ∧ ∀ v : Fin (d + 1) → V, (∀ i, v i ∈ Z i) →
          a ∈ convexHull ℝ (Set.range fun i => p i (v i)) := by
  classical
  obtain ⟨c, hc, h⟩ := exists_of_inGeneralPosition d
  refine ⟨c, hc, fun {V} _ p => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun _ => ∅, fun i => by simp, fun v _ => (hV.false (v 0)).elim⟩
  -- points in general position close to the given points
  have hδ : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  choose q hq hqp using fun m : ℕ =>
    EuclideanSpace.exists_inGeneralPosition_dist_lt (fun x : Fin (d + 1) × V => p x.1 x.2) (hδ m)
  choose a Z hZ ha using fun m => h (hq m)
  -- some choice of the subfamilies occurs infinitely often
  obtain ⟨Z₀, hZ₀⟩ := Finite.exists_infinite_fiber Z
  obtain ⟨φ, hφ, hφZ⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hZ₀))
  have hφZ : ∀ m, Z (φ m) = Z₀ := hφZ
  have hcard : ∀ i, c * Fintype.card V ≤ #(Z₀ i) := fun i => hφZ 0 ▸ hZ (φ 0) i
  have hne : ∀ i, (Z₀ i).Nonempty := fun i => by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    exact (mul_pos hc (Nat.cast_pos.2 Fintype.card_pos)).trans_le (hcard i)
  have hmem : ∀ m, ∀ v : Fin (d + 1) → V, (∀ i, v i ∈ Z₀ i) → a (φ m) ∈
      Metric.cthickening (1 / (φ m + 1)) (convexHull ℝ (Set.range fun i => p i (v i))) := by
    intro m v hv
    exact convexHull_subset_cthickening (fun i => (hqp (φ m) (i, v i)).le)
      (ha (φ m) v fun i => by rw [hφZ]; exact hv i)
  -- a point of accumulation
  choose v₀ hv₀ using hne
  have hcomp : ∀ v : Fin (d + 1) → V, IsCompact (convexHull ℝ (Set.range fun i => p i (v i))) :=
    fun v => (Set.finite_range fun i => p i (v i)).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨b, -, ψ, hψ, hb⟩ := ((hcomp v₀).cthickening (r := 1)).tendsto_subseq (x := a ∘ φ)
    fun m => Metric.cthickening_mono
      ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg (φ m) : (0 : ℝ) ≤ _)])) _
      (hmem m v₀ hv₀)
  refine ⟨b, Z₀, hcard, fun v hv => ?_⟩
  rw [← (hcomp v).isClosed.closure_eq, Metric.closure_eq_iInter_cthickening]
  refine Set.mem_iInter₂.2 fun δ hδ' => ?_
  have h1 : Filter.Tendsto (fun m => 1 / ((φ (ψ m) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop
  refine Metric.isClosed_cthickening.mem_of_tendsto hb ?_
  filter_upwards [h1.eventually_le_const hδ'] with m hm
  exact Metric.cthickening_mono hm _ (hmem (ψ m) v hv)

/-- **The positive-fraction selection lemma** (J. Pach). For every `d` there is a constant `c > 0`
such that for any `d + 1` families of `n` points each in a real vector space of dimension `d` there
are a point `a` and subfamilies `Z i` of at least `c n` points such that `a` lies in the convex hull
of every choice of one point from each `Z i`. The points may be in arbitrary position. -/
theorem exists_positive_fraction_selection (d : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ {E V : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype V],
      finrank ℝ E = d → ∀ p : Fin (d + 1) → V → E,
        ∃ (a : E) (Z : Fin (d + 1) → Finset V), (∀ i, c * Fintype.card V ≤ #(Z i)) ∧
          ∀ v : Fin (d + 1) → V, (∀ i, v i ∈ Z i) →
            a ∈ convexHull ℝ (Set.range fun i => p i (v i)) := by
  obtain ⟨c, hc, h⟩ := exists_euclideanSpace d
  refine ⟨c, hc, fun {E V} _ _ _ _ hd p => ?_⟩
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  obtain ⟨a, Z, hZ, ha⟩ := h fun i v => e (p i v)
  refine ⟨e.symm a, Z, hZ, fun v hv => ?_⟩
  have h1 := Set.mem_image_of_mem e.symm.toLinearMap (ha v hv)
  rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
  simpa [Function.comp_def] using h1

end TopComb
