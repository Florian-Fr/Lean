module

public import TopComb.CubeColorings.GalleryChains
public import TopComb.CubeColorings.RookGalleries
public import TopComb.CubeColorings.RootArrangementComplex
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Norine's conjecture on antipodal colourings of the cube

The theorem of H. Wu and N. Yang, *A chain-level Borsuk–Ulam obstruction proof of Norine's
antipodal-coloring conjecture*, arXiv:2607.19276: if the edges of the cube are coloured with two
colours such that opposite edges have different colours, then some vertex is connected with its
antipode by a path with only one colour.

By `TopComb.CubeColorings.exists_isRookLabeling` it suffices that a cube of dimension `K` has no
rook labelling with entries in a set with `K` elements. Such a labelling `q` gives an equivariant
chain map from the cellular chains of the boundary of the cube, a sphere of dimension `K - 1`, to
the cellular chains of the arrangement spanned by the roots `e_a - e_b`, on a sphere of dimension
`K - 2`: a face is sent to the sum over its Freudenthal simplices of the cones that are spanned by
the roots of the labels. The algebraic form of the theorem of Borsuk and Ulam excludes such a map.

## Main definitions

* `TopComb.CubeColorings.simplexChain`: the chain of a simplex, the map `ρ` of the paper;
* `TopComb.CubeColorings.faceChain`: the chain of a face of the cube, the map `Θ` of the paper;
* `TopComb.CubeColorings.rookChainMap`: Proposition 5.7 of arXiv:2607.19276 for the chains of the
  root arrangement.

## Main results

* `TopComb.CubeColorings.d_faceChain`: Lemma 5.6 of arXiv:2607.19276.
* `TopComb.CubeColorings.not_isRookLabeling`: Theorem 2.3 of arXiv:2607.19276.
* `TopComb.CubeColorings.exists_monochromatic_path_antipode`: Theorem 1.1 of arXiv:2607.19276,
  Norine's conjecture.
-/

@[expose] public section

namespace TopComb.CubeColorings

open Finset Function Module
open scoped Pointwise

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {n : ℕ}
  {q : (ι → Bool) → κ × κ}

open Classical in
/-- **The chain of a simplex** (the map `ρ` of arXiv:2607.19276): for vertices `x` whose labels have
roots without zero in their convex hull, the radial chain of these roots, and zero otherwise. -/
noncomputable def simplexChain (q : (ι → Bool) → κ × κ) (x : Fin (n + 1) → ι → Bool) :
    (rootComplex κ).X n :=
  if (0 : sumZero κ) ∈ convexHull ℝ (Set.range fun i => root (q (x i))) then 0
  else radial fun i => root (q (x i))

/-- The hypothesis of Lemma 5.1 for roots in the space of vectors with sum zero. -/
theorem zero_mem_convexHull_rootVector {l : Fin n → κ × κ}
    (h : (0 : sumZero κ) ∈ convexHull ℝ (Set.range fun i => root (l i))) :
    (0 : κ → ℝ) ∈ convexHull ℝ (Set.range fun i => rootVector (l i)) := by
  have h1 := Set.mem_image_of_mem (sumZero κ).subtype h
  rw [LinearMap.image_convexHull, ← Set.range_comp, map_zero] at h1
  exact h1

omit [DecidableEq ι] [Fintype ι] in
/-- **The boundary of the chain of a simplex** (equation (9) in Lemma 5.6 of arXiv:2607.19276) for
simplices whose vertices have labels that form a rook gallery. -/
theorem d_simplexChain {x : Fin (n + 2) → ι → Bool} (hne : ∀ i, (q (x i)).1 ≠ (q (x i)).2)
    (hx : IsRookGallery (q ∘ x)) : (rootComplex κ).d n (simplexChain q x) =
      ∑ i : Fin (n + 2), simplexChain q (x ∘ i.succAbove) := by
  classical
  by_cases h0 : (0 : sumZero κ) ∈ convexHull ℝ (Set.range fun i => root (q (x i)))
  · rw [simplexChain, ite_eq_left h0, map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [simplexChain]
    split_ifs
    · rfl
    · refine radial_of_not_linearIndependent fun hli => ?_
      have h1 := finrank_span_rootVector_add_two_le (l := q ∘ x) hne hx
        (zero_mem_convexHull_rootVector h0)
      have h2 : LinearIndependent ℝ fun j => rootVector (q (x (i.succAbove j))) :=
        hli.map' (sumZero κ).subtype (Submodule.ker_subtype _)
      have h3 := finrank_span_eq_card h2
      rw [Fintype.card_fin] at h3
      have : FiniteDimensional ℝ
          (Submodule.span ℝ (Set.range fun i => rootVector ((q ∘ x) i))) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have h4 := Submodule.finrank_mono (Submodule.span_mono (R := ℝ) (Set.range_comp_subset_range
        i.succAbove fun i => rootVector ((q ∘ x) i)))
      have h5 : finrank ℝ (Submodule.span ℝ (Set.range ((fun i => rootVector ((q ∘ x) i)) ∘
        i.succAbove))) = n + 1 := h3
      have h6 := (Nat.add_le_add_right (h5.ge.trans h4) 2).trans h1
      omega
  · rw [simplexChain, ite_eq_right h0, d_radial (fun i => root_mem_rootSet (hne i)) h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (ite_eq_right fun h => h0 (convexHull_mono
      (Set.range_comp_subset_range i.succAbove fun i => root (q (x i))) h)).symm

/-- **The chain of a face of the cube** (the map `Θ` of arXiv:2607.19276): the sum of the chains of
the maximal simplices of its Freudenthal subdivision. -/
noncomputable def faceChain (q : (ι → Bool) → κ × κ) (n : ℕ) :
    CubeChain ι →ₗ[ZMod 2] (rootComplex κ).X n :=
  Finsupp.linearCombination (ZMod 2) fun F => ∑ c ∈ faceOrders n F, simplexChain q (gallery F c)

theorem faceChain_single (F : CubeFace ι) : faceChain q n (Finsupp.single F 1) =
    ∑ c ∈ faceOrders n F, simplexChain q (gallery F c) := by
  rw [faceChain, Finsupp.linearCombination_single, one_smul]

omit [Fintype κ] [DecidableEq κ] in
/-- The labels of the vertices of a gallery in the cube form a rook gallery. -/
theorem IsRookLabeling.isRookGallery (hq : IsRookLabeling q) {F : CubeFace ι} {c : Fin n → ι}
    (hc : c ∈ faceOrders n F) : IsRookGallery (q ∘ gallery F c) := fun i hi =>
  hq.eq_or_eq _ _ (adj_gallery hc ⟨i, Nat.succ_lt_succ_iff.1 hi⟩)

/-- **The boundary of the chain of a face** (equation (10) in Lemma 5.6 of arXiv:2607.19276). -/
theorem d_faceChain (hq : IsRookLabeling q) (x : CubeChain ι) :
    (rootComplex κ).d n (faceChain q (n + 1) x) = faceChain q n (cubeBoundary x) := by
  refine DFunLike.congr_fun (chain_hom_ext (f := (rootComplex κ).d n ∘ₗ faceChain q (n + 1))
    (g := faceChain q n ∘ₗ cubeBoundary) fun F => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, faceChain_single, map_sum, cubeBoundary_apply,
    map_sum, Finset.sum_congr rfl fun c hc => d_simplexChain (fun i => hq.fst_ne_snd _)
      (hq.isRookGallery hc), sum_faceOrders_facets, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [facetsAt_single]
  split_ifs
  · rw [map_add, faceChain_single, faceChain_single, Fintype.sum_bool, add_comm]
  · rw [map_zero]

omit [DecidableEq ι] [Fintype ι] in
theorem inv_simplexChain (hq : IsRookLabeling q) (x : Fin (n + 1) → ι → Bool) :
    (rootComplex κ).inv n (simplexChain q x) = simplexChain q fun i => antipode (x i.rev) := by
  classical
  have h : (fun i : Fin (n + 1) => root (q (antipode (x i.rev)))) =
      (-fun i => root (q (x i))) ∘ Fin.revPerm := by
    funext i
    rw [hq.map_antipode, root_swap]
    rfl
  have h1 : (0 : sumZero κ) ∈ convexHull ℝ (Set.range fun i : Fin (n + 1) =>
      root (q (antipode (x i.rev)))) ↔
      (0 : sumZero κ) ∈ convexHull ℝ (Set.range fun i => root (q (x i))) := by
    have h2 : Set.range (-fun i => root (q (x i))) = -Set.range fun i => root (q (x i)) :=
      (Set.neg_range (f := fun i => root (q (x i)))).symm
    rw [h, Fin.revPerm.surjective.range_comp, h2, convexHull_neg, Set.mem_neg, neg_zero]
  rw [simplexChain, simplexChain]
  by_cases h0 : (0 : sumZero κ) ∈ convexHull ℝ (Set.range fun i => root (q (x i)))
  · rw [ite_eq_left h0, ite_eq_left (h1.2 h0), map_zero]
  · rw [ite_eq_right h0, ite_eq_right fun h2 => h0 (h1.1 h2), inv_radial, h, radial_comp_perm]

theorem inv_faceChain (hq : IsRookLabeling q) (x : CubeChain ι) :
    (rootComplex κ).inv n (faceChain q n x) = faceChain q n (chainAntipode x) := by
  refine DFunLike.congr_fun (chain_hom_ext (f := (rootComplex κ).inv n ∘ₗ faceChain q n)
    (g := faceChain q n ∘ₗ chainAntipode) fun F => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainAntipode_single, faceChain_single,
    faceChain_single, map_sum, sum_faceOrders_antipode]
  exact Finset.sum_congr rfl fun c _ => inv_simplexChain hq _

/-- **The chain map of a rook labelling** (Proposition 5.7 of arXiv:2607.19276, with the cellular
chains of the root arrangement as the target): an equivariant augmentation-preserving chain map from
the cellular chains of the boundary of the cube. -/
noncomputable def rookChainMap (hq : IsRookLabeling q) :
    (cubeBoundaryComplex ι).Hom (rootComplex κ) where
  map i := (faceChain q i).domRestrict _
  d_map _ x := d_faceChain hq x.1
  inv_map _ x := inv_faceChain hq x.1
  aug_map := by
    rintro ⟨x, hx⟩
    change (rootComplex κ).aug (faceChain q 0 x) = coeffSum x
    have hx' := hx
    change x ∈ Finsupp.supported (ZMod 2) (ZMod 2) (cubeCells ι 0) at hx'
    rw [Finsupp.supported_eq_span_single] at hx'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨F, hF, rfl⟩
      have h1 : faceOrders 0 F = {Fin.elim0} := by
        ext c
        rw [mem_faceOrders, Finset.mem_singleton]
        refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨injective_of_subsingleton _, fun i =>
          ⟨fun hi => ?_, fun ⟨s, _⟩ => s.elim0⟩⟩⟩
        exact (Finset.notMem_empty i (Finset.card_eq_zero.1 hF.1 ▸ by simpa using hi)).elim
      rw [faceChain_single, h1, sum_singleton, coeffSum_single, simplexChain, ite_eq_right]
      · exact aug_radial (root_mem_rootSet (hq.fst_ne_snd _))
      · have h2 : (Set.range fun i : Fin (0 + 1) => root (q (gallery F Fin.elim0 i))) =
            {root (q (gallery F Fin.elim0 0))} := Set.range_unique (ι := Fin 1)
        rw [h2, convexHull_singleton, Set.mem_singleton_iff]
        exact fun h => root_ne_zero (hq.fst_ne_snd _) h.symm
    · simp
    · intro a b _ _ ha hb
      rw [map_add, map_add, map_add, ha, hb]
    · intro r a _ ha
      rw [map_smul, map_smul, map_smul, ha]

/-- **Cubes have no rook labellings with few entries.** A cube whose dimension is at least the
number of the entries has no rook labelling. -/
theorem not_isRookLabeling_of_card_le (h : Fintype.card κ ≤ Fintype.card ι)
    (q : (ι → Bool) → κ × κ) : ¬ IsRookLabeling q := by
  intro hq
  have h2 : 2 ≤ Fintype.card κ := by
    have : Nontrivial κ := ⟨_, _, hq.fst_ne_snd fun _ => false⟩
    exact Fintype.one_lt_card
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h2
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact (InvolutiveComplex.isEmpty_hom (d := d) surjective_aug_cubeBoundaryComplex
    (ker_aug_cubeBoundaryComplex (by omega)) (fun i hi => ker_d_cubeBoundaryComplex (by omega))
    (fun i hi => subsingleton_rootComplex (by omega))
    fun i _ => ker_one_add_inv_rootComplex i).false (rookChainMap hq)

/-- **The diagonal rook theorem** (Theorem 2.3 of arXiv:2607.19276): the cube of dimension `K` has
no rook labelling with entries in a set with `K` elements. For `K ≤ 1` there are no pairs with
different entries. -/
theorem not_isRookLabeling (K : ℕ) : ¬ ∃ q : (Fin K → Bool) → Fin K × Fin K, IsRookLabeling q :=
  fun ⟨q, hq⟩ => not_isRookLabeling_of_card_le le_rfl q hq

/-- **Norine's conjecture** (Theorem 1.1 of arXiv:2607.19276). For every colouring of the edges of
the `n`-dimensional cube with two colours in which opposite edges have different colours there are a
vertex `x` and a path from `x` to its antipode whose edges have the same colour. The paper states
this for `n ≥ 2`. For `n = 0` the vertex is its own antipode, and for `n = 1` there is no such
colouring, see `TopComb.CubeColorings.not_isAntipodal_of_unique`. -/
theorem exists_monochromatic_path_antipode {n : ℕ}
    {c : (cubeGraph (Fin n)).EdgeLabeling Bool} (hc : IsAntipodal c) :
    ∃ (x : Fin n → Bool) (p : (cubeGraph (Fin n)).Walk x (antipode x)) (b : Bool), p.IsPath ∧
      ∀ e (he : e ∈ p.edges), c ⟨e, p.edges_subset_edgeSet he⟩ = b := by
  obtain ⟨b, x, hx⟩ : ∃ (b : Bool) (x : Fin n → Bool),
      (c.labelGraph b).Reachable x (antipode x) := by
    by_contra h
    exact not_isRookLabeling _ (exists_isRookLabeling hc h le_rfl)
  obtain ⟨p, hp⟩ := hx.exists_isPath
  refine ⟨x, p.mapLe (SimpleGraph.EdgeLabeling.labelGraph_le c), b, hp.mapLe _, fun e he => ?_⟩
  have h1 : e ∈ (c.labelGraph b).edgeSet := p.edges_subset_edgeSet (by simpa using he)
  induction e using Sym2.inductionOn with | _ y z
  obtain ⟨h2, h3⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj y z).1 h1
  exact h3

omit [DecidableEq ι] [Fintype ι] in
/-- For `n = 1` there is no antipodal colouring: the edge of the cube is opposite to itself. -/
theorem not_isAntipodal_of_unique [Unique ι] (c : (cubeGraph ι).EdgeLabeling Bool) :
    ¬ IsAntipodal c := by
  intro hc
  have h : (cubeGraph ι).Adj (fun _ => false) fun _ => true :=
    ⟨default, Bool.false_ne_true, fun i _ => Unique.eq_default i⟩
  exact hc _ _ h (c.get_comm _ _ _)

end TopComb.CubeColorings
