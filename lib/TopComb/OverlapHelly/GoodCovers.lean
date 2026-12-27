module

public import Mathlib.Topology.Homotopy.Contractible
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import TopComb.OverlapHelly.Colorful
import TopComb.Carriers.SimplicialCarrier
import TopComb.Homotopy.BorsukExtension

/-!
# Good covers and families of convex sets

Let `Sᵢ` be finitely many subsets of a contractible space `Y` such that every nonempty intersection
of some of them is contractible, and let `K` be a subcomplex of the nerve. Then there are compact
convex sets `Cᵢ` in some `ℝᵐ` with nerve `K` and a continuous map `f : ℝᵐ → Y` such that
`f(Cᵢ) ⊆ Sᵢ`. Hence a theorem on fibers of continuous maps and convex sets has a version for good
covers.

* `exists_convex_family_of_contractibleSpace`: the statement, where only the intersections that
  correspond to faces of `K` have to be contractible.
* `exists_convex_family_of_good_cover`: the statement for good covers. This is Proposition 3 of
  A. F. Holmsen, A. Hubard, *Overlap-Helly theorems*, arXiv:2609.10023.
* `exists_forall_mem_family_of_contractibleSpace`, `exists_forall_mem_family_of_good_cover`: the
  colorful Helly theorem for good covers of G. Kalai and R. Meshulam, in contractible spaces of
  dimension at most `d`.

For the proof of the first statement take the simplex with the faces of `K` and the empty set as
vertices. The set `Cᵢ` is the face spanned by the faces of `K` that contain `i`. A face `τ` of the
simplex is assigned the intersection of the sets `Sᵢ` for the indices `i` that belong to all
vertices of `τ`, which is contractible. The carrier lemma gives a map from the simplex to `Y`, and
`ℝᵐ` retracts onto the simplex.
-/

@[expose] public section

open Set Topology Finset
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb.OverlapHelly

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}

/-- **Families of convex sets that dominate families with contractible intersections.** Let `S i`
be finitely many subsets of a contractible space `Y`, and let `K` be a simplicial complex with
vertices among the indices such that the intersection of the sets `S i` with `i ∈ s` is contractible
for every face `s` of `K`. Then there are compact convex sets `C i` in some `ℝᵐ` with nerve `K`
and a continuous map `f : ℝᵐ → Y` such that `f(C i) ⊆ S i` for all `i`. -/
theorem exists_convex_family_of_contractibleSpace [ContractibleSpace Y] {ι : Type*} [Finite ι]
    {S : ι → Set Y} (K : PreAbstractSimplicialComplex ι)
    (hS : ∀ s ∈ K, ContractibleSpace ↥(⋂ i ∈ s, S i)) :
    ∃ (m : ℕ) (C : ι → Set (Fin m → ℝ)) (f : C(Fin m → ℝ, Y)),
      (∀ i, Convex ℝ (C i)) ∧ (∀ i, IsCompact (C i)) ∧
      PreAbstractSimplicialComplex.nerve Set.univ C = K ∧ ∀ i, f '' C i ⊆ S i := by
  classical
  have := Fintype.ofFinite ι
  -- the faces of `K` and the empty set
  obtain ⟨m, v, hv, hvs⟩ : ∃ (m : ℕ) (v : Fin m → Finset ι),
      (∀ a, v a ∈ K ∨ v a = ∅) ∧ ∀ s, s ∈ K ∨ s = ∅ → ∃ a, v a = s := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {s : Finset ι // s ∈ K ∨ s = ∅}
    exact ⟨m, fun a => (e.symm a).1, fun a => (e.symm a).2, fun s hs => ⟨e ⟨s, hs⟩, by simp⟩⟩
  have : Nonempty (Fin m) := ⟨(hvs ∅ (Or.inr rfl)).choose⟩
  have hvK : ∀ {a i}, i ∈ v a → v a ∈ K := fun {a i} h =>
    (hv a).resolve_right (ne_empty_of_mem h)
  let C : ι → Set (Fin m → ℝ) := fun i =>
    {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 ∧ ∀ a, i ∉ v a → x a = 0}
  have hC : ∀ {i x a}, x ∈ C i → x a ≠ 0 → i ∈ v a := fun {i x a} hx ha => by
    by_contra h
    exact ha (hx.2.2 a h)
  let J : Finset (Fin m) → Finset ι := fun τ => univ.filter fun i => ∀ a ∈ τ, i ∈ v a
  let Φ : Face (⊤ : AbstractSimplicialComplex (Fin m)) →o Set Y :=
    { toFun := fun τ => ⋂ i ∈ J τ.1, S i
      monotone' := fun τ τ' h => biInter_mono (fun i hi => mem_filter.2 ⟨mem_univ _, fun a ha =>
        (mem_filter.1 hi).2 a (h ha)⟩) fun _ _ => subset_rfl }
  have hΦ : ∀ τ, ContractibleSpace (Φ τ) := by
    intro τ
    rcases (J τ.1).eq_empty_or_nonempty with h | h
    · have h1 : Φ τ = Set.univ := by
        change (⋂ i ∈ J τ.1, S i) = _
        simp [h]
      rw [h1]
      exact (Homeomorph.Set.univ Y).contractibleSpace
    · obtain ⟨a, ha⟩ : τ.1.Nonempty := τ.2
      have h1 : J τ.1 ⊆ v a := fun i hi => (mem_filter.1 hi).2 a ha
      obtain ⟨i, hi⟩ := h
      exact hS _ ((K.isRelLowerSet_faces (hvK (h1 hi))).2 h1 ⟨i, hi⟩)
  obtain ⟨F, hF⟩ := Carriers.exists_carries_of_contractibleSpace hΦ
  refine ⟨m, C, F.comp HomotopyExtension.toSimplex, fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · intro x hx y hy s t hs ht hst
    refine ⟨fun a => add_nonneg (mul_nonneg hs (hx.1 a)) (mul_nonneg ht (hy.1 a)), ?_,
      fun a ha => by simp [hx.2.2 a ha, hy.2.2 a ha]⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2.1,
      hy.2.1, mul_one, hst]
  · refine (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).of_isClosed_subset ?_ fun x hx =>
      ⟨hx.1, fun a => (single_le_sum (fun b _ => hx.1 b) (mem_univ a)).trans_eq hx.2.1⟩
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun a =>
        isClosed_iInter fun _ => isClosed_eq (continuous_apply a) continuous_const))
  · ext s
    constructor
    · rintro ⟨hs, -, x, hx⟩
      obtain ⟨i, hi⟩ := hs
      have hx : ∀ i ∈ s, x ∈ C i := fun i hi => mem_iInter₂.1 hx i hi
      obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, x a ≠ 0 :=
        exists_ne_zero_of_sum_ne_zero ((hx i hi).2.1.trans_ne one_ne_zero)
      exact (K.isRelLowerSet_faces (hvK (hC (hx i hi) ha))).2 (fun j hj => hC (hx j hj) ha) ⟨i, hi⟩
    · intro hs
      obtain ⟨a, rfl⟩ := hvs s (Or.inl hs)
      refine ⟨(K.isRelLowerSet_faces hs).1, Set.subset_univ _, Pi.single a 1,
        mem_iInter₂.2 fun i hi => ⟨fun b => ?_, by simp, fun b hb => ?_⟩⟩
      · by_cases h : b = a <;> simp [h]
      · exact Pi.single_eq_of_ne (fun h : b = a => hb (by rwa [h])) 1
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hF (HomotopyExtension.toSimplex x)
    refine mem_iInter₂.1 h1 i (mem_filter.2 ⟨mem_univ _, fun a ha => hC hx ?_⟩)
    rw [carrier_val, Finsupp.mem_support_iff] at ha
    rwa [← congrFun (HomotopyExtension.simplexRetract_eq_self hx.1 hx.2.1) a]

/-- **Families of convex sets that dominate good covers** (Proposition 3 of A. F. Holmsen, A.
Hubard, arXiv:2609.10023). Let `S i` be finitely many subsets of a contractible space `Y` such that
every nonempty intersection of some of them is contractible, and let `K` be a subcomplex of the
nerve. Then there are compact convex sets `C i` in some `ℝᵐ` with nerve `K` and a continuous map
`f : ℝᵐ → Y` such that `f(C i) ⊆ S i` for all `i`. -/
theorem exists_convex_family_of_good_cover [ContractibleSpace Y] {ι : Type*} [Finite ι]
    {S : ι → Set Y} (hS : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, S i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, S i))
    {K : PreAbstractSimplicialComplex ι} (hK : K ≤ PreAbstractSimplicialComplex.nerve Set.univ S) :
    ∃ (m : ℕ) (C : ι → Set (Fin m → ℝ)) (f : C(Fin m → ℝ, Y)),
      (∀ i, Convex ℝ (C i)) ∧ (∀ i, IsCompact (C i)) ∧
      PreAbstractSimplicialComplex.nerve Set.univ C = K ∧ ∀ i, f '' C i ⊆ S i :=
  exists_convex_family_of_contractibleSpace K fun s hs => hS s (hK hs).1 (hK hs).2.2

/-- **The colorful Helly theorem for families with contractible intersections.** Let `Y` be a
contractible Hausdorff space whose compact subsets have covering dimension at most `d`. Let `S i j`,
for `i = 0, …, d` and `j` in a finite set `κ i`, be subsets of `Y` such that the intersection of the
sets `S i (a i)` with `i ∈ s` is contractible for every choice `a` and every nonempty set `s`. Then
there are `i` and a point that belongs to `S i j` for all `j`. -/
theorem exists_forall_mem_family_of_contractibleSpace [ContractibleSpace Y] [T2Space Y]
    (hY : ∀ K : Set Y, IsCompact K → HasCoveringDimLE K d) {κ : Fin (d + 1) → Type*}
    [∀ i, Finite (κ i)] {S : ∀ i, κ i → Set Y}
    (hS : ∀ (a : ∀ i, κ i) (s : Finset (Fin (d + 1))), s.Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, S i (a i))) :
    ∃ (i : Fin (d + 1)) (y : Y), ∀ j, y ∈ S i j := by
  classical
  -- the complex of the partial choices
  let K : PreAbstractSimplicialComplex (Σ i, κ i) :=
    { faces := {s | s.Nonempty ∧ ∃ a : ∀ i, κ i, ∀ p ∈ s, a p.1 = p.2}
      isRelLowerSet_faces := fun {_} ⟨hs, a, ha⟩ =>
        ⟨hs, fun _ hts ht => ⟨ht, a, fun p hp => ha p (hts hp)⟩⟩ }
  obtain ⟨m, C, f, hC, -, hnerve, hf⟩ :=
    exists_convex_family_of_contractibleSpace (S := fun p : Σ i, κ i => S p.1 p.2) K (by
      rintro s ⟨hs, a, ha⟩
      have h : (⋂ p ∈ s, S p.1 p.2) = ⋂ i ∈ s.image Sigma.fst, S i (a i) := by
        ext y
        rw [mem_iInter₂, mem_iInter₂, Finset.forall_mem_image]
        exact forall₂_congr fun p hp => by rw [ha p hp]
      rw [h]
      exact hS a _ (hs.image _))
  obtain ⟨i, y, hy⟩ := exists_fiber_meets_family_of_continuousOn hY
    (C := fun i j => C ⟨i, j⟩) (fun _ _ => hC _) (fun a => by
      have h : Finset.univ.image (fun i => (⟨i, a i⟩ : Σ i, κ i)) ∈ K :=
        ⟨univ_nonempty.image _, a, fun p hp => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 hp
          rfl⟩
      rw [← hnerve] at h
      exact h.2.2.mono fun x hx => mem_iInter.2 fun i =>
        mem_iInter₂.1 hx _ (mem_image_of_mem _ (mem_univ i)))
    convex_univ (fun _ _ => Set.subset_univ _) f.continuous.continuousOn
  refine ⟨i, y, fun j => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy j
  exact hf ⟨i, j⟩ ⟨x, hx, rfl⟩

/-- **The colorful Helly theorem for good covers** (G. Kalai, R. Meshulam, *A topological colorful
Helly theorem*; derived as in Section 1.1 of A. F. Holmsen, A. Hubard, arXiv:2609.10023). Let `L` be
a simplicial complex of dimension at most `d` with contractible realization. Let `S i j`, for
`i = 0, …, d` and `j` in a finite set `κ i`, be subsets of `|L|` that form a good cover: every
nonempty intersection of some of them is contractible. If every choice of one set for every `i` has
a common point, then there are `i` and a point that belongs to `S i j` for all `j`. -/
theorem exists_forall_mem_family_of_good_cover {V : Type*} {L : AbstractSimplicialComplex V}
    (hL : L.dimension ≤ d) [ContractibleSpace L.Realization] {κ : Fin (d + 1) → Type*}
    [∀ i, Finite (κ i)] {S : ∀ i, κ i → Set L.Realization}
    (hS : ∀ s : Finset (Σ i, κ i), s.Nonempty → (⋂ p ∈ s, S p.1 p.2).Nonempty →
      ContractibleSpace ↥(⋂ p ∈ s, S p.1 p.2))
    (hne : ∀ a : ∀ i, κ i, (⋂ i, S i (a i)).Nonempty) :
    ∃ (i : Fin (d + 1)) (y : L.Realization), ∀ j, y ∈ S i j := by
  classical
  refine exists_forall_mem_family_of_contractibleSpace
    (hasCoveringDimLE_of_isCompact_realization hL) fun a s hs => ?_
  have h := hS (s.image fun i => ⟨i, a i⟩) (hs.image _)
  rw [set_biInter_finset_image] at h
  exact h ((hne a).mono fun y hy => mem_iInter₂.2 fun i _ => mem_iInter.1 hy i)

end TopComb.OverlapHelly
