module

public import TopComb.Expansion.BuildingLike
public import TopComb.CohenMacaulay.Matroid
public import TopComb.Arrangement.HyperplaneMatroid
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Expansion of basis-transitive matroids

If a finite group of automorphisms of a matroid of rank `r` is transitive on the bases, then the
complex of the independent sets is a coboundary expander on the faces with `n < r` vertices, with
constant at least `1 / (C(r, n + 1) C(r + n, n + 1))`; the constant does not depend on the number of
elements. This is Corollary 3.1 of A. Lubotzky, R. Meshulam, S. Mozes, *Expansion of building-like
complexes* (arXiv:1407.6303); the carrier of a face `τ` for a basis `s` is the complex of the
independent subsets of `s ∪ τ`.

* `cohomologyVanishes_of_acyc`: the cohomology vanishes if the homology of set chains does; the
  equivalence, for faces with at least one vertex, is `cohomologyVanishes_iff_hZero`;
* `cohomologyVanishes_indep`: the cohomology of the independent sets below the rank;
* `isExpanding_matroid`: the theorem;
* `isExpanding_linearIndepOn`: the linearly independent sets of a finite vector space.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.Expansion

/-- Vanishing of the cohomology on the faces with `m` vertices is the vanishing of the homology,
also for `m = 0`. -/
theorem cohomologyVanishes_of_acyc {α : Type*} [LinearOrder α] {S : Set (Finset α)} {m : ℕ}
    (h : SetChain.Acyc (ZMod 2) S m) : CohomologyVanishes S m := by
  rcases m with _ | m
  · intro φ hφ
    refine ⟨0, fun s hs h0 => ?_⟩
    obtain rfl := Finset.card_eq_zero.1 h0
    obtain ⟨y, hy, hby⟩ := h (Finsupp.single ∅ 1)
      (Finsupp.single_mem_supported _ _ ⟨hs, Finset.card_empty⟩)
      (by simp [SetChain.bd_single, SetChain.bdFace])
    have h1 := evalTwo_bd φ y
    rw [hby, evalTwo_single, one_mul, evalTwo_eq_sum_support, Finset.sum_eq_zero] at h1
    · simpa using h1
    · intro t ht
      obtain ⟨h2, h3⟩ := (Finsupp.mem_supported _ _).1 hy ht
      exact hφ t h2 h3
  · exact (cohomologyVanishes_iff_hZero S m).2 h

variable {α : Type*} [DecidableEq α]

/-- The reduced cohomology of a Cohen–Macaulay complex vanishes below its dimension. -/
theorem cohomologyVanishes_of_isCohenMacaulay {K : PreAbstractSimplicialComplex α}
    (hK : IsCohenMacaulay (ZMod 2) K) {τ : Finset α} (hτ : τ ∈ K) {m : ℕ} (hm : m < #τ) :
    CohomologyVanishes (augFaces K) m := by
  rename_i inst
  obtain ⟨o⟩ := exists_linearOrder α
  obtain rfl : inst = o.toDecidableEq := Subsingleton.elim _ _
  exact cohomologyVanishes_of_acyc (hK.isAcyclicBelow hτ o m hm)

/-- The cohomology of the complex of the independent sets of a finite matroid vanishes on the faces
with fewer vertices than some independent set. -/
theorem cohomologyVanishes_indep (M : Matroid α) [M.Finite] {τ : Finset α}
    (hτ : M.Indep (τ : Set α)) {m : ℕ} (hm : m < #τ) :
    CohomologyVanishes {σ : Finset α | M.Indep (σ : Set α)} m := by
  have h1 : {σ : Finset α | M.Indep (σ : Set α)} = augFaces (matroidComplex M) := by
    ext σ
    rw [Set.mem_ofPred_eq, mem_augFaces, mem_matroidComplex]
    rcases σ.eq_empty_or_nonempty with rfl | hσ
    · simp
    · simp [hσ, hσ.ne_empty]
  rw [h1]
  exact cohomologyVanishes_of_isCohenMacaulay (isCohenMacaulay_matroidComplex M (ZMod 2))
    (mem_matroidComplex.2 ⟨Finset.card_pos.1 (by omega), hτ⟩) hm

variable [Fintype α] {G : Type*} [Group G] [Fintype G] [MulAction G α]

/-- **Expansion of basis-transitive matroids** (Corollary 3.1 of A. Lubotzky, R. Meshulam and S.
Mozes, arXiv:1407.6303). Let `M` be a matroid of rank `r` on a finite set and `G` a finite group of
automorphisms of `M` that is transitive on the bases. For `n < r` the complex of the independent
sets is a coboundary expander on the faces with `n` vertices, with constant
`1 / (C(r, n + 1) C(r + n, n + 1))`, for the norm `topNorm` that weights an independent set by the
number of bases containing it, divided so that the independent sets of each cardinality have total
weight `1`. -/
theorem isExpanding_matroid (M : Matroid α) {r n : ℕ} (hr : M.eRank = r) (hn : n < r)
    (hG : ∀ (g : G) (s : Finset α), M.Indep (s : Set α) → M.Indep ((g • s : Finset α) : Set α))
    (htrans : ∀ s t : Finset α, M.IsBase (s : Set α) → M.IsBase (t : Set α) → ∃ g : G, g • s = t) :
    IsExpanding (topNorm {s : Finset α | M.Indep (s : Set α)} r)
      {s : Finset α | M.Indep (s : Set α)} n
        (1 / (r.choose (n + 1) * (r + n).choose (n + 1))) := by
  classical
  set S := {s : Finset α | M.Indep (s : Set α)} with hS
  have hcard : ∀ s : Finset α, M.IsBase (s : Set α) → #s = r := fun s hs => by
    have h := hs.encard_eq_eRank
    rw [hr, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hbase : ∀ s : Finset α, M.Indep (s : Set α) → #s = r → M.IsBase (s : Set α) :=
      fun s hs h => by
    obtain ⟨B, hB, hsB⟩ := hs.exists_isBase_superset
    have h1 : (B.toFinset : Set α) = B := Set.coe_toFinset B
    have h2 := hcard B.toFinset (h1.symm ▸ hB)
    have h3 : s = B.toFinset := Finset.eq_of_subset_of_card_le
      (Finset.coe_subset.1 (h1.symm ▸ hsB)) (by rw [h2, h])
    rw [h3, h1]
    exact hB
  let ι : SubMulAction G (Finset α) :=
    { carrier := {s | M.IsBase (s : Set α)}
      smul_mem' := fun g s hs => hbase _ (hG g s hs.indep) (by
        rw [Finset.card_smul_finset, hcard s hs]) }
  have hne : Nonempty ι := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨⟨B.toFinset, by
      change M.IsBase (B.toFinset : Set α)
      rwa [Set.coe_toFinset]⟩⟩
  have hι : ∀ s : ι, M.IsBase ((s : Finset α) : Set α) := fun s => s.2
  have : Fintype ι := Fintype.ofFinite ι
  let B : ι → Finset α → Set (Finset α) := fun s τ =>
    {σ | M.Indep (σ : Set α) ∧ σ ⊆ (s : Finset α) ∪ τ}
  have hcount : ∀ (s : ι) (τ : Finset α), #τ = n → ∀ P : Finset (Finset α),
      (∀ θ ∈ P, θ ∈ B s τ ∧ #θ = n + 1) → #P ≤ (r + n).choose (n + 1) := by
    intro s τ hτn P hP
    refine (Finset.card_le_card (t := ((s : Finset α) ∪ τ).powersetCard (n + 1)) fun θ hθ =>
      Finset.mem_powersetCard.2 ⟨(hP θ hθ).1.2, (hP θ hθ).2⟩).trans ?_
    rw [Finset.card_powersetCard]
    refine Nat.choose_le_choose _ ((Finset.card_union_le _ _).trans ?_)
    rw [hcard _ (hι s), hτn]
  refine isExpanding_of_acyclicCarriers (G := G) (ι := ι) (a := (r + n).choose (n + 1))
    (fun s (hs : M.Indep (s : Set α)) t ht => hs.subset (Finset.coe_subset.2 ht))
    (fun s (hs : M.Indep (s : Set α)) => ?_) (fun g s hs => hG g s hs)
    (fun σ hσ σ' hσ' h h' => htrans σ σ' (hbase σ hσ h) (hbase σ' hσ' h'))
    B
    (fun s τ _ _ σ hσ => hσ.1) (fun s τ hτ _ => ⟨hτ, Finset.subset_union_right⟩)
    (fun s τ _ _ σ hσ η hη => ⟨hη.1, hη.2.trans (Finset.union_subset_union_right hσ)⟩)
    (fun g s τ _ _ η hη => ⟨hG g η hη.1, ?_⟩) (fun s τ _ hτn => ?_) (Nat.choose_pos (by omega))
    ?_
  · obtain ⟨B, hB, hsB⟩ := hs.exists_isBase_superset
    have h1 : (B.toFinset : Set α) = B := Set.coe_toFinset B
    exact ⟨B.toFinset, by rw [hS, Set.mem_ofPred_eq, h1]; exact hB.indep,
      hcard _ (h1.symm ▸ hB), Finset.coe_subset.1 (h1.symm ▸ hsB)⟩
  · have h1 : g • ((s : Finset α) ∪ τ) = ((g • s : ι) : Finset α) ∪ g • τ := by
      rw [Finset.smul_finset_union]
      rfl
    rw [← h1]
    exact Finset.smul_finset_subset_smul_finset hη.2
  · -- the independent subsets of `s ∪ τ` form a matroid that contains the basis `s`
    have h1 : B s τ =
        {σ : Finset α |
          (M.restrict (((s : Finset α) ∪ τ : Finset α) : Set α)).Indep (σ : Set α)} := by
      ext σ
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matroid.restrict_indep_iff, Finset.coe_subset]
    rw [h1]
    have : (M.restrict (((s : Finset α) ∪ τ : Finset α) : Set α)).Finite :=
      ⟨Finset.finite_toSet _⟩
    have h2 : (M.restrict (((s : Finset α) ∪ τ : Finset α) : Set α)).Indep
        ((s : Finset α) : Set α) :=
      Matroid.restrict_indep_iff.2 ⟨(hι s).indep, Finset.coe_subset.2 Finset.subset_union_left⟩
    refine cohomologyVanishes_indep _ h2 ?_
    rw [hcard _ (hι s)]
    omega
  · intro s τ _ hτn η _ hηn P hP
    refine hcount s τ hτn P fun θ hθ => ⟨(hP θ hθ).1, ?_⟩
    obtain ⟨g, hg⟩ := (hP θ hθ).2
    rw [← hg, Finset.card_smul_finset, hηn]

/-- **Expansion of the complex of linearly independent sets** of a finite vector space `V` of
dimension `r`, the example in Section 3.1 of arXiv:1407.6303: it is a coboundary expander on the
faces with `n < r` vertices, with constant `1 / (C(r, n + 1) C(r + n, n + 1))`, which does not
depend on the field. -/
theorem isExpanding_linearIndepOn (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [Fintype V] [DecidableEq V] {r n : ℕ} (hr : Module.finrank k V = r) (hn : n < r) :
    IsExpanding (topNorm {s : Finset V | LinearIndepOn k id (s : Set V)} r)
      {s : Finset V | LinearIndepOn k id (s : Set V)} n
        (1 / (r.choose (n + 1) * (r + n).choose (n + 1))) := by
  classical
  have : Module.Finite k V := inferInstance
  have hfin : Finite (V ≃ₗ[k] V) :=
    Finite.of_injective (fun e => (e : V → V)) DFunLike.coe_injective
  have : Fintype (V ≃ₗ[k] V) := Fintype.ofFinite _
  have hspan : ∀ s : Finset V, (linearMatroid (k := k) (id : V → V)).IsBase (s : Set V) →
      ∃ b : Module.Basis s k V, ∀ x, b x = x := by
    intro s hs
    have h1 : LinearIndepOn k id (s : Set V) := hs.indep
    have h1' : LinearIndependent k fun x : s => (x : V) := h1
    refine ⟨Module.Basis.mk h1' fun x _ => ?_, fun x => by rw [Module.Basis.mk_apply]⟩
    have h2 := hs.closure_eq
    rw [linearMatroid_ground] at h2
    have h3 : x ∈ (linearMatroid (k := k) (id : V → V)).closure (s : Set V) := h2 ▸ Set.mem_univ x
    rw [mem_closure_linearMatroid_iff] at h3
    simpa using h3
  have hrank : (linearMatroid (k := k) (id : V → V)).eRank = r := by
    obtain ⟨B, hB⟩ := (linearMatroid (k := k) (id : V → V)).exists_isBase
    have h1 : (B.toFinset : Set V) = B := Set.coe_toFinset B
    obtain ⟨b, -⟩ := hspan B.toFinset (h1.symm ▸ hB)
    have h2 := Module.finrank_eq_card_basis b
    rw [hr, Fintype.card_coe] at h2
    rw [← hB.encard_eq_eRank, ← h1, Set.encard_coe_eq_coe_finsetCard, h2]
  refine isExpanding_matroid (G := V ≃ₗ[k] V) (linearMatroid (k := k) (id : V → V)) hrank hn
    (fun g s hs => ?_) fun s t hs ht => ?_
  · have h1 : LinearIndepOn k id (s : Set V) := hs
    change LinearIndepOn k id ((g • s : Finset V) : Set V)
    rw [Finset.coe_smul_finset]
    exact LinearIndepOn.id_image (v := fun x : V => g x)
      (LinearIndependent.map' h1 g.toLinearMap (LinearMap.ker_eq_bot.2 g.injective))
  · obtain ⟨b, hb⟩ := hspan s hs
    obtain ⟨b', hb'⟩ := hspan t ht
    have h1 : #s = #t := by
      rw [← Fintype.card_coe, ← Fintype.card_coe, ← Module.finrank_eq_card_basis b,
        ← Module.finrank_eq_card_basis b']
    let e : s ≃ t := Finset.equivOfCardEq h1
    refine ⟨b.equiv b' e, ?_⟩
    ext x
    rw [Finset.mem_smul_finset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h2 := b.equiv_apply ⟨y, hy⟩ b' e
      rw [hb, hb'] at h2
      change (b.equiv b' e) y ∈ t
      rw [h2]
      exact (e ⟨y, hy⟩).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).2, ?_⟩
      have h2 := b.equiv_apply (e.symm ⟨x, hx⟩) b' e
      rw [hb, hb', Equiv.apply_symm_apply] at h2
      exact h2

end TopComb.Expansion
