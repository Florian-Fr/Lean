module

public import TopComb.OrderedCellComplexes.CupProducts
public import TopComb.Trisp.GeneralizedSpace

/-!
# Nonzero cup products modulo two and the number of cells

Let `α₁, …, αₙ` be classes of positive degrees `d₁, …, dₙ` in the cohomology of a space `X` modulo
two. If `α₁ ⌣ ⋯ ⌣ αₙ ≠ 0`, then every simplicial cell complex homeomorphic to `X` has at least `2ⁿ`
cells of dimension `d₁ + ⋯ + dₙ`.

A **simplicial cell complex** is a complex glued from simplices in which the vertices of each cell
are different, but several cells may have the same vertices. It is described here by
`TopComb.GeneralizedComplex V`: a set of cells with a face relation and with a finite nonempty set
of vertices for each cell, such that each nonempty set of vertices of a cell spans exactly one face
of it. The space `K.Space` is glued from one simplex for each cell; no order of the vertices enters.
The proofs choose an order of the vertices, which turns `K` into a trisp (Δ-complex) with the same
cells and the same space.

Numbers of cells are elements of `ℕ∞`, so complexes with infinitely many cells are included.

## Main results

* `TopComb.two_pow_le_card_cells_of_cupProd_ne_zero`: the bound for simplicial cell complexes;
* `TopComb.GluingData.two_pow_le_card_simplex_of_cupProd_ne_zero`: the bound for trisps whose
  simplices have different vertices;
* `TopComb.GluingData.exists_two_mul_card_filter_le`: the averaging step. A cochain can be changed
  by a coboundary such that it vanishes on at least half of a finite family of simplices.

## References

* S. Avvakumov, R. Karasev, *Tensor rank of the determinant and periodic triangulations of `ℝⁿ`*,
  arXiv:2509.22333.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet TauCeti MonoidalCategory Finset

namespace TopComb

namespace GluingData

variable {S : GluingData.{0}}

/-- The coboundary of the characteristic function of the `0`-th face of a simplex takes the value
`1` on the simplex, if the vertices of the simplices are different. -/
theorem coboundary_single_face_zero (hS : S.IsRegular) [∀ n, DecidableEq (S.Simplex n)] {m : ℕ}
    (s : S.Simplex (m + 1)) :
    S.coboundary (ZMod 2) (ZMod 2) m (Pi.single (face (SimplexCategory.δ 0) s) 1) s = 1 := by
  rw [coboundary_single, sum_eq_single_of_mem (0 : Fin (m + 2)) (by simp)]
  · simp
  · intro i hi hi0
    exact absurd (SimplexCategory.δ_injective (hS.face_injective (mem_filter.1 hi).2)) hi0

/-- **The averaging step.** For a finite family of simplices of dimension `m + 1` and a cochain `c`
modulo two, there is a cochain `b` such that `c + δb` vanishes on at least half of the family. -/
theorem exists_two_mul_card_filter_le (hS : S.IsRegular) {m : ℕ} {ι : Type*} (E : Finset ι)
    (φ : ι → S.Simplex (m + 1)) (c : S.Simplex (m + 1) → ZMod 2) :
    ∃ b : S.Simplex m → ZMod 2,
      2 * #{i ∈ E | (c + S.coboundary (ZMod 2) (ZMod 2) m b) (φ i) ≠ 0} ≤ #E := by
  classical
  let f : ι → S.Simplex m := fun i ↦ face (SimplexCategory.δ 0) (φ i)
  let T : Finset (S.Simplex m) := E.image f
  let e : (T → ZMod 2) →ₗ[ZMod 2] (S.Simplex m → ZMod 2) :=
    Function.ExtendByZero.linearMap (ZMod 2) (ZMod 2) Subtype.val
  let v : ι → (T → ZMod 2) → ZMod 2 := fun i b ↦
    (c + S.coboundary (ZMod 2) (ZMod 2) m (e b)) (φ i)
  have hv (i : ι) (hi : i ∈ E) (b : T → ZMod 2) :
      v i (b + Pi.single ⟨f i, mem_image_of_mem f hi⟩ 1) = v i b + 1 := by
    have h1 : e (Pi.single ⟨f i, mem_image_of_mem f hi⟩ 1) = Pi.single (f i) 1 := by
      funext t
      change Function.extend Subtype.val (Pi.single _ (1 : ZMod 2)) (0 : S.Simplex m → ZMod 2) t = _
      by_cases ht : t ∈ T
      · rw [show t = Subtype.val (⟨t, ht⟩ : T) from rfl, Subtype.val_injective.extend_apply]
        by_cases h : t = f i
        · subst h
          simp
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' ↦ h (congrArg Subtype.val h'))]
      · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact ht a.2),
          Pi.single_eq_of_ne (fun h : t = f i ↦ ht (h ▸ mem_image_of_mem f hi))]
        rfl
    have h2 := coboundary_single_face_zero hS (φ i)
    simp only [v, map_add, h1, Pi.add_apply]
    rw [h2, add_assoc]
  have hcount (i : ι) (hi : i ∈ E) :
      2 * #{b : T → ZMod 2 | v i b ≠ 0} = Fintype.card (T → ZMod 2) := by
    have h1 : #{b : T → ZMod 2 | v i b ≠ 0} = #{b : T → ZMod 2 | ¬ v i b ≠ 0} := by
      have h2 (a : ZMod 2) : a + 1 = 0 ↔ a ≠ 0 := by revert a; decide
      have h3 (b : T → ZMod 2) : b + Pi.single ⟨f i, mem_image_of_mem f hi⟩ 1 +
          Pi.single ⟨f i, mem_image_of_mem f hi⟩ 1 = b := by
        rw [add_assoc, ← Pi.single_add, show (1 + 1 : ZMod 2) = 0 from rfl, Pi.single_zero,
          add_zero]
      refine card_nbij' (· + Pi.single ⟨f i, mem_image_of_mem f hi⟩ 1)
        (· + Pi.single ⟨f i, mem_image_of_mem f hi⟩ 1) ?_ ?_ (fun b _ ↦ h3 b) (fun b _ ↦ h3 b)
      · intro b hb
        have hb' : v i b ≠ 0 := by simpa using hb
        simpa [hv i hi, h2] using hb'
      · intro b hb
        have hb' : v i b = 0 := by simpa using hb
        simp [hv i hi, hb']
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (T → ZMod 2)))
      (fun b ↦ v i b ≠ 0)
    rw [card_univ] at h4
    omega
  have hsum : ∑ b : T → ZMod 2, 2 * #{i ∈ E | v i b ≠ 0} ≤ ∑ _ : T → ZMod 2, #E := by
    refine le_of_eq ?_
    rw [← mul_sum, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card _),
      ← smul_eq_mul #E, ← sum_const, sum_congr rfl fun i hi ↦ (hcount i hi).symm, ← mul_sum]
    congr 1
    simp only [card_filter]
    exact sum_comm
  obtain ⟨b, -, hb⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨e b, hb⟩

/-- Cocycles modulo two of positive degrees can be replaced by cohomologous cocycles such that at
most `|E| / 2ⁿ` elements of a finite family have nonzero values for all cocycles. -/
theorem exists_two_pow_mul_card_filter_le (hS : S.IsRegular) {ι : Type*} (E : Finset ι) :
    ∀ {n : ℕ} (d : Fin n → ℕ) (_ : ∀ i, d i ≠ 0) (φ : ∀ i, ι → S.Simplex (d i))
      (z : ∀ i, (homCochainsSSet (ZMod 2) (ZMod 2) (TopCat.toSSet.obj S.Space)).cycles (d i)),
      ∃ z' : ∀ i, (homCochainsSSet (ZMod 2) (ZMod 2) (TopCat.toSSet.obj S.Space)).cycles (d i),
        (∀ i, cycleClass S (ZMod 2) (z' i) = cycleClass S (ZMod 2) (z i)) ∧
          2 ^ n * #{x ∈ E | ∀ i, cellValues (z' i) (φ i x) ≠ 0} ≤ #E
  | 0, _, _, _, z => ⟨z, fun _ ↦ rfl, by simp⟩
  | n + 1, d, hd, φ, z => by
    obtain ⟨z', h1, h2⟩ := exists_two_pow_mul_card_filter_le hS E (fun i ↦ d i.succ)
      (fun i ↦ hd _) (fun i ↦ φ i.succ) fun i ↦ z i.succ
    have key : ∀ (m : ℕ) (_ : m ≠ 0) (ψ : ι → S.Simplex m) (F : Finset ι)
        (y : (homCochainsSSet (ZMod 2) (ZMod 2) (TopCat.toSSet.obj S.Space)).cycles m),
        ∃ y', cycleClass S (ZMod 2) y' = cycleClass S (ZMod 2) y ∧
          2 * #{x ∈ F | cellValues y' (ψ x) ≠ 0} ≤ #F := by
      intro m hm ψ F y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      obtain ⟨b, hb⟩ := exists_two_mul_card_filter_le hS F ψ (cellValues y)
      obtain ⟨y', h3, h4⟩ := exists_cellValues_add_coboundary y b
      exact ⟨y', h3, by rwa [h4]⟩
    obtain ⟨y, h3, h4⟩ := key (d 0) (hd 0) (φ 0)
      {x ∈ E | ∀ i, cellValues (z' i) (φ i.succ x) ≠ 0} (z 0)
    refine ⟨Fin.cons (α := fun i ↦ (homCochainsSSet (ZMod 2) (ZMod 2)
      (TopCat.toSSet.obj S.Space)).cycles (d i)) y z', Fin.cases h3 h1, ?_⟩
    have h5 : ({x ∈ E | ∀ i, cellValues ((Fin.cons (α := fun i ↦ (homCochainsSSet (ZMod 2) (ZMod 2)
        (TopCat.toSSet.obj S.Space)).cycles (d i)) y z') i) (φ i x) ≠ 0} : Finset ι) =
        {x ∈ {x ∈ E | ∀ i, cellValues (z' i) (φ i.succ x) ≠ 0} | cellValues y (φ 0 x) ≠ 0} := by
      ext x
      simp only [mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [h5, pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ h4).trans h2

/-- **Nonzero cup products and the number of simplices of a trisp.** If the product of `n` classes
of positive degrees `dᵢ` modulo two of the space of a trisp is nonzero, and the vertices of each
simplex are different, then there are at least `2ⁿ` simplices of dimension `∑ dᵢ`. This is
Theorem 1.1 of arXiv:2509.22333 for trisps. -/
theorem two_pow_le_card_simplex_of_cupProd_ne_zero (hS : S.IsRegular) {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, d i ≠ 0) (α : ∀ i, RingCohomology S.Space (ZMod 2) (d i)) (hα : cupProd d α ≠ 0) :
    (2 ^ n : ℕ∞) ≤ ENat.card (S.Simplex (∑ i, d i)) := by
  classical
  by_contra! hlt
  have hfin : Finite (S.Simplex (∑ i, d i)) :=
    ENat.card_lt_top.1 (hlt.trans_le le_top)
  have := Fintype.ofFinite (S.Simplex (∑ i, d i))
  rw [ENat.card_eq_coe_fintype_card] at hlt
  have hlt' : Fintype.card (S.Simplex (∑ i, d i)) < 2 ^ n := by exact_mod_cast hlt
  choose z hz using fun i ↦ exists_cycleClass_eq S (ZMod 2) (α i)
  obtain ⟨φ, hφ⟩ := exists_cocycle_cupProd S (ZMod 2) d
  obtain ⟨z', h1, h2⟩ := exists_two_pow_mul_card_filter_le hS univ d hd φ z
  obtain ⟨w, h3, h4⟩ := hφ z'
  apply hα
  rw [← funext fun i ↦ (h1 i).trans (hz i), ← h3]
  refine homologyπ_eq_zero_of_cellValues w fun s ↦ ?_
  rw [h4]
  by_contra hs
  have hs' : ∀ i, cellValues (z' i) (φ i s) ≠ 0 := fun i hi ↦ hs (prod_eq_zero (mem_univ i) hi)
  have h5 : 0 < #{x : S.Simplex (∑ i, d i) | ∀ i, cellValues (z' i) (φ i x) ≠ 0} :=
    card_pos.2 ⟨s, by simpa using hs'⟩
  rw [card_univ] at h2
  exact absurd ((Nat.le_mul_of_pos_right _ h5).trans h2) (not_le.2 hlt')

end GluingData

/-- The isomorphism of a homeomorphism of topological spaces. -/
abbrev homeomorphIso {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] (e : Y ≃ₜ X) :
    TopCat.of Y ≅ TopCat.of X :=
  TopCat.isoOfHomeo (X := TopCat.of Y) (Y := TopCat.of X) e

/-- A homeomorphism is injective on the cohomology of its target. -/
theorem injective_singularCohomologyMap_homeomorph {k : Type} [CommRing k] {Y X : Type}
    [TopologicalSpace Y] [TopologicalSpace X] (e : Y ≃ₜ X) (d : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (homeomorphIso e).hom d) := by
  refine Function.LeftInverse.injective (g := TopCat.singularCohomologyMap (homeomorphIso e).inv
    d) fun a ↦ ?_
  have h := TopCat.singularCohomologyMap_comp (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
    (M := 𝟙_ (ModuleCat.{0} k)) (homeomorphIso e).inv (homeomorphIso e).hom d
  rw [Iso.inv_hom_id, TopCat.singularCohomologyMap_id] at h
  exact (ConcreteCategory.congr_hom h a).symm

/-- A nonzero product of classes stays nonzero under a homeomorphism. -/
theorem cupProd_map_homeomorph_ne_zero {k : Type} [CommRing k] {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] (e : Y ≃ₜ X) {n : ℕ} {d : Fin n → ℕ}
    {α : ∀ i, RingCohomology (TopCat.of X) k (d i)} (hα : cupProd d α ≠ 0) :
    cupProd d (fun i ↦ TopCat.singularCohomologyMap (homeomorphIso e).hom (d i) (α i)) ≠ 0 := by
  rw [← singularCohomologyMap_cupProd]
  exact (map_ne_zero_iff _ (injective_singularCohomologyMap_homeomorph e _)).2 hα

/-- **Nonzero cup products modulo two and the number of cells.** Let `X` be a topological space and
let `αᵢ ∈ H^{dᵢ}(X; 𝔽₂)`, for `i < n`, be classes of positive degrees with nonzero cup product. Then
every simplicial cell complex homeomorphic to `X` has at least `2ⁿ` cells of dimension `∑ dᵢ`, that
is, with `∑ dᵢ + 1` vertices. This is Theorem 1.1 of arXiv:2509.22333; that the degrees are positive is
understood there. -/
theorem two_pow_le_card_cells_of_cupProd_ne_zero {X : Type} [TopologicalSpace X] {V : Type}
    (K : GeneralizedComplex V) (e : K.Space ≃ₜ X) {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, d i ≠ 0)
    (α : ∀ i, RingCohomology (TopCat.of X) (ZMod 2) (d i)) (hα : cupProd d α ≠ 0) :
    (2 ^ n : ℕ∞) ≤ ENat.card {σ : K.Cell // (K.vert σ).card = ∑ i, d i + 1} := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact GluingData.two_pow_le_card_simplex_of_cupProd_ne_zero GeneralizedComplex.gluing_isRegular hd
    _ (cupProd_map_homeomorph_ne_zero ((GeneralizedComplex.spaceHomeomorph K).trans e) hα)

end TopComb
