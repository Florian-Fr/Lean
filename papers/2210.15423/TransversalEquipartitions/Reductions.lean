module

public import TransversalEquipartitions.Piercing
public import TransversalEquipartitions.GaleDuality
public import TransversalEquipartitions.Lifting
public import TransversalEquipartitions.Polytopes
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Several hyperplanes and several Radon pairs: Lemma 3.1, Remark 3.2, Theorem 3.3

Gale duality turns `k` minimal Radon pairs of a point configuration into `k` linear hyperplanes
through its Gale transform (Lemma 3.1 of arXiv:2210.15423).

* `radonForm_of_linearPiercing`: linear piercing in `ℝ^{c+1}` gives the Radon form for every
  target dimension `d`. The affine relations of `n ≥ d + c + 2` points of `ℝ^d` contain `c + 1`
  independent ones; they are the coordinate rows of points `b j ∈ ℝ^{c+1}`, and a linear
  hyperplane `u^⊥` piercing the hulls of the sets `b(A)`, `A ∈ F`, gives the relation
  `j ↦ ⟪b j, u⟫`, whose sign classes are a Radon pair.
* `linearPiercing_of_radonForm`: the vertices of the polytopes together with a point in each
  pairwise intersection form a point set `Y` whose index sets have the intersection pattern of the
  polytopes; completed by a basis and the negative sum, it is the Gale transform of `n` points of
  `ℝ^{n-c-2}`, and Proposition 2.1(i) turns minimal Radon pairs into linear hyperplanes.
* `lemma_3_1`, `theorem_3_3_radon_piercing`, `remark_3_2_piercing`, `remark_3_2`.
-/

@[expose] public section

noncomputable section

open Finset Set TopComb Module
open scoped RealInnerProductSpace

namespace TransversalEquipartitions

/-! ### Preliminaries -/

/-- A colorable family has no empty member: `r` copies of `∅` would form a monochromatic
hyperedge. -/
theorem empty_not_mem_of_familyColorable {α : Type*} {r m : ℕ} {F : Set (Finset α)}
    (h : FamilyColorable r m F) : ∅ ∉ F := by
  intro h0
  obtain ⟨col, -, hp⟩ := h
  obtain ⟨a, b, hab⟩ := hp (fun _ => ∅) (fun _ => h0) (fun _ _ _ => Finset.disjoint_empty_left _)
  exact hab rfl

/-- A colorable family has nonempty members. -/
theorem KGColorable.nonempty {ι E : Type*} {r m : ℕ} {K : ι → Set E}
    (h : KGColorable r m K) (i : ι) : (K i).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨col, -, hp⟩ := h
  obtain ⟨a, b, hab⟩ := hp (fun _ => i) (fun _ _ _ => by simp [hne])
  exact hab rfl

/-- A nonzero real vector with coordinate sum zero has a positive and a negative coordinate. -/
theorem exists_pos_neg_of_sum_eq_zero {n : ℕ} {l : Fin n → ℝ} (hs : ∑ j, l j = 0)
    (hl : ∃ j, l j ≠ 0) : (∃ j, 0 < l j) ∧ ∃ j, l j < 0 := by
  obtain ⟨j₀, hj₀⟩ := hl
  constructor
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => h j).mp hs j₀ (Finset.mem_univ _)
    exact hj₀ this
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h j).mp hs j₀ (Finset.mem_univ _)
    exact hj₀ this

/-- A point of the convex hull of a set in an open half-space through the origin lies in it. -/
theorem inner_pos_of_mem_convexHull {q : ℕ} {S : Set (Pt q)} {u z : Pt q}
    (h : ∀ y ∈ S, 0 < ⟪u, y⟫) (hz : z ∈ convexHull ℝ S) : 0 < ⟪u, z⟫ :=
  convexHull_min (fun y hy => h y hy) (convex_halfSpace_gt (innerₗ (Pt q) u).isLinear 0) hz

theorem inner_neg_of_mem_convexHull {q : ℕ} {S : Set (Pt q)} {u z : Pt q}
    (h : ∀ y ∈ S, ⟪u, y⟫ < 0) (hz : z ∈ convexHull ℝ S) : ⟪u, z⟫ < 0 :=
  convexHull_min (fun y hy => h y hy) (convex_halfSpace_lt (innerₗ (Pt q) u).isLinear 0) hz

/-! ### Linear piercing gives the Radon form -/

/-- `n ≥ d + c + 2` points of `ℝ^d` have `c + 1` independent affine relations, the coordinate
rows of points `b j ∈ ℝ^{c+1}`: every `u` gives the affine relation `j ↦ ⟪b j, u⟫`, nonzero for
`u ≠ 0`. -/
theorem exists_relation_rows {n d c : ℕ} (hn : d + c + 2 ≤ n) (a : Fin n → Pt d) :
    ∃ b : Fin n → Pt (c + 1), ∀ u : Pt (c + 1),
      Gale.IsAffRel a (fun j => ⟪b j, u⟫) ∧ (u ≠ 0 → ∃ j, ⟪b j, u⟫ ≠ 0) := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ × Pt d :=
    LinearMap.prod (∑ i, LinearMap.proj i) (∑ i, (LinearMap.proj i).smulRight (a i))
  have hL (l : Fin n → ℝ) : L l = (∑ i, l i, ∑ i, l i • a i) := by
    simp [L]
  have hrank : c + 1 ≤ finrank ℝ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : finrank ℝ (LinearMap.range L) ≤ d + 1 := by
      calc _ ≤ finrank ℝ (ℝ × Pt d) := Submodule.finrank_le _
        _ = d + 1 := by simp [Module.finrank_prod, add_comm]
    rw [Module.finrank_fin_fun] at h1
    omega
  let B := Module.finBasis ℝ (LinearMap.ker L)
  let v : Fin (c + 1) → (Fin n → ℝ) := fun t => (B (Fin.castLE hrank t) : Fin n → ℝ)
  have hv : LinearIndependent ℝ v :=
    (B.linearIndependent.map' _ (Submodule.ker_subtype _)).comp _ (Fin.castLE_injective hrank)
  have hvL (t : Fin (c + 1)) : v t ∈ LinearMap.ker L := (B (Fin.castLE hrank t)).2
  let b : Fin n → Pt (c + 1) := fun j => WithLp.toLp 2 fun t => v t j
  have hb (u : Pt (c + 1)) : (fun j => ⟪b j, u⟫) = ∑ t, u t • v t := by
    funext j
    simp [b, PiLp.inner_apply, Finset.sum_apply]
  refine ⟨b, fun u => ⟨?_, fun hu => ?_⟩⟩
  · have hmem : (∑ t, u t • v t) ∈ LinearMap.ker L :=
      Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hvL t)
    rw [LinearMap.mem_ker, hL, Prod.mk_eq_zero] at hmem
    rw [hb]
    exact hmem
  · by_contra h
    push Not at h
    have hz : ∑ t, u t • v t = 0 := by
      rw [← hb]
      funext j
      exact h j
    have hu0 := Fintype.linearIndependent_iff.mp hv _ hz
    exact hu (by ext t; exact hu0 t)

/-- Lemma 3.1 of arXiv:2210.15423, implication (2) ⇒ (1), for every target dimension `d`: if
every finite family of polytopes in `ℝ^{c+1}` with `χ(KG^{2^k}) ≤ m` is pierced by `k` linear
hyperplanes, then every linear map `Δ_{n-1} → ℝ^d` with `n ≥ d + c + 2` has `k` minimal Radon pairs
avoiding a given family with `χ(KG^{2^k}) ≤ m`. -/
theorem radonForm_of_linearPiercing {c k m : ℕ} (h : LinearPiercing c k m) (d : ℕ) :
    RadonForm c d k m := by
  classical
  intro n hn a F hF
  obtain ⟨b, hb⟩ := exists_relation_rows hn a
  obtain ⟨col, hcol, hprop⟩ := hF
  let P : F → Finset (Pt (c + 1)) := fun A => A.1.image b
  have hbP (A : F) {j : Fin n} (hj : j ∈ A.1) :
      b j ∈ convexHull ℝ (P A : Set (Pt (c + 1))) :=
    subset_convexHull ℝ _ (by simpa [P] using ⟨j, hj, rfl⟩)
  have hK : KGColorable (2 ^ k) m (fun A : F => convexHull ℝ (P A : Set (Pt (c + 1)))) := by
    refine ⟨fun A => col A.1, fun A => hcol A.1 A.2, fun σ hσ => ?_⟩
    refine hprop (fun x => (σ x).1) (fun x => (σ x).2) fun x y hxy => ?_
    rw [Finset.disjoint_left]
    intro j hjx hjy
    exact Set.disjoint_left.mp (hσ x y hxy) (hbP (σ x) hjx) (hbP (σ y) hjy)
  obtain ⟨u, hu0, hpierce⟩ := h F P hK
  have hpn (t : Fin k) := exists_pos_neg_of_sum_eq_zero (hb (u t)).1.1 ((hb (u t)).2 (hu0 t))
  have hpair (t : Fin k) : IsRadonPair a (univ.filter fun j => 0 < ⟪b j, u t⟫)
      (univ.filter fun j => ⟪b j, u t⟫ < 0) := by
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hpn t
    refine radonPair_of_strict_relation (hb (u t)).1 ⟨j, by simpa using hj⟩
      ⟨j', by simpa using hj'⟩ (fun i hi => by simpa using hi) (fun i hi => by simpa using hi)
      fun i hi hi' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi hi'
    exact le_antisymm hi hi'
  have hmin (t : Fin k) := (hpair t).exists_minimal
  choose σ hσ τ hτ hστ using hmin
  refine ⟨σ, τ, hστ, fun s A hA hall => ?_⟩
  obtain ⟨t, z, hz, hzt⟩ := hpierce ⟨A, hA⟩
  have hAt := hall t
  simp only at hzt
  cases hst : s t
  · rw [hst] at hAt
    have hneg : ∀ y ∈ (P ⟨A, hA⟩ : Set (Pt (c + 1))), ⟪u t, y⟫ < 0 := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have := (Finset.mem_filter.mp (hτ t (hAt hj))).2
      rwa [real_inner_comm]
    exact (inner_neg_of_mem_convexHull hneg hz).ne hzt
  · rw [hst] at hAt
    have hpos : ∀ y ∈ (P ⟨A, hA⟩ : Set (Pt (c + 1))), 0 < ⟪u t, y⟫ := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have := (Finset.mem_filter.mp (hσ t (hAt hj))).2
      rwa [real_inner_comm]
    exact (inner_pos_of_mem_convexHull hpos hz).ne' hzt

/-! ### The Radon form gives linear piercing -/

/-- The points `Y`, a basis of `ℝ^q` and the negative of their sum: a centered spanning
configuration. -/
def completedConfig {N q : ℕ} (Y : Fin N → Pt q) : Fin (N + q + 1) → Pt q :=
  let first := Fin.append Y (EuclideanSpace.basisFun (Fin q) ℝ)
  Fin.snoc first (-∑ j, first j)

/-- The indices of the points `Y` inside `completedConfig Y`. -/
def configIndex (N q : ℕ) : Fin N ↪ Fin (N + q + 1) where
  toFun j := (j.castAdd q).castSucc
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin (N + q + 1) => j.val) h)

@[simp] theorem completedConfig_index {N q : ℕ} (Y : Fin N → Pt q) (j : Fin N) :
    completedConfig Y (configIndex N q j) = Y j := by
  change completedConfig Y (j.castAdd q).castSucc = Y j
  dsimp only [completedConfig]
  rw [Fin.snoc_castSucc, Fin.append_left]

theorem sum_completedConfig {N q : ℕ} (Y : Fin N → Pt q) : ∑ j, completedConfig Y j = 0 := by
  unfold completedConfig
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact add_neg_cancel _

theorem span_completedConfig {N q : ℕ} (Y : Fin N → Pt q) :
    Submodule.span ℝ (Set.range (completedConfig Y)) = ⊤ := by
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin q) ℝ).toBasis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨(i.natAdd N).castSucc, ?_⟩
  simp only [completedConfig, Fin.snoc_castSucc, Fin.append_right, OrthonormalBasis.coe_toBasis]

/-- Lemma 3.1 of arXiv:2210.15423, implication (1) ⇒ (2): if the Radon form holds for every
target dimension `d ≥ 1`, then every finite family of polytopes in `ℝ^{c+1}` with
`χ(KG^{2^k}) ≤ m` is pierced by `k` linear hyperplanes. -/
theorem linearPiercing_of_radonForm {c k m : ℕ} (h : ∀ d, 1 ≤ d → RadonForm c d k m) :
    LinearPiercing c k m := by
  classical
  intro ι _ P hK
  have : Fintype ι := Fintype.ofFinite ι
  let e₀ : Pt (c + 1) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => e₀, fun _ => he₀, fun i => (IsEmpty.false i).elim⟩
  let hull (i : ι) : Set (Pt (c + 1)) := convexHull ℝ (P i : Set (Pt (c + 1)))
  -- a point in each pairwise intersection
  let z (i j : ι) : Pt (c + 1) := if hij : (hull i ∩ hull j).Nonempty then hij.some else 0
  let Q (i : ι) : Finset (Pt (c + 1)) :=
    P i ∪ (univ.filter fun j => (hull i ∩ hull j).Nonempty).image (z i) ∪
      (univ.filter fun j => (hull j ∩ hull i).Nonempty).image (fun j => z j i)
  have hQhull (i : ι) : convexHull ℝ (Q i : Set (Pt (c + 1))) = hull i := by
    apply le_antisymm
    · refine convexHull_min (fun x hx => ?_) (convex_convexHull ℝ _)
      simp only [Q, Finset.coe_union, Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq] at hx
      rcases hx with (hx | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · exact subset_convexHull ℝ _ hx
      · simp only [z, dite_eq_left hj]
        exact hj.some_mem.1
      · simp only [z, dite_eq_left hj]
        exact hj.some_mem.2
    · exact convexHull_mono fun x hx => by simp [Q, Finset.mem_coe.mp hx]
  have hQmeet (i j : ι) (hij : (hull i ∩ hull j).Nonempty) : z i j ∈ Q i ∧ z i j ∈ Q j := by
    constructor
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, by simpa using hij, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simpa using hij, rfl⟩)
  -- the points, enumerated
  let W : Finset (Pt (c + 1)) := univ.biUnion Q
  let N := W.card
  let Y : Fin N → Pt (c + 1) := fun j => (W.equivFin.symm j).1
  let idx (i : ι) : Finset (Fin N) := univ.filter fun j => Y j ∈ Q i
  have hidx (i : ι) {x : Pt (c + 1)} (hx : x ∈ Q i) : ∃ j ∈ idx i, Y j = x := by
    have hxW : x ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    refine ⟨W.equivFin ⟨x, hxW⟩, ?_, ?_⟩ <;>
      simp [idx, Y, hx]
  have hYQ (i : ι) {j : Fin N} (hj : j ∈ idx i) : Y j ∈ Q i := (Finset.mem_filter.mp hj).2
  have hN : 1 ≤ N := by
    obtain ⟨i⟩ := hι
    obtain ⟨x, hx⟩ := convexHull_nonempty_iff.mp (hK.nonempty i)
    have hxW : x ∈ W :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [Q, Finset.mem_coe.mp hx]⟩
    exact Finset.card_pos.mpr ⟨x, hxW⟩
  -- the Gale transform of the completed configuration
  let b := completedConfig Y
  obtain ⟨a, ha⟩ : ∃ a : Fin (N + (c + 1) + 1) → Pt N, Gale.IsGaleDual a b := by
    have hex := Gale.exists_isGaleDual b (sum_completedConfig Y)
      (Gale.linearIndependent_coordinateRows_of_span b (span_completedConfig Y)) (by omega)
    have hdim : N + (c + 1) + 1 - (c + 1) - 1 = N := by omega
    rw [hdim] at hex
    exact hex
  let e := configIndex N (c + 1)
  let F' : Set (Finset (Fin (N + (c + 1) + 1))) := Set.range fun i => (idx i).map e
  obtain ⟨col, hcol, hprop⟩ := hK
  have hF' : FamilyColorable (2 ^ k) m F' := by
    refine ⟨fun S => if hS : ∃ i, (idx i).map e = S then col hS.choose else 0, ?_, ?_⟩
    · rintro S ⟨i, rfl⟩
      have hS : ∃ i', (idx i').map e = (idx i).map e := ⟨i, rfl⟩
      simp only [dite_eq_left hS]
      exact hcol _
    · intro σ hσ hdis
      have hex (x : Fin (2 ^ k)) : ∃ i, (idx i).map e = σ x := hσ x
      let ii (x : Fin (2 ^ k)) : ι := (hex x).choose
      have hii (x : Fin (2 ^ k)) : (idx (ii x)).map e = σ x := (hex x).choose_spec
      have hdisj : ∀ x y, x ≠ y → Disjoint (hull (ii x)) (hull (ii y)) := by
        intro x y hxy
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne
        obtain ⟨h1, h2⟩ := hQmeet _ _ (Set.nonempty_iff_ne_empty.mpr hne)
        obtain ⟨j, hj, hjz⟩ := hidx _ h1
        have hj' : j ∈ idx (ii y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz ▸ h2⟩
        have hjx : e j ∈ σ x := by rw [← hii x]; exact Finset.mem_map_of_mem e hj
        have hjy : e j ∈ σ y := by rw [← hii y]; exact Finset.mem_map_of_mem e hj'
        exact Finset.disjoint_left.mp (hdis x y hxy) hjx hjy
      obtain ⟨x, y, hxy⟩ := hprop ii hdisj
      refine ⟨x, y, ?_⟩
      simp only [dite_eq_left (hex x), dite_eq_left (hex y)]
      exact hxy
  obtain ⟨σ, τ, hστ, havoid⟩ := h N hN (N + (c + 1) + 1) (by omega) a F' hF'
  have hsep (t : Fin k) := proposition_2_1_i ha (hστ t)
  choose u hupos huneg huzero using hsep
  have hu0 (t : Fin k) : u t ≠ 0 := by
    obtain ⟨w, hw, -⟩ := (hστ t).1.2
    obtain ⟨y, hy⟩ := convexHull_nonempty_iff.mp ⟨w, hw⟩
    obtain ⟨j, hj, -⟩ := hy
    intro h0
    have := hupos t j hj
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  refine ⟨u, hu0, fun i => ?_⟩
  set A := (idx i).map e
  have hA : A ∈ F' := ⟨i, rfl⟩
  obtain ⟨t, hσt, hτt⟩ : ∃ t, ¬ A ⊆ σ t ∧ ¬ A ⊆ τ t := by
    by_contra hcon
    push Not at hcon
    refine havoid (fun t => decide (A ⊆ σ t)) A hA fun t => ?_
    by_cases hAσ : A ⊆ σ t
    · simp [hAσ]
    · simp only [hAσ, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hcon t hAσ
  obtain ⟨j₁, hj₁A, hj₁σ⟩ := Finset.not_subset.mp hσt
  obtain ⟨j₂, hj₂A, hj₂τ⟩ := Finset.not_subset.mp hτt
  obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.mp hj₁A
  obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.mp hj₂A
  have hle : ⟪u t, Y j₁⟫ ≤ 0 := by
    rw [real_inner_comm, ← completedConfig_index Y j₁]
    by_cases hτ : e j₁ ∈ τ t
    · exact (huneg t _ hτ).le
    · exact (huzero t _ hj₁σ hτ).le
  have hge : 0 ≤ ⟪u t, Y j₂⟫ := by
    rw [real_inner_comm, ← completedConfig_index Y j₂]
    by_cases hσ : e j₂ ∈ σ t
    · exact (hupos t _ hσ).le
    · exact (huzero t _ hσ hj₂τ).ge
  obtain ⟨w, hw, hwt⟩ := exists_inner_eq_of_bounds (S := (Q i : Set (Pt (c + 1)))) (u t) 0
    (Finset.mem_coe.mpr (hYQ i hj₁)) (Finset.mem_coe.mpr (hYQ i hj₂)) hle hge
  exact ⟨t, w, (hQhull i).subset hw, hwt⟩

/-- Lemma 3.1 of arXiv:2210.15423: the Radon form (1) for every target dimension `d ≥ 1` is
equivalent to linear piercing (2) in `ℝ^{c+1}`. -/
theorem lemma_3_1 {c k m : ℕ} (_hc : 1 ≤ c) (_hk : 1 ≤ k) (_hm : 1 ≤ m) :
    (∀ d, 1 ≤ d → RadonForm c d k m) ↔ LinearPiercing c k m :=
  ⟨linearPiercing_of_radonForm, fun h d _ => radonForm_of_linearPiercing h d⟩

/-! ### From linear to affine hyperplanes -/

/-- The homogeneous lift respects affine combinations. -/
theorem liftPoint_combo {d : ℕ} (x y : Pt d) {a b : ℝ} (hab : a + b = 1) :
    liftPoint (a • x + b • y) = a • liftPoint x + b • liftPoint y := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [liftPoint, hab]
  · simp [liftPoint]

theorem liftPoint_injective {d : ℕ} : Function.Injective (liftPoint (d := d)) := by
  intro x y h
  ext i
  simpa [liftPoint] using congrArg (fun w : Pt (d + 1) => w i.castSucc) h

/-- The lift of a convex hull is the convex hull of the lift. -/
theorem convexHull_image_liftPoint {d : ℕ} (S : Set (Pt d)) :
    convexHull ℝ (liftPoint '' S) = liftPoint '' convexHull ℝ S := by
  apply le_antisymm
  · refine convexHull_min (Set.image_mono (subset_convexHull ℝ S)) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, convex_convexHull ℝ S hx hy ha hb hab, liftPoint_combo x y hab⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine convexHull_min (t := {x | liftPoint x ∈ convexHull ℝ (liftPoint '' S)})
      (fun y hy => subset_convexHull ℝ _ ⟨y, hy, rfl⟩) ?_ hx
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, liftPoint_combo x y hab]
    exact convex_convexHull ℝ _ hx hy ha hb hab

/-- Linear piercing in `ℝ^{c+1}` gives affine piercing in `ℝ^c`, placing `ℝ^c` at height one
(the first step of the proof of Theorem 3.3 of arXiv:2210.15423). -/
theorem affinePiercing_of_linearPiercing {c k m : ℕ} (hc : 1 ≤ c) (h : LinearPiercing c k m) :
    AffinePiercing c k m := by
  classical
  intro ι _ P hK
  let P' (i : ι) : Finset (Pt (c + 1)) := (P i).image liftPoint
  have hP' (i : ι) : convexHull ℝ (P' i : Set (Pt (c + 1))) =
      liftPoint '' convexHull ℝ (P i : Set (Pt c)) := by
    rw [← convexHull_image_liftPoint]
    simp [P']
  have hK' : KGColorable (2 ^ k) m (fun i => convexHull ℝ (P' i : Set (Pt (c + 1)))) := by
    obtain ⟨col, hcol, hprop⟩ := hK
    refine ⟨col, hcol, fun σ hσ => hprop σ fun x y hxy => ?_⟩
    have := hσ x y hxy
    simp only [hP'] at this
    exact (Set.disjoint_image_iff liftPoint_injective).mp this
  obtain ⟨u, hu0, hpierce⟩ := h ι P' hK'
  let e₀ : Pt c := EuclideanSpace.single ⟨0, hc⟩ 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  let H (t : Fin k) : Pt c × ℝ :=
    if spatialPart (u t) ≠ 0 then (spatialPart (u t), -u t (Fin.last c)) else (e₀, 0)
  refine ⟨H, fun t => ?_, fun i => ?_⟩
  · by_cases ht : spatialPart (u t) ≠ 0
    · simp [H, ht]
    · simp only [H, ht, ite_false]
      exact he₀
  · obtain ⟨t, w, hw, hwt⟩ := hpierce i
    simp only [hP'] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    simp only at hwt
    rw [real_inner_comm, inner_liftPoint] at hwt
    have ht : spatialPart (u t) ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left, zero_add] at hwt
      exact hu0 t (eq_zero_of_spatialPart_eq_zero h0 hwt)
    refine ⟨t, x, hx, ?_⟩
    simp only [H, ht, ne_eq, not_false_eq_true, ↓reduceIte]
    linarith

/-! ### Theorem 3.3 and Remark 3.2 -/

/-- Theorem 3.3 of arXiv:2210.15423, implication (1) ⇒ (2): if the Radon form holds for every
target dimension `d ≥ 1`, then every finite family of polytopes in `ℝ^c` with
`χ(KG^{2^k}) ≤ m` is pierced by `k` affine hyperplanes. -/
theorem theorem_3_3_radon_piercing {c k m : ℕ} (hc : 1 ≤ c) (_hk : 1 ≤ k) (_hm : 1 ≤ m)
    (h : ∀ d, 1 ≤ d → RadonForm c d k m) : AffinePiercing c k m :=
  affinePiercing_of_linearPiercing hc (linearPiercing_of_radonForm h)

/-- Theorem 3.3 of arXiv:2210.15423, implication (1) ⇒ (3): if the Radon form holds for every
target dimension `d ≥ 1`, then `Δ(m, k) ≤ c`. -/
theorem theorem_3_3 {c k m : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : ∀ d, 1 ≤ d → RadonForm c d k m) : PointEquipartProp m k c :=
  theorem_3_3_piercing_equipart (theorem_3_3_radon_piercing hc hk hm h)

/-- Remark 3.2 of arXiv:2210.15423, first step: Dolnikov's theorem (`theorem_1_2`) gives
statement (2) of Lemma 3.1 for `k = 1` and `c = m`. The color classes are intersecting families
in `ℝ^{m+1}`; adding the origin as one more family forces the hyperplane through the origin. -/
theorem remark_3_2_piercing (m : ℕ) : LinearPiercing m 1 m := by
  classical
  intro ι _ P hK
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨col, hcol, hprop⟩ := hK
  let Fam : Fin (m + 1) → Finset (Finset (Pt (m + 1))) := fun l =>
    if l.val < m then (univ.filter fun i => col i = l.val).image P else {{0}}
  have hint : ∀ l, ∀ A ∈ Fam l, ∀ B ∈ Fam l,
      (convexHull ℝ (A : Set (Pt (m + 1))) ∩ convexHull ℝ (B : Set (Pt (m + 1)))).Nonempty := by
    intro l A hA B hB
    by_cases hl : l.val < m
    · simp only [Fam, hl, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hA hB
      obtain ⟨i, hi, rfl⟩ := hA
      obtain ⟨j, hj, rfl⟩ := hB
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
      obtain ⟨x, y, hxy⟩ := hprop (fun a => if a.val = 0 then i else j) fun x y hxy => by
        have hx := x.isLt
        have hy := y.isLt
        simp only [pow_one] at hx hy
        rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h0 <;>
          rcases (by omega : y.val = 0 ∨ y.val = 1) with h1 | h1
        · exact absurd (Fin.ext (h0.trans h1.symm)) hxy
        · simp [h0, h1, hne]
        · simp [h0, h1, hne.symm]
        · exact absurd (Fin.ext (h0.trans h1.symm)) hxy
      apply hxy
      split_ifs <;> simp [hi, hj]
    · simp only [Fam, hl, ↓reduceIte, Finset.mem_singleton] at hA hB
      subst hA hB
      simp
  obtain ⟨u, c₀, hu, hall⟩ := theorem_1_2 (by omega) Fam hint
  have hc₀ : c₀ = 0 := by
    obtain ⟨z, hz, hzc⟩ := hall (Fin.last m) {0} (by simp [Fam])
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hz
    rw [hz, inner_zero_right] at hzc
    exact hzc.symm
  refine ⟨fun _ => u, fun _ => hu, fun i => ⟨0, ?_⟩⟩
  have hmem : P i ∈ Fam ⟨col i, by have := hcol i; omega⟩ := by
    simp only [Fam, hcol i, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨i, rfl, rfl⟩
  obtain ⟨z, hz, hzc⟩ := hall _ (P i) hmem
  exact ⟨z, hz, by simp [hzc, hc₀]⟩

/-- Remark 3.2 of arXiv:2210.15423: by Lemma 3.1 (`radonForm_of_linearPiercing`), Dolnikov's
theorem gives the linear case of Sarkaria's theorem (Theorem 1.8). For every linear map
`Δ_{d+m+1} → ℝ^d`, given by the vertex images `a`, and every family `F` with `χ(KG(F)) ≤ m`, there
is a minimal Radon pair neither side of which contains a member of `F`. -/
theorem remark_3_2 {d m : ℕ} (a : Fin (d + m + 2) → Pt d) (F : Set (Finset (Fin (d + m + 2))))
    (hF : FamilyColorable 2 m F) :
    ∃ σ τ, IsMinRadonPair a σ τ ∧ (∀ A ∈ F, ¬ A ⊆ σ) ∧ ∀ A ∈ F, ¬ A ⊆ τ := by
  obtain ⟨σ, τ, hστ, hav⟩ := radonForm_of_linearPiercing (remark_3_2_piercing m) d
    (d + m + 2) le_rfl a F (by simpa using hF)
  refine ⟨σ 0, τ 0, hστ 0, fun A hA hsub => hav (fun _ => true) A hA fun t => ?_,
    fun A hA hsub => hav (fun _ => false) A hA fun t => ?_⟩
  · rw [Subsingleton.elim t 0]
    simpa using hsub
  · rw [Subsingleton.elim t 0]
    simpa using hsub

end TransversalEquipartitions
