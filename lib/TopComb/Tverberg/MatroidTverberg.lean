module

public import Mathlib.NumberTheory.Bertrand
public import TopComb.CohenMacaulay.MatroidDeletedJoin
public import TopComb.Index.SarkariaInequality
public import TopComb.Tverberg.JoinTestMapPrimePower

/-!
# A Tverberg type theorem for matroids

Let `M` be a matroid of rank `d + 1` on a finite set `α`, and let `|M|` be the space of the complex
of its independent sets, that is, the set of all points of the simplex on `α` with independent
support. If `M` has many disjoint bases, every continuous map `|M| → ℝ^d` maps some points of
pairwise disjoint independent sets to the same point. This is a theorem of I. Bárány, G. Kalai and
R. Meshulam, *A Tverberg type theorem for matroids*, arXiv:1607.01599.

* `TopComb.exists_disjoint_indep_images_meet`: **if `q` is a prime power and `M` has `q ^ 2`
  pairwise disjoint bases, every continuous map `|M| → ℝ^d` has `q` pairwise disjoint independent
  sets whose images have a common point.**
* `TopComb.topologicalTverbergNumber K d`: the largest number `t` such that every continuous map
  `|K| → ℝ^d` has `t` pairwise disjoint faces whose images have a common point.
  `TopComb.disjointBaseNumber M`: the largest number of pairwise disjoint bases of `M`.
* `TopComb.sqrt_disjointBaseNumber_div_two_le`, `TopComb.sqrt_disjointBaseNumber_div_four_le`:
  **the number `topologicalTverbergNumber` of the complex of `M` is at least `√b / 2`, in particular
  at least `√b / 4`, where `b` is the largest number of disjoint bases.**

With `q ^ 2` disjoint bases, the `q`-fold deleted join of the complex of `M` is
`((q - 1) * (d + 1) - 1)`-connected by `TopComb.isConnBelow_matroidDeletedJoin_of_disjoint_isBase`,
since `(q + 1) * (q - 1) * (d + 1) < q ^ 2 * (d + 1)`. The theorem follows with Volovikov's theorem
for the join test map. The bounds with square roots use Bertrand's postulate.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace AbstractSimplicialComplex

namespace TopComb

/-! ### Matroids on the vertices of a simplex -/

section Simplex

variable {q N d : ℕ}

/-- The full simplex on the pairs `⟨v, i⟩` is invariant under permutations of the copies `i`. -/
private theorem isSimplicialAction_top :
    (⊤ : AbstractSimplicialComplex (Σ _ : Fin (N + 1), Fin q)).IsSimplicialAction
      (Equiv.Perm (Fin q)) :=
  ⟨fun _ _ hσ => Finset.Nonempty.map hσ⟩

attribute [local instance] isSimplicialAction_top AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

/-- The deleted join of copies of one matroid is invariant under permutations of the copies. -/
private theorem isInvariant_matroidDeletedJoin (M : Matroid (Fin (N + 1))) :
    Sarkaria.IsInvariant (Equiv.Perm (Fin q))
      (matroidDeletedJoin (fun _ : Fin q => M) : Set (Finset (Σ _ : Fin (N + 1), Fin q))) := by
  refine ⟨fun π σ hσ => ⟨hσ.1.map, ?_, fun i => (hσ.2.2 (π⁻¹ i)).subset fun v hv => ?_⟩⟩
  · intro x hx y hy hxy
    obtain ⟨⟨v, i⟩, hx', rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨⟨w, j⟩, hy', rfl⟩ := mem_map.1 (mem_coe.1 hy)
    exact congrArg (π • ·) (hσ.2.1 hx' hy' hxy)
  · obtain ⟨⟨w, j⟩, h, h'⟩ := mem_map.1 hv
    cases h'
    simpa using h

/-- `exists_disjoint_indep_images_meet` for a matroid on the vertices of the simplex `Δ_N`. -/
private theorem exists_disjoint_indep_imagesMeet (hq : IsPrimePow q) (M : Matroid (Fin (N + 1)))
    (hr : M.eRank = d + 1) {B : Fin (q ^ 2) → Set (Fin (N + 1))} (hB : ∀ j, M.IsBase (B j))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Realization (matroidComplex M).faces)) :
    ∃ σ : Fin q → Finset (Fin (N + 1)), (∀ i, σ i ∈ matroidComplex M) ∧
      (Pairwise fun i j => Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  have hq2 := hq.two_le
  have := isInvariant_matroidDeletedJoin (q := q) M
  let K : Cx N := ⟨(matroidComplex M).faces, fun σ hσ => hσ.1, fun σ hσ τ hτ hne =>
    ((matroidComplex M).isRelLowerSet_faces hσ).2 hτ hne⟩
  let X := Sarkaria.polyhedron (Equiv.Perm (Fin q)) (⊤ : AbstractSimplicialComplex _)
    (matroidDeletedJoin fun _ : Fin q => M)
  have : ContinuousConstSMul (Equiv.Perm (Fin q)) X :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have hconn : IsConnBelow ((q - 1) * (d + 1)) X := by
    refine isConnBelow_matroidDeletedJoin_of_disjoint_isBase M (r := d + 1) (by simpa using hr) hB
      hdisj (m := q) (pow_two q).le ?_
    rw [← mul_assoc]
    refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.succ_pos d)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq.pos
    rw [Nat.add_sub_cancel]
    nlinarith
  let ι : X → Fin q → Fin (N + 1) → ℝ := fun x i v => x.1.1 ⟨v, i⟩
  have hsupp : ∀ x i, (supp (ι x i) : Set (Fin (N + 1))) = {v | ⟨v, i⟩ ∈ x.1.1.support} := by
    intro x i
    ext v
    simp [mem_supp, ι]
  have hιJ : ∀ x, ι x ∈ J q N := by
    refine fun x => ⟨fun i v => Realization.nonneg _ x.1 _, ?_, fun i j hij => ?_⟩
    · have h := Realization.sum_eq_one _ x.1
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
      rw [Finset.sum_comm]
      exact h
    · refine disjoint_left.2 fun v hvi hvj => hij ?_
      rw [← mem_coe, hsupp] at hvi hvj
      exact congrArg Sigma.snd (x.2.2.1 (mem_coe.2 hvi) (mem_coe.2 hvj) rfl)
  have hιK : ∀ x i, (supp (ι x i)).Nonempty → supp (ι x i) ∈ matroidComplex M := fun x i hi =>
    ⟨hi, by rw [hsupp]; exact x.2.2.2 i⟩
  obtain ⟨x, h1, h2, h3⟩ := exists_pairwise_disjoint_imagesMeet_of_isClosed (ι := ι) hq hconn
    (continuous_pi fun i => continuous_pi fun v => (continuous_apply _).comp
      ((continuous_realization_coe _).comp continuous_subtype_val)) hιJ
    (fun π x => funext fun i => funext fun v => SimplicialJoin.realization_smul_apply _ π x.1 _)
    K.isClosed_space (fun x i y hy => K.face_subset_space
      (hιK x i ((supp_nonempty_of_mem_Simplex hy.1).mono hy.2)) hy) hf
  exact ⟨_, fun i => hιK x i (h1 i), fun i j hij => h2 i j hij, h3⟩

end Simplex

/-! ### Matroids with `q ^ 2` disjoint bases -/

variable {α : Type*} [Fintype α] {d : ℕ}

/-- **A Tverberg type theorem for matroids** (I. Bárány, G. Kalai and R. Meshulam, a form of
Theorem 1 of arXiv:1607.01599). Let `q` be a prime power, for example a prime, and let `M` be a
matroid of rank `d + 1` with `q ^ 2` pairwise disjoint bases. For every continuous map `f` from the
space of the complex of `M` to `ℝ^d` there are `q` pairwise disjoint nonempty independent sets
`σ i` whose images have a common point: `y = f (x i)` for points `x i` with support in `σ i`. -/
theorem exists_disjoint_indep_images_meet {q : ℕ} (hq : IsPrimePow q) (M : Matroid α)
    (hr : M.eRank = d + 1) {B : Fin (q ^ 2) → Set α} (hB : ∀ j, M.IsBase (B j))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) {f : (α → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Realization (matroidComplex M).faces)) :
    ∃ σ : Fin q → Finset α, (∀ i, σ i ∈ matroidComplex M) ∧
      (Pairwise fun i j => Disjoint (σ i) (σ j)) ∧
      ∃ y, ∀ i, ∃ x ∈ Realization (matroidComplex M).faces, supp x ⊆ σ i ∧ f x = y := by
  classical
  have hα : 0 < Fintype.card α := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hne : B.Nonempty := by
      rw [← Set.encard_ne_zero, hB.encard_eq_eRank, hr]
      simp
    exact Fintype.card_pos_iff.2 ⟨hne.some⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hα.ne'
  let e : α ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN
  have hsupp : ∀ x : Fin (N + 1) → ℝ, supp (x ∘ e) = (supp x).map e.symm.toEmbedding := by
    intro x
    ext v
    simp [mem_supp]
  have hmem : ∀ σ : Finset (Fin (N + 1)),
      σ.map e.symm.toEmbedding ∈ matroidComplex M ↔ σ ∈ matroidComplex (M.mapEquiv e) := by
    intro σ
    rw [mem_matroidComplex, mem_matroidComplex, map_nonempty, Matroid.mapEquiv_indep_iff, coe_map]
    rfl
  have hspace : ∀ x ∈ Realization (matroidComplex (M.mapEquiv e)).faces,
      x ∘ e ∈ Realization (matroidComplex M).faces := fun x hx =>
    ⟨fun v => hx.1 _, (e.sum_comp x).trans hx.2.1, by
      rw [hsupp]
      exact (hmem _).2 hx.2.2⟩
  obtain ⟨σ, h1, h2, y, h3⟩ := exists_disjoint_indep_imagesMeet hq (M.mapEquiv e) (d := d)
    (B := fun j => e '' B j) (f := fun x => f (x ∘ e))
    (by rw [Matroid.mapEquiv_eq_map, Matroid.eRank_map, hr])
    (fun j => by rw [Matroid.mapEquiv_isBase_iff, e.symm_image_image]; exact hB j)
    (fun i j hij => (Set.disjoint_image_iff e.injective).2 (hdisj hij))
    (hf.comp (continuous_pi fun v => continuous_apply (e v)).continuousOn hspace)
  refine ⟨fun i => (σ i).map e.symm.toEmbedding, fun i => (hmem _).2 (h1 i),
    fun i j hij => (disjoint_map _).2 (h2 hij), y, fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := h3 i
  refine ⟨x ∘ e, hspace x ⟨hx.1.1, hx.1.2, ?_⟩, by rw [hsupp]; exact map_subset_map.2 hx.2, hxy⟩
  exact ((matroidComplex _).isRelLowerSet_faces (h1 i)).2 hx.2 (supp_nonempty_of_mem_Simplex hx.1)

/-! ### The bound for the topological Tverberg number -/

/-- Every continuous map from the space of the complex `K` on a finite set to `ℝ^d` has `t` pairwise
disjoint faces whose images have a common point. -/
def HasTopologicalTverbergProperty (K : PreAbstractSimplicialComplex α) (d t : ℕ) : Prop :=
  ∀ f : (α → ℝ) → Fin d → ℝ, ContinuousOn f (Realization K.faces) →
    ∃ σ : Fin t → Finset α, (∀ i, σ i ∈ K) ∧ (Pairwise fun i j => Disjoint (σ i) (σ j)) ∧
      ∃ y, ∀ i, ∃ x ∈ Realization K.faces, supp x ⊆ σ i ∧ f x = y

/-- **The topological Tverberg number** `TT(K, d)` of a complex `K` on a finite set, as in
arXiv:1607.01599: the largest `t` such that every continuous map from the space of `K` to `ℝ^d` has
`t` pairwise disjoint faces whose images have a common point. -/
def topologicalTverbergNumber (K : PreAbstractSimplicialComplex α) (d : ℕ) : ℕ :=
  sSup {t | HasTopologicalTverbergProperty K d t}

/-- A family of pairwise disjoint nonempty subsets of a finite set has at most as many members as
the set has elements. -/
private theorem le_card_of_pairwise_disjoint {t : ℕ} {S : Fin t → Set α}
    (hne : ∀ i, (S i).Nonempty) (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    t ≤ Fintype.card α := by
  choose a ha using hne
  have h := Fintype.card_le_of_injective a fun i j hij => by
    by_contra h
    exact Set.disjoint_left.1 (hS h) (ha i) (hij ▸ ha j)
  rwa [Fintype.card_fin] at h

theorem bddAbove_hasTopologicalTverbergProperty (K : PreAbstractSimplicialComplex α) (d : ℕ) :
    BddAbove {t | HasTopologicalTverbergProperty K d t} := by
  refine ⟨Fintype.card α, fun t ht => ?_⟩
  obtain ⟨σ, h1, h2, -⟩ := ht (fun _ => 0) continuousOn_const
  exact le_card_of_pairwise_disjoint (S := fun i => (σ i : Set α))
    (fun i => coe_nonempty.2 (K.isRelLowerSet_faces (h1 i)).1)
    fun i j hij => disjoint_coe.2 (h2 hij)

/-- The maximum in the definition of the topological Tverberg number is attained. -/
theorem hasTopologicalTverbergProperty_topologicalTverbergNumber
    (K : PreAbstractSimplicialComplex α) (d : ℕ) :
    HasTopologicalTverbergProperty K d (topologicalTverbergNumber K d) :=
  Nat.sSup_mem ⟨0, fun _ _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, 0,
    fun i => i.elim0⟩⟩ (bddAbove_hasTopologicalTverbergProperty K d)

theorem HasTopologicalTverbergProperty.le_topologicalTverbergNumber
    {K : PreAbstractSimplicialComplex α} {t : ℕ} (h : HasTopologicalTverbergProperty K d t) :
    t ≤ topologicalTverbergNumber K d :=
  le_csSup (bddAbove_hasTopologicalTverbergProperty K d) h

/-- **The largest number `b(M)` of pairwise disjoint bases** of a matroid `M` of positive rank on a
finite set. (For a matroid of rank `0` the empty set is a base and may be repeated; the value of the
definition is then `0`.) -/
def disjointBaseNumber {α : Type*} (M : Matroid α) : ℕ :=
  sSup {b | ∃ B : Fin b → Set α, (∀ j, M.IsBase (B j)) ∧ Pairwise fun i j => Disjoint (B i) (B j)}

/-- The maximum in the definition of `disjointBaseNumber` is attained. -/
theorem exists_disjoint_isBase_disjointBaseNumber (M : Matroid α) (hr : M.eRank = d + 1) :
    ∃ B : Fin (disjointBaseNumber M) → Set α, (∀ j, M.IsBase (B j)) ∧
      Pairwise fun i j => Disjoint (B i) (B j) := by
  refine Nat.sSup_mem (s := {b | ∃ B : Fin b → Set α, (∀ j, M.IsBase (B j)) ∧
    Pairwise fun i j => Disjoint (B i) (B j)})
    ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩ ⟨Fintype.card α, ?_⟩
  rintro b ⟨B, hB, hdisj⟩
  refine le_card_of_pairwise_disjoint (fun j => ?_) hdisj
  rw [← Set.encard_ne_zero, (hB j).encard_eq_eRank, hr]
  simp

/-- One face is enough for `t = 1`. -/
private theorem hasTopologicalTverbergProperty_one (M : Matroid α) (hr : M.eRank = d + 1) :
    HasTopologicalTverbergProperty (matroidComplex M) d 1 := by
  classical
  intro f _
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ matroidComplex M := by
    by_contra! h
    have h0 := matroidComplex_eq_bot_iff.1 (eq_bot_iff.2 fun σ hσ => (h σ hσ).elim)
    rw [hr] at h0
    simp at h0
  obtain ⟨v, hv⟩ := hσ.1
  have hv' : {v} ∈ matroidComplex M := ((matroidComplex M).isRelLowerSet_faces hσ).2
    (singleton_subset_iff.2 hv) (singleton_nonempty v)
  have hs : supp (Pi.single v (1 : ℝ)) = {v} := by
    ext w
    simp [mem_supp, Pi.single_apply]
  refine ⟨fun _ => {v}, fun _ => hv', fun i j hij => (hij (Subsingleton.elim i j)).elim,
    f (Pi.single v 1), fun _ => ⟨Pi.single v 1, ⟨fun w => ?_, by simp, ?_⟩, hs.subset, rfl⟩⟩
  · rw [Pi.single_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  · exact hs.symm ▸ hv'

/-- For every `b` there is `t`, either `1` or a prime with `t ^ 2 ≤ b`, such that `b ≤ (2 t)²`. -/
private theorem exists_eq_one_or_prime (b : ℕ) :
    ∃ t, (t = 1 ∨ t.Prime ∧ t ^ 2 ≤ b) ∧ b ≤ (2 * t) ^ 2 := by
  by_cases hb : b < 4
  · exact ⟨1, .inl rfl, by omega⟩
  have hs : 2 ≤ b.sqrt := Nat.le_sqrt.2 (by omega)
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (b.sqrt / 2) (by omega)
  refine ⟨p, .inr ⟨hp, Nat.le_sqrt'.1 (by omega)⟩, ?_⟩
  exact (Nat.lt_succ_sqrt' b).le.trans (Nat.pow_le_pow_left (by omega) 2)

/-- **A Tverberg type theorem for matroids**, for a family of disjoint bases: if `M` has rank
`d + 1` and `b` pairwise disjoint bases, there is `t ≥ √b / 2` such that every continuous map from
the space of the complex of `M` to `ℝ^d` has `t` pairwise disjoint independent sets whose images
have a common point. Theorem 1 of arXiv:1607.01599 states this for `t ≥ √b / 4`. -/
theorem exists_sqrt_div_two_le_and_hasTopologicalTverbergProperty (M : Matroid α)
    (hr : M.eRank = d + 1) {b : ℕ} {B : Fin b → Set α} (hB : ∀ j, M.IsBase (B j))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ t : ℕ, √(b : ℝ) / 2 ≤ t ∧ HasTopologicalTverbergProperty (matroidComplex M) d t := by
  obtain ⟨t, ht, hbt⟩ := exists_eq_one_or_prime b
  refine ⟨t, ?_, ?_⟩
  · rw [div_le_iff₀ two_pos]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_comm]
    exact_mod_cast hbt
  · rcases ht with rfl | ⟨hp, hpb⟩
    · exact hasTopologicalTverbergProperty_one M hr
    · intro f hf
      exact exists_disjoint_indep_images_meet hp.isPrimePow M hr (fun j => hB (Fin.castLE hpb j))
        (fun i j hij => hdisj ((Fin.castLE_injective hpb).ne hij)) hf

/-- **A Tverberg type theorem for matroids** with the constant `1 / 2`: for a matroid `M` of rank
`d + 1`, the topological Tverberg number of the complex of `M` for maps to `ℝ^d` is at least
`√b(M) / 2`. Theorem 1 of arXiv:1607.01599 has the constant `1 / 4`. -/
theorem sqrt_disjointBaseNumber_div_two_le (M : Matroid α) (hr : M.eRank = d + 1) :
    √(disjointBaseNumber M : ℝ) / 2 ≤ topologicalTverbergNumber (matroidComplex M) d := by
  obtain ⟨B, hB, hdisj⟩ := exists_disjoint_isBase_disjointBaseNumber M hr
  obtain ⟨t, h1, h2⟩ := exists_sqrt_div_two_le_and_hasTopologicalTverbergProperty M hr hB hdisj
  exact h1.trans (Nat.cast_le.2 h2.le_topologicalTverbergNumber)

/-- **Theorem 1 of arXiv:1607.01599** (I. Bárány, G. Kalai and R. Meshulam): for a matroid `M` of
rank `d + 1`, the topological Tverberg number of the complex of `M` for maps to `ℝ^d` is at least
`√b(M) / 4`, where `b(M)` is the largest number of pairwise disjoint bases. -/
theorem sqrt_disjointBaseNumber_div_four_le (M : Matroid α) (hr : M.eRank = d + 1) :
    √(disjointBaseNumber M : ℝ) / 4 ≤ topologicalTverbergNumber (matroidComplex M) d :=
  (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) two_pos (by norm_num)).trans
    (sqrt_disjointBaseNumber_div_two_le M hr)

end TopComb

end
