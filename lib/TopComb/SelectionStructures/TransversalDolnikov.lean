module

public import TopComb.SelectionStructures.Transversal
public import TopComb.SelectionStructures.Matroid
public import Mathlib.Analysis.Convex.Caratheodory

/-!
# Dolnikov's transversal theorem and selection structures

Let `E` be a real inner product space of dimension `d` and let `0 ≤ r ≤ k < d`.

* `modelsDependencies_of_partition`: let the finite set `W` be divided into `r + 1` parts and let
  `K` be a complex on `W`. If the sets `F w`, `w ∈ I`, have a common point for every face `I` of `K`
  in one of the parts with at most `m · dim 𝕜 + 1` elements, then the map that is constant on the
  parts, with affinely independent values, models the `(m, K, 𝕜)`-dependencies. This is proved for
  `𝕜 = ℝ` and `𝕜 = ℂ`.
* `IsSelectionStructure.exists_transversal_of_partition`: if `(K, L)` is a selection structure on
  `W` that is `(d - k) (r + 1)`-admissible and the sets `F w`, `w ∈ I`, have a common point for all
  faces `I` as above with at most `d - k + 1` elements, then there are a set `W'` with `W \ W' ∉ L`
  and an affine subspace of dimension `k` that meets all sets `F w`, `w ∈ W'`.
* `exists_transversal_of_modelsDependencies` and `exists_transversal_of_forall_inter_nonempty`: the
  corresponding statements for one family, where the subspace meets all sets. The second one is
  Dolnikov's theorem: let finitely many compact convex sets in `E` be divided into at most `k + 1`
  classes such that any `d - k + 1` or fewer sets of the same class have a common point; then
  an affine subspace of dimension `k` meets all sets.

The statements for selection structures are Theorems 18 and 7 of P. Soberón, *KKM theorems and
discrete geometry beyond matroids*, arXiv:2606.16832, over the real numbers. The statements for one
family follow with the selection structure of the sets with at most one element of each of `N + 1`
colors, `N = (d - k) (r + 1)`, where every color class is a copy of the family: a set `W'` whose
complement misses a color contains a copy of the family.
-/

@[expose] public section

open Module Set

namespace TopComb.SelectionStructures

section Partition

variable {W : Type*} {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] {r : ℕ}

/-- **Constant maps on the parts of a partition model dependencies** (from the proof of Theorem 18
of arXiv:2606.16832). Let `c` divide `W` into `r + 1` parts and let the sets `F w`, `w ∈ I`, have a
common point for every face `I` of `K` in one of the parts with at most `m · dim 𝕜 + 1` elements. If
the points `p i ∈ 𝕜ʳ` are affinely independent, then `w ↦ p (c w)` models the
`(m, K, 𝕜)`-dependencies of the nonempty sets `F w`. -/
theorem modelsDependencies_of_partition {m : ℕ} {K : PreAbstractSimplicialComplex W}
    {F : W → Set E} (hF : ∀ w, (F w).Nonempty) (c : W → Fin (r + 1))
    (hint : ∀ I ∈ K, (∃ i, ∀ w ∈ I, c w = i) → I.card ≤ m * finrank ℝ 𝕜 + 1 →
      (⋂ w ∈ I, F w).Nonempty)
    {p : Fin (r + 1) → Fin r → 𝕜} (hp : AffineIndependent 𝕜 p) :
    ModelsDependencies 𝕜 m K F fun w => p (c w) := by
  classical
  intro B hB a hne h1 h2
  obtain ⟨j₀, w₀, hw₀, hne⟩ := hne
  -- the sums over the parts vanish
  have hpart : ∀ j i, ∑ w ∈ B with c w = i, a j w = 0 := by
    intro j i
    refine (affineIndependent_iff.1 hp) Finset.univ (fun i => ∑ w ∈ B with c w = i, a j w) ?_ ?_ i
      (Finset.mem_univ i)
    · rw [Finset.sum_fiberwise]
      exact h1 j
    · rw [← h2 j, ← Finset.sum_fiberwise B c]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun w hw => by rw [← (Finset.mem_filter.1 hw).2]
  -- the vectors of the coefficients of one part, and Carathéodory's theorem
  let A : W → Fin m → 𝕜 := fun w j => a j w
  let T : Finset W := B.filter fun w => c w = c w₀ ∧ A w ≠ 0
  have hT : ∑ w ∈ T, A w = 0 := by
    have h : ∑ w ∈ B with c w = c w₀, A w = 0 := by
      funext j
      rw [Finset.sum_apply]
      exact hpart j _
    rw [← h, ← Finset.sum_filter_ne_zero (s := B.filter fun w => c w = c w₀), Finset.filter_filter]
  have hw₀T : w₀ ∈ T := Finset.mem_filter.2 ⟨hw₀, rfl, fun h => hne (congrFun h j₀)⟩
  have h0 : (0 : Fin m → 𝕜) ∈ convexHull ℝ (A '' T) := by
    have hcard : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 ⟨w₀, hw₀T⟩
    have h := (convex_convexHull ℝ (A '' (T : Set W))).sum_mem (t := T)
      (w := fun _ => (T.card : ℝ)⁻¹) (z := A) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      fun w hw => subset_convexHull ℝ _ (mem_image_of_mem A hw)
    rwa [← Finset.smul_sum, hT, smul_zero] at h
  obtain ⟨κ, _, z, s, hz, hind, hs, hs1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hκ : Fintype.card κ ≤ m * finrank ℝ 𝕜 + 1 := by
    have h := hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    simpa [finrank_pi_fintype] using h
  choose g hgT hg using fun i => hz (mem_range_self i)
  have hginj : Function.Injective g := fun i j hij =>
    hind.injective (by rw [← hg i, ← hg j, hij])
  have : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs1
  have hgB : ∀ i, g i ∈ B := fun i => (Finset.mem_filter.1 (Finset.mem_coe.1 (hgT i))).1
  let J : Finset W := Finset.univ.image g
  have hJ : J ∈ K := (K.isRelLowerSet_faces hB.1).2
    (fun w hw => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hgB i) (Finset.univ_nonempty.image g)
  obtain ⟨q₀, hq₀⟩ := hint J hJ ⟨c w₀, fun w hw => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 (hgT i))).2.1⟩
    (Finset.card_image_le.trans hκ)
  rw [mem_iInter₂] at hq₀
  choose q' hq' using hF
  let l : W → ℝ := Function.extend g s 0
  have hlg : ∀ i, l (g i) = s i := fun i => hginj.extend_apply _ _ _
  have hl0 : ∀ w, w ∉ J → l w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
      hw (hi ▸ Finset.mem_image_of_mem g (Finset.mem_univ i))
  have hdep : ∀ j, ∑ w ∈ B, (l w : 𝕜) * a j w = 0 := by
    intro j
    have h : ∑ i, (l (g i) : 𝕜) * a j (g i) = 0 := by
      have h := congrFun hsum j
      rw [Finset.sum_apply, Pi.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, ← hg i, hlg, RCLike.real_smul_eq_coe_mul]
    rw [← h]
    refine (Finset.sum_of_injOn g hginj.injOn (fun i _ => hgB i) (fun w _ hw => ?_)
      fun _ _ => rfl).symm
    rw [hl0 w fun h => hw (by simpa [J] using h), RCLike.ofReal_zero, zero_mul]
  refine ⟨l, fun w => if w ∈ J then q₀ else q' w, fun w _ => ?_, fun w _ => ?_, ?_, hdep,
    fun j => ?_⟩
  · by_cases hw : w ∈ J
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      rw [hlg]
      exact (hs i).le
    · rw [hl0 w hw]
  · by_cases hw : w ∈ J
    · simpa [hw] using hq₀ w hw
    · simpa [hw] using hq' w
  · obtain ⟨i⟩ := ‹Nonempty κ›
    have hA : A (g i) ≠ 0 := (Finset.mem_filter.1 (Finset.mem_coe.1 (hgT i))).2.2
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hA
    refine ⟨j, g i, hgB i, mul_ne_zero ?_ hj⟩
    rw [hlg]
    exact RCLike.ofReal_ne_zero.2 (hs i).ne'
  · rw [← zero_smul 𝕜 q₀, ← hdep j, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ J
    · simp [hw]
    · simp [hl0 w hw]

/-- **Copies of a family.** If `φ` models the `m`-dependencies of the nonempty sets `F s`, `s ∈ S`,
on the full simplex on `S`, then for every map `f : W → S` and every complex `K` on `W` the map
`φ ∘ f` models the `(m, K, 𝕜)`-dependencies of the sets `F (f w)`, `w ∈ W`. -/
theorem ModelsDependencies.comp {S : Type*} [Fintype S] {m : ℕ} {F : S → Set E}
    (hF : ∀ s, (F s).Nonempty) {φ : S → Fin r → 𝕜} (h : ModelsDependencies 𝕜 m ⊤ F φ) (f : W → S)
    (K : PreAbstractSimplicialComplex W) :
    ModelsDependencies 𝕜 m K (fun w => F (f w)) fun w => φ (f w) := by
  classical
  intro B hB a hne h1 h2
  obtain ⟨j₀, w₀, hw₀, hne⟩ := hne
  let b : Fin m → S → 𝕜 := fun j s => ∑ w ∈ B with f w = s, a j w
  have hsum : ∀ (l : S → ℝ) (j : Fin m),
      ∑ w ∈ B, (l (f w) : 𝕜) * a j w = ∑ s, (l s : 𝕜) * b j s := by
    intro l j
    rw [← Finset.sum_fiberwise B f]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2]
  by_cases hb : ∃ j s, b j s ≠ 0
  · obtain ⟨j₁, s₁, hb⟩ := hb
    obtain ⟨l, q, hl, hq, ⟨j, s, -, hjs⟩, hl1, hl2⟩ := h Finset.univ
      ⟨⟨s₁, Finset.mem_univ _⟩, fun _ _ _ => Finset.subset_univ _⟩ b
      ⟨j₁, s₁, Finset.mem_univ _, hb⟩ (fun j =>
        (Finset.sum_fiberwise B f (a j)).trans (h1 j)) fun j => by
        rw [← h2 j, ← Finset.sum_fiberwise B f]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun w hw => by rw [← (Finset.mem_filter.1 hw).2]
    refine ⟨fun w => l (f w), fun w => q (f w), fun w _ => hl _ (Finset.mem_univ _),
      fun w _ => hq _ (Finset.mem_univ _), ?_, fun j => (hsum l j).trans (hl1 j), fun j => ?_⟩
    · obtain ⟨w, hw, hwa⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hjs)
      obtain ⟨hwB, rfl⟩ := Finset.mem_filter.1 hw
      exact ⟨j, w, hwB, mul_ne_zero (left_ne_zero_of_mul hjs) hwa⟩
    · rw [← hl2 j, ← Finset.sum_fiberwise B f]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun w hw => by rw [← (Finset.mem_filter.1 hw).2]
  · push Not at hb
    choose q hq using hF
    let l : S → ℝ := fun s => if s = f w₀ then 1 else 0
    have hla : ∀ j, ∑ w ∈ B, (l (f w) : 𝕜) * a j w = 0 := fun j => by
      rw [hsum l j]
      exact Finset.sum_eq_zero fun s _ => by rw [hb j s, mul_zero]
    refine ⟨fun w => l (f w), fun w => q (f w), fun w _ => ?_, fun w _ => hq _,
      ⟨j₀, w₀, hw₀, by simpa [l] using hne⟩, hla, fun j => ?_⟩
    · dsimp only [l]
      split_ifs
      exacts [zero_le_one, le_rfl]
    · rw [← zero_smul 𝕜 (q (f w₀)), ← hla j, Finset.sum_smul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : f w = f w₀
      · simp only [hw]
      · simp [l, hw]

end Partition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {r k : ℕ}

/-- **Dolnikov's transversal theorem for selection structures** (Theorems 7 and 18 of P. Soberón,
*KKM theorems and discrete geometry beyond matroids*, arXiv:2606.16832, over the real numbers). Let
`E` have dimension `d`, let `0 ≤ r ≤ k < d`, let `c` divide the finite set `W` into `r + 1` parts
and let `(K, L)` be a selection structure on `W` that is `N`-admissible for `N = (d - k) (r + 1)`.
Let `F w`, `w ∈ W`, be nonempty compact convex sets in `E` such that the sets `F w`, `w ∈ I`, have a
common point for every face `I` of `K` that is contained in one of the parts and has at most
`d - k + 1` elements. Then there are a set `W'` with `W \ W' ∉ L` and an affine subspace of
dimension `k` that meets all sets `F w` with `w ∈ W'`. -/
theorem IsSelectionStructure.exists_transversal_of_partition {W : Type*} [Fintype W] [DecidableEq W]
    {K : PreAbstractSimplicialComplex W} {L : Set (Finset W)} (hrk : r ≤ k) (hk : k < finrank ℝ E)
    (h : IsSelectionStructure ((finrank ℝ E - k) * (r + 1)) K L) (c : W → Fin (r + 1))
    {F : W → Set E} (hne : ∀ w, (F w).Nonempty) (hF : ∀ w, IsCompact (F w))
    (hconv : ∀ w, Convex ℝ (F w))
    (hint : ∀ i, ∀ I ∈ K, (∀ w ∈ I, c w = i) → I.card ≤ finrank ℝ E - k + 1 →
      (⋂ w ∈ I, F w).Nonempty) :
    ∃ W' : Finset W, W'ᶜ ∉ L ∧ ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction = k ∧
      ∀ w ∈ W', ((A : Set E) ∩ F w).Nonempty := by
  obtain ⟨p⟩ : Nonempty (AffineBasis (Fin (r + 1)) ℝ (Fin r → ℝ)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  refine h.exists_transversal hrk hk hF hconv (modelsDependencies_of_partition hne c
    (fun I hI ⟨i, hi⟩ hcard => hint i I hI hi (by simpa using hcard)) p.ind)

variable {S : Type*} [Finite S]

/-- **Affine transversals of a family of convex sets.** Let `E` have dimension `d`, let
`0 ≤ r ≤ k < d` and let `F s`, `s ∈ S`, be a finite family of nonempty compact convex sets in `E`.
If a map `φ : S → ℝʳ` models the `(d - k)`-dependencies of the family (on the full simplex on `S`),
then an affine subspace of dimension `k` meets all sets `F s`. This is a form for compact sets of
the sufficient condition of D. McGinnis and N. Sadovek, *A necessary and sufficient condition for
`k`-transversals*, Adv. Math. 490 (2026), who ask for the dependencies only of the subfamilies with
at most `(k + 1) (d - k) + 1` members; the condition here is on the whole family. It is deduced from
`IsSelectionStructure.exists_transversal`. -/
theorem exists_transversal_of_modelsDependencies (hrk : r ≤ k) (hk : k < finrank ℝ E)
    {F : S → Set E} (hne : ∀ s, (F s).Nonempty) (hF : ∀ s, IsCompact (F s))
    (hconv : ∀ s, Convex ℝ (F s)) {φ : S → Fin r → ℝ}
    (hφ : ModelsDependencies ℝ (finrank ℝ E - k) ⊤ F φ) :
    ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction = k ∧ ∀ s, ((A : Set E) ∩ F s).Nonempty := by
  classical
  have := Fintype.ofFinite S
  rcases isEmpty_or_nonempty S with hS | hS
  · obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk.le
    refine ⟨(Submodule.span ℝ (range f)).toAffineSubspace, ?_, isEmptyElim⟩
    rw [Submodule.toAffineSubspace_direction, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨W', hW', A, hA, hAW⟩ := (isSelectionStructure_rainbowComplex
    (d := (finrank ℝ E - k) * (r + 1)) (Prod.snd : S × Fin _ → _)
    Prod.snd_surjective).exists_transversal hrk hk (fun w => hF w.1) (fun w => hconv w.1)
    (hφ.comp hne Prod.fst _)
  refine ⟨A, hA, fun s => ?_⟩
  simp only [mem_ofPred_eq, not_forall, not_exists, not_and, Finset.mem_compl] at hW'
  obtain ⟨i, hi⟩ := hW'
  refine hAW (s, i) ?_
  by_contra hs
  exact hi (s, i) hs rfl

/-- **Dolnikov's transversal theorem** for affine subspaces of any dimension. Let `E` have dimension
`d`, let `0 ≤ r ≤ k < d`, and let a finite family of nonempty compact convex sets `F s`, `s ∈ S`, in
`E` be divided into `r + 1` classes. If every subfamily of one of the classes with at most
`d - k + 1` members has a common point, then an affine subspace of dimension `k` meets all sets
`F s`. The case of hyperplanes is the statement for `d` classes of pairwise intersecting sets. -/
theorem exists_transversal_of_forall_inter_nonempty (hrk : r ≤ k) (hk : k < finrank ℝ E)
    {F : S → Set E} (hne : ∀ s, (F s).Nonempty) (hF : ∀ s, IsCompact (F s))
    (hconv : ∀ s, Convex ℝ (F s)) (c : S → Fin (r + 1))
    (hint : ∀ i, ∀ I : Finset S, (∀ s ∈ I, c s = i) → I.card ≤ finrank ℝ E - k + 1 →
      (⋂ s ∈ I, F s).Nonempty) :
    ∃ A : AffineSubspace ℝ E, finrank ℝ A.direction = k ∧ ∀ s, ((A : Set E) ∩ F s).Nonempty := by
  obtain ⟨p⟩ : Nonempty (AffineBasis (Fin (r + 1)) ℝ (Fin r → ℝ)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  exact exists_transversal_of_modelsDependencies hrk hk hne hF hconv
    (modelsDependencies_of_partition hne c
      (fun I _ ⟨i, hi⟩ hcard => hint i I hi (by simpa using hcard)) p.ind)

end TopComb.SelectionStructures
