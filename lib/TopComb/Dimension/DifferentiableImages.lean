module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Sets covered by differentiable images of lower-dimensional sets

A subset `S` of a normed space is a **countable differentiable image of dimension `d`**,
`TopComb.IsDiffImage d S`, if it is covered by the images of countably many differentiable maps,
each defined on some subset of `ℝᵈ`. No regularity of the subsets is required. The notion replaces
"image of a `d`-dimensional manifold under a smooth map" in general position arguments, because it
passes to subsets, countable unions, products and images under maps which are differentiable on the
set.

* `TopComb.IsDiffImage.prod`: dimensions add in products;
* `TopComb.IsDiffImage.image`: images under maps which are differentiable on the set;
* `TopComb.IsDiffImage.image_manifold_prod`: if `M` is a Lindelöf manifold of dimension `m` and
  `Φ` is differentiable on `M × S`, then `Φ(M × S)` has dimension `m + d`;
* `TopComb.isDiffImage_range`: images of `m`-dimensional manifolds under differentiable maps;
* `TopComb.IsDiffImage.dimH_le`, `TopComb.IsDiffImage.dense_compl`: the Hausdorff dimension is at
  most `d`, and the complement is dense if `d` is less than the dimension of the space, a weak form
  of Sard's theorem.
-/

@[expose] public section

noncomputable section

open Set Module Topology
open scoped Manifold ContDiff

namespace TopComb

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {d e : ℕ} {S T : Set F}

/-- `S` is covered by the images of countably many differentiable maps, each defined on a subset
of `ℝᵈ`. -/
def IsDiffImage (d : ℕ) (S : Set F) : Prop :=
  ∃ (s : ℕ → Set (EuclideanSpace ℝ (Fin d))) (f : ℕ → EuclideanSpace ℝ (Fin d) → F),
    (∀ i, DifferentiableOn ℝ (f i) (s i)) ∧ S ⊆ ⋃ i, f i '' s i

theorem IsDiffImage.mono (hT : IsDiffImage d T) (h : S ⊆ T) : IsDiffImage d S :=
  let ⟨s, f, hf, hS⟩ := hT
  ⟨s, f, hf, h.trans hS⟩

theorem isDiffImage_empty : IsDiffImage d (∅ : Set F) :=
  ⟨fun _ => ∅, fun _ _ => 0, fun _ => differentiableOn_empty, empty_subset _⟩

/-- The maps may be defined on subsets of a space of dimension at most `d`, and the index set may be
any countable set. -/
theorem IsDiffImage.of_countable [FiniteDimensional ℝ E] {ι : Type*} [Countable ι]
    (hd : finrank ℝ E ≤ d) (s : ι → Set E) (f : ι → E → F)
    (hf : ∀ i, DifferentiableOn ℝ (f i) (s i)) (hS : S ⊆ ⋃ i, f i '' s i) : IsDiffImage d S := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty] at hS
    exact isDiffImage_empty.mono hS
  obtain ⟨a, ha⟩ := exists_surjective_nat ι
  -- `E` is a linear quotient of `ℝᵈ`
  obtain ⟨j, hj⟩ := (finrank_le_iff_exists_linearMap
    (R := ℝ) (M := E) (M' := EuclideanSpace ℝ (Fin d))).1 (by simpa using hd)
  obtain ⟨L, hL⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hLj : ∀ x, L (j x) = x := fun x => LinearMap.congr_fun hL x
  refine ⟨fun n => L ⁻¹' s (a n), fun n => f (a n) ∘ L, fun n => ?_, fun x hx => ?_⟩
  · exact (hf (a n)).comp (LinearMap.toContinuousLinearMap L).differentiable.differentiableOn
      fun _ h => h
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (hS hx)
    obtain ⟨n, rfl⟩ := ha i
    exact mem_iUnion.2 ⟨n, j y, by simpa [hLj] using hy, by simp [hLj]⟩

theorem IsDiffImage.mono_dim (hS : IsDiffImage d S) (hde : d ≤ e) : IsDiffImage e S :=
  let ⟨s, f, hf, h⟩ := hS
  .of_countable (by simpa using hde) s f hf h

/-- Every subset of a space of dimension at most `d` is a differentiable image of dimension `d`. -/
theorem isDiffImage_of_finrank_le [FiniteDimensional ℝ F] (hd : finrank ℝ F ≤ d) (S : Set F) :
    IsDiffImage d S :=
  .of_countable (ι := Unit) hd (fun _ => S) (fun _ => id) (fun _ => differentiableOn_id)
    (subset_iUnion_of_subset () (by simp))

theorem isDiffImage_singleton (x : F) : IsDiffImage 0 ({x} : Set F) :=
  .of_countable (ι := Unit) (E := EuclideanSpace ℝ (Fin 0)) (by simp) (fun _ => univ)
    (fun _ _ => x) (fun _ => differentiableOn_const x) (by simp)

theorem isDiffImage_iUnion {ι : Type*} [Countable ι] {S : ι → Set F}
    (h : ∀ i, IsDiffImage d (S i)) : IsDiffImage d (⋃ i, S i) := by
  choose s f hf hS using h
  refine .of_countable (ι := ι × ℕ) (E := EuclideanSpace ℝ (Fin d)) (by simp)
    (fun p => s p.1 p.2) (fun p => f p.1 p.2) (fun p => hf _ _) (iUnion_subset fun i x hx => ?_)
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hS i hx)
  exact mem_iUnion.2 ⟨(i, n), hn⟩

theorem IsDiffImage.union (hS : IsDiffImage d S) (hT : IsDiffImage d T) :
    IsDiffImage d (S ∪ T) := by
  rw [union_eq_iUnion]
  exact isDiffImage_iUnion fun b => by cases b <;> assumption

/-- Images under maps which are differentiable on the set. -/
theorem IsDiffImage.image (hS : IsDiffImage d S) {Φ : F → F'} (hΦ : DifferentiableOn ℝ Φ S) :
    IsDiffImage d (Φ '' S) := by
  obtain ⟨s, f, hf, h⟩ := hS
  refine ⟨fun i => s i ∩ f i ⁻¹' S, fun i => Φ ∘ f i, fun i =>
    hΦ.comp ((hf i).mono inter_subset_left) fun x hx => hx.2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (h hx)
  exact mem_iUnion.2 ⟨i, y, ⟨hy, hx⟩, rfl⟩

/-- Dimensions add in products. -/
theorem IsDiffImage.prod {T : Set F'} (hS : IsDiffImage d S) (hT : IsDiffImage e T) :
    IsDiffImage (d + e) (S ×ˢ T) := by
  obtain ⟨s, f, hf, hS⟩ := hS
  obtain ⟨t, g, hg, hT⟩ := hT
  refine .of_countable (ι := ℕ × ℕ)
    (E := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) (by simp)
    (fun p => s p.1 ×ˢ t p.2) (fun p => Prod.map (f p.1) (g p.2)) (fun p => ?_) ?_
  · exact ((hf p.1).comp (s := s p.1 ×ˢ t p.2) differentiableOn_fst fun _ h => h.1).prodMk
      ((hg p.2).comp differentiableOn_snd fun _ h => h.2)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 (hS hx)
    obtain ⟨j, b, hb, rfl⟩ := mem_iUnion.1 (hT hy)
    exact mem_iUnion.2 ⟨(i, j), (a, b), ⟨ha, hb⟩, rfl⟩

/-! ### Dimension -/

/-- The Hausdorff dimension of a differentiable image of dimension `d` is at most `d`. -/
theorem IsDiffImage.dimH_le (hS : IsDiffImage d S) : dimH S ≤ d := by
  obtain ⟨s, f, hf, h⟩ := hS
  refine (dimH_mono h).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => (hf i).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

/-- A differentiable image of dimension less than `dim F` has dense complement. -/
theorem IsDiffImage.dense_compl (hS : IsDiffImage d S) (hd : d < finrank ℝ F) : Dense Sᶜ :=
  dense_compl_of_dimH_lt_finrank (hS.dimH_le.trans_lt (Nat.cast_lt.2 hd))

/-- A differentiable image of dimension less than `dim F` misses a point different from `0`. -/
theorem IsDiffImage.exists_notMem (hS : IsDiffImage d S) (hd : d < finrank ℝ F) :
    ∃ v ∉ S, v ≠ 0 := by
  have hF : 0 < finrank ℝ F := (Nat.zero_le d).trans_lt hd
  have : FiniteDimensional ℝ F := .of_finrank_pos hF
  have := finrank_pos_iff.1 hF
  obtain ⟨v, hv, h0⟩ := (hS.dense_compl hd).inter_open_nonempty {0}ᶜ isOpen_compl_singleton
    (exists_ne (0 : F))
  exact ⟨v, h0, hv⟩

/-! ### Manifolds -/

section Manifold

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]

/-- If `M` is a manifold of dimension `m`, `S` a differentiable image of dimension `d` and `Φ` a map
which is differentiable on `M × S`, then `Φ(M × S)` is a differentiable image of dimension
`m + d`. -/
theorem IsDiffImage.image_manifold_prod (hS : IsDiffImage d S) {Φ : M × F → F'}
    (hΦ : MDifferentiableOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F') Φ (univ ×ˢ S)) :
    IsDiffImage (finrank ℝ E + d) (Φ '' (univ ×ˢ S)) := by
  obtain ⟨C, hC, hCU⟩ := countable_cover_nhds fun x : M => (extChartAt_source_mem_nhds (I := I) x)
  have := hC.to_subtype
  have key (x : M) : IsDiffImage (finrank ℝ E + d)
      (Φ '' ((extChartAt I x).source ×ˢ S)) := by
    let Ψ : E × F → F' := fun p => Φ ((extChartAt I x).symm p.1, p.2)
    have hΨ : DifferentiableOn ℝ Ψ ((extChartAt I x).target ×ˢ S) := by
      have h1 : MDifferentiableOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F))
          (fun p : E × F => ((extChartAt I x).symm p.1, p.2)) ((extChartAt I x).target ×ˢ S) :=
        (((contMDiffOn_extChartAt_symm (n := 1) x).mdifferentiableOn one_ne_zero).comp
          (s := (extChartAt I x).target ×ˢ S) mdifferentiable_fst.mdifferentiableOn
            fun _ h => h.1).prodMk
          mdifferentiable_snd.mdifferentiableOn
      have h2 := hΦ.comp h1 fun p hp => ⟨mem_univ _, hp.2⟩
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
      exact mdifferentiableOn_iff_differentiableOn.1 h2
    refine (((isDiffImage_of_finrank_le le_rfl _).prod hS).image hΨ).mono ?_
    rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
    exact ⟨(extChartAt I x y, z), ⟨(extChartAt I x).map_source hy, hz⟩, by
      simp only [Ψ, (extChartAt I x).left_inv hy]⟩
  refine (isDiffImage_iUnion fun x : C => key x).mono ?_
  rintro _ ⟨⟨y, z⟩, ⟨-, hz⟩, rfl⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hCU ▸ mem_univ y)
  exact mem_iUnion.2 ⟨⟨x, hx⟩, (y, z), ⟨hy, hz⟩, rfl⟩

/-- The image of a Lindelöf manifold of dimension `m` under a differentiable map is a differentiable
image of dimension `m`. -/
theorem isDiffImage_range {f : M → F} (hf : MDifferentiable I 𝓘(ℝ, F) f) :
    IsDiffImage (finrank ℝ E) (range f) := by
  have h := (isDiffImage_singleton (0 : ℝ)).image_manifold_prod (I := I) (M := M)
    (Φ := fun p => f p.1) (hf.comp mdifferentiable_fst).mdifferentiableOn
  refine h.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩

end Manifold

end TopComb
