module

public import TopComb.VanKampen.Examples
public import TopComb.PLMfd.Realization
public import TopComb.Tverberg.VanKampenFlores
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

/-!
# Barycentric subdivisions that are not nerves of convex sets

A finite simplicial complex is *`d`-representable* if it is the nerve of a family of convex sets in
`ℝ^d`. A complex of dimension `d` is `(2d + 1)`-representable (G. Wegner). This file shows that the
number `2d + 1` cannot be replaced by a smaller one, by results of M. Tancer, *d-Representability of
simplicial complexes of fixed dimension*, arXiv:1107.1170:

* `TopComb.not_isRepresentable_barycentricSubdivision_skel`: the barycentric subdivision of the
  `d`-skeleton of the `(2d + 2)`-simplex is not `2d`-representable;
* `TopComb.not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero`: the barycentric
  subdivision of a complex whose van Kampen obstruction does not vanish is not `2d`-representable;
* `TopComb.exists_dim_eq_not_isRepresentable`: for every `d` there is a complex of dimension `d`
  that is not `2d`-representable.

Suppose that `sd K` is the nerve of convex sets `C_σ` in `ℝ^d`, `σ ∈ K`. There is a continuous map
`f : |K| → ℝ^d` that sends every point `x` to one of the sets `C_σ` with `σ ⊆ supp x`. Since `C_σ`
and `C_τ` are disjoint for disjoint faces `σ` and `τ`, the map `f` sends disjoint faces of `K` to
disjoint sets (`TopComb.IsRepresentable.exists_continuousOn_ne`). The map is given by an explicit
formula: the products of the coordinates `x_a`, `a ∈ σ`, and of the differences `max (x_a - x_b) 0`,
`a ∈ σ`, `b ∉ σ`, are positive exactly for the superlevel sets `σ` of `x`, which form a chain.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.SetLike

namespace TopComb

variable {V : Type*} {d : ℕ}

/-- A simplicial complex `K` is *`d`-representable* if it is the nerve of a family of convex sets
`C v` in `ℝ^d`, `v ∈ V`: a nonempty finite set of vertices is a face if and only if the
corresponding sets have a common point. (Different vertices may have the same set.) -/
def IsRepresentable (K : PreAbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∃ C : V → Set (Fin d → ℝ), (∀ v, Convex ℝ (C v)) ∧
    ∀ s : Finset V, s ∈ K ↔ s.Nonempty ∧ (⋂ v ∈ s, C v).Nonempty

/-- A simplex with all its faces is `d`-representable for every `d`. -/
theorem isRepresentable_of_forall_mem {K : PreAbstractSimplicialComplex V}
    (h : ∀ s : Finset V, s.Nonempty → s ∈ K) (d : ℕ) : IsRepresentable K d :=
  ⟨fun _ => Set.univ, fun _ => convex_univ, fun s =>
    ⟨fun hs => ⟨(K.isRelLowerSet_faces hs).1, 0, by simp⟩, fun hs => h s hs.1⟩⟩

/-! ### Weights of the superlevel sets -/

section LevelWeight

variable [Fintype V] [DecidableEq V]

/-- The product of the coordinates `x_a`, `a ∈ s`, and the numbers `max (x_a - x_b) 0` for `a ∈ s`,
`b ∉ s`. -/
def levelWeight (s : Finset V) (x : V → ℝ) : ℝ :=
  (∏ a ∈ s, x a) * ∏ a ∈ s, ∏ b ∈ sᶜ, max (x a - x b) 0

theorem continuous_levelWeight (s : Finset V) : Continuous (levelWeight s) := by
  unfold levelWeight
  fun_prop

variable {x : V → ℝ} {s t : Finset V}

theorem levelWeight_nonneg (hx : ∀ a, 0 ≤ x a) : 0 ≤ levelWeight s x :=
  mul_nonneg (prod_nonneg fun a _ => hx a)
    (prod_nonneg fun _ _ => prod_nonneg fun _ _ => le_max_right _ _)

/-- The weight of `s` is positive if and only if `s` is a superlevel set of positive values. -/
theorem levelWeight_pos_iff (hx : ∀ a, 0 ≤ x a) :
    0 < levelWeight s x ↔ (∀ a ∈ s, 0 < x a) ∧ ∀ a ∈ s, ∀ b ∉ s, x b < x a := by
  constructor
  · intro h
    have h1 := left_ne_zero_of_mul h.ne'
    have h2 := right_ne_zero_of_mul h.ne'
    simp only [prod_ne_zero_iff] at h1 h2
    refine ⟨fun a ha => (hx a).lt_of_ne' (h1 a ha), fun a ha b hb => ?_⟩
    by_contra! hle
    exact h2 a ha b (mem_compl.2 hb) (max_eq_right (sub_nonpos.2 hle))
  · rintro ⟨h1, h2⟩
    exact mul_pos (prod_pos h1) (prod_pos fun a ha => prod_pos fun b hb =>
      lt_max_of_lt_left (sub_pos.2 (h2 a ha b (mem_compl.1 hb))))

/-- The superlevel sets form a chain. -/
theorem subset_or_subset_of_levelWeight_pos (hx : ∀ a, 0 ≤ x a) (hs : 0 < levelWeight s x)
    (ht : 0 < levelWeight t x) : s ⊆ t ∨ t ⊆ s := by
  by_contra! h
  obtain ⟨a, has, hat⟩ := not_subset.1 h.1
  obtain ⟨b, hbt, hbs⟩ := not_subset.1 h.2
  exact lt_asymm (((levelWeight_pos_iff hx).1 hs).2 a has b hbs)
    (((levelWeight_pos_iff hx).1 ht).2 b hbt a hat)

/-- The set of the largest coordinates has positive weight. -/
theorem exists_levelWeight_pos (hx : ∀ a, 0 ≤ x a) {a : V} (ha : 0 < x a) :
    ∃ s : Finset V, s.Nonempty ∧ 0 < levelWeight s x := by
  obtain ⟨m, -, hm⟩ := exists_max_image univ x ⟨a, mem_univ a⟩
  refine ⟨({b | x b = x m} : Finset V), ⟨m, by simp⟩, (levelWeight_pos_iff hx).2 ⟨?_, ?_⟩⟩
  · intro b hb
    rw [(mem_filter.1 hb).2]
    exact ha.trans_le (hm a (mem_univ a))
  · intro b hb c hc
    rw [(mem_filter.1 hb).2]
    exact (hm c (mem_univ c)).lt_of_ne fun h => hc (mem_filter.2 ⟨mem_univ c, h⟩)

/-- **A map from the realization of the nerve**: for finitely many convex sets `C v`, on the set of
all nonnegative vectors `x ≠ 0` for which the sets `C v` with `x v ≠ 0` have a common point, there
is a continuous map that sends every `x` to a point of one of the sets `C v` with `x v > 0`. -/
theorem exists_continuousOn_mem_of_convex {C : V → Set (Fin d → ℝ)} (hC : ∀ v, Convex ℝ (C v)) :
    ∃ g : (V → ℝ) → Fin d → ℝ,
      ContinuousOn g {x | (∀ v, 0 ≤ x v) ∧ (supp x).Nonempty ∧ (⋂ v ∈ supp x, C v).Nonempty} ∧
      ∀ x, (∀ v, 0 ≤ x v) → (supp x).Nonempty → (⋂ v ∈ supp x, C v).Nonempty →
        ∃ v, 0 < x v ∧ g x ∈ C v := by
  classical
  have hp : ∀ s : Finset V, ∃ p : Fin d → ℝ, (⋂ v ∈ s, C v).Nonempty → p ∈ ⋂ v ∈ s, C v :=
    fun s => by
      by_cases h : (⋂ v ∈ s, C v).Nonempty
      · exact ⟨h.some, fun _ => h.some_mem⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  choose p hp using hp
  let T : Finset (Finset V) := univ.filter Finset.Nonempty
  have hsum : ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → (supp x).Nonempty →
      0 < ∑ s ∈ T, levelWeight s x := fun x hx ⟨a, ha⟩ => by
    have ha : 0 < x a := (hx a).lt_of_ne' (by simpa [supp] using ha)
    obtain ⟨s, hs, hpos⟩ := exists_levelWeight_pos hx ha
    exact sum_pos' (fun s _ => levelWeight_nonneg hx) ⟨s, by simpa [T] using hs, hpos⟩
  refine ⟨fun x => T.centerMass (fun s => levelWeight s x) p, ?_, fun x hx hne hC' => ?_⟩
  · refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun x hx =>
      (hsum x (And.left hx) (And.left (And.right hx))).ne') ?_
    · exact (continuous_finsetSum _ fun s _ => continuous_levelWeight s).continuousOn
    · exact (continuous_finsetSum _ fun s _ =>
        (continuous_levelWeight s).smul continuous_const).continuousOn
  · obtain ⟨a, ha⟩ := hne
    have ha : 0 < x a := (hx a).lt_of_ne' (by simpa [supp] using ha)
    obtain ⟨m, -, hm⟩ := exists_max_image univ x ⟨a, mem_univ a⟩
    refine ⟨m, ha.trans_le (hm a (mem_univ a)), ?_⟩
    change T.centerMass (fun s => levelWeight s x) p ∈ C m
    rw [← centerMass_filter_ne_zero]
    refine (hC m).centerMass_mem (fun s _ => levelWeight_nonneg hx) ?_ fun s hs => ?_
    · rw [sum_filter_ne_zero]
      exact hsum x hx ⟨a, by simpa [supp] using ha.ne'⟩
    · obtain ⟨hsT, hs0⟩ := mem_filter.1 hs
      obtain ⟨b, hb⟩ : s.Nonempty := (mem_filter.1 hsT).2
      obtain ⟨h1, h2⟩ := (levelWeight_pos_iff hx).1 ((levelWeight_nonneg hx).lt_of_ne' hs0)
      have hms : m ∈ s := by
        by_contra hms
        exact absurd (h2 b hb m hms) (not_lt.2 (hm b (mem_univ b)))
      have hsub : s ⊆ supp x := fun v hv => by simpa [supp] using (h1 v hv).ne'
      have := hp s (hC'.mono (Set.biInter_subset_biInter_left fun v hv => hsub hv))
      exact Set.mem_iInter₂.1 this m hms

/-- **The map to `ℝ^d`** (after Lemma 3.2 of M. Tancer, arXiv:1107.1170): if the barycentric
subdivision of a finite simplicial complex `K` is `d`-representable, there is a continuous map
`|K| → ℝ^d` that sends points with disjoint supports to different points. In other words, disjoint
faces of `K` have disjoint images. -/
theorem IsRepresentable.exists_continuousOn_ne {K : PreAbstractSimplicialComplex V}
    (h : IsRepresentable
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K).toPreAbstractSimplicialComplex
      d) :
    ∃ f : (V → ℝ) → Fin d → ℝ, ContinuousOn f (Realization K.faces) ∧
      ∀ x ∈ Realization K.faces, ∀ y ∈ Realization K.faces, Disjoint (supp x) (supp y) →
        f x ≠ f y := by
  classical
  obtain ⟨C, hC, hK⟩ := h
  have : Fintype (Face K) := Fintype.ofFinite _
  obtain ⟨g, hg, hgC⟩ := exists_continuousOn_mem_of_convex hC
  let φ : (V → ℝ) → Face K → ℝ := fun x σ => levelWeight σ.1 x
  have hφ : Continuous φ := continuous_pi fun σ => continuous_levelWeight σ.1
  have hsub : ∀ {x : V → ℝ} {s : Finset V}, (∀ v, 0 ≤ x v) → 0 < levelWeight s x →
      s ⊆ supp x := fun hx hs v hv => by
    simpa [supp] using (((levelWeight_pos_iff hx).1 hs).1 v hv).ne'
  have hφ0 : ∀ x ∈ Realization K.faces, ∀ σ, 0 ≤ φ x σ := fun x hx σ => levelWeight_nonneg hx.1
  have hφpos : ∀ x ∈ Realization K.faces, ∀ σ ∈ supp (φ x), 0 < φ x σ := fun x hx σ hσ =>
    (hφ0 x hx σ).lt_of_ne' (by simpa [supp] using hσ)
  have hne : ∀ x ∈ Realization K.faces, (supp (φ x)).Nonempty := by
    rintro x ⟨hx, hx1, hxK⟩
    obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hxK).1
    obtain ⟨s, hs, hpos⟩ := exists_levelWeight_pos hx
      ((hx a).lt_of_ne' (by simpa [supp] using ha))
    exact ⟨⟨s, (K.isRelLowerSet_faces hxK).2 (hsub hx hpos) hs⟩, by
      simpa [supp, φ] using hpos.ne'⟩
  have hint : ∀ x ∈ Realization K.faces, (⋂ σ ∈ supp (φ x), C σ).Nonempty := fun x hx =>
    ((hK _).1 (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
      ⟨hne x hx, fun σ hσ τ hτ => subset_or_subset_of_levelWeight_pos hx.1 (hφpos x hx σ hσ)
        (hφpos x hx τ hτ)⟩)).2
  refine ⟨g ∘ φ, hg.comp hφ.continuousOn fun x hx => ⟨hφ0 x hx, hne x hx, hint x hx⟩, ?_⟩
  intro x hx y hy hd hxy
  obtain ⟨σ, hσ, hσC⟩ := hgC (φ x) (hφ0 x hx) (hne x hx) (hint x hx)
  obtain ⟨τ, hτ, hτC⟩ := hgC (φ y) (hφ0 y hy) (hne y hy) (hint y hy)
  have hxy : g (φ x) = g (φ y) := hxy
  have hpair := (hK {σ, τ}).2 ⟨insert_nonempty _ _, g (φ x), by
    simp only [mem_insert, mem_singleton, Set.iInter_iInter_eq_or_left, Set.iInter_iInter_eq_left]
    exact ⟨hσC, hxy ▸ hτC⟩⟩
  have hdστ : Disjoint σ.1 τ.1 := disjoint_of_subset_left (hsub hx.1 hσ)
    (disjoint_of_subset_right (hsub hy.1 hτ) hd)
  rcases TauCeti.PreAbstractSimplicialComplex.pair_mem_barycentricSubdivision_iff σ τ |>.1 hpair
    with h | h
  · obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces σ.2).1
    exact disjoint_left.1 hdστ ha (h ha)
  · obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces τ.2).1
    exact disjoint_left.1 hdστ (h ha) ha

end LevelWeight

/-! ### Complexes that are not representable -/

variable {N : ℕ}

/-- The barycentric subdivision of a complex `K` with vertices `0, …, N`. -/
abbrev Cx.barycentricSubdivision (K : Cx N) : PreAbstractSimplicialComplex (Face K.toPre) :=
  (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPre).toPreAbstractSimplicialComplex

/-- If the barycentric subdivision of `K` is `d`-representable, there is a continuous map
`|K| → ℝ^d` that sends disjoint faces to disjoint sets. -/
theorem Cx.exists_disjoint_images_of_isRepresentable {K : Cx N}
    (h : IsRepresentable K.barycentricSubdivision d) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space ∧
      ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → Disjoint (f '' face σ) (f '' face τ) := by
  obtain ⟨f, hf, hne⟩ := h.exists_continuousOn_ne
  refine ⟨f, hf, fun σ hσ τ hτ hd => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact hne x (K.face_subset_space hσ hx) y (K.face_subset_space hτ hy)
    (disjoint_of_subset_left hx.2 (disjoint_of_subset_right hy.2 hd)) hxy.symm

/-- **The barycentric subdivision of a complex with nonzero van Kampen obstruction is not
`2d`-representable**: Theorem 1.1, second part, of M. Tancer, *d-Representability of simplicial
complexes of fixed dimension*, arXiv:1107.1170. The complex `L` has dimension at most `d` in the
paper. The printed statement has "vanishing" for "nonvanishing" and "`d`-representable" for
"`2d`-representable"; the abstract and the proof have the form given here. -/
theorem not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero (hd : 1 ≤ d)
    {L : Cx N} (hL : VanKampen.vanKampenClass L d ≠ 0) :
    ¬ IsRepresentable L.barycentricSubdivision (2 * d) := fun h => by
  obtain ⟨f, hf, hf'⟩ := Cx.exists_disjoint_images_of_isRepresentable h
  exact hL (VanKampen.vanKampenClass_eq_zero_of_disjoint_images hd hf hf')

/-- **The barycentric subdivision of the `d`-skeleton of the `(2d + 2)`-simplex is not
`2d`-representable**: Theorem 1.1, first part, of M. Tancer, *d-Representability of simplicial
complexes of fixed dimension*, arXiv:1107.1170. The proof uses the van Kampen–Flores theorem. -/
theorem not_isRepresentable_barycentricSubdivision_skel (d : ℕ) :
    ¬ IsRepresentable ((Cx.full (2 * d + 2)).skel d).barycentricSubdivision (2 * d) := fun h => by
  obtain ⟨f, hf, hf'⟩ := Cx.exists_disjoint_images_of_isRepresentable h
  obtain ⟨F, hF, hFf⟩ := exists_continuous_extension (Cx.isClosed_space _) hf
  have hvkf : TopPrescribableAt 2 (2 * d) (2 * d + 2) fun _ => d := by
    simpa using van_kampen_flores_general (r := 2) (d := 2 * d) (k := d)
      Nat.prime_two.isPrimePow (by simp)
  obtain ⟨σ, ⟨hσ, hσd⟩, y, hy⟩ := hvkf F hF.continuousOn
  have hσK : ∀ i, σ i ∈ ((Cx.full (2 * d + 2)).skel d).faces := fun i => ⟨(hσ i).1, (hσ i).2⟩
  have hyf : ∀ i, y ∈ f '' face (σ i) := fun i => by
    obtain ⟨x, hx, rfl⟩ := hy i
    exact ⟨x, hx, (hFf (Cx.face_subset_space _ (hσK i) hx)).symm⟩
  exact Set.disjoint_left.1 (hf' _ (hσK 0) _ (hσK 1) (hσd 0 1 (by decide))) (hyf 0) (hyf 1)

/-- **Wegner's bound is best possible** (M. Tancer, arXiv:1107.1170): for every `d` there is a
finite simplicial complex of dimension `d` that is not `2d`-representable. -/
theorem exists_dim_eq_not_isRepresentable (d : ℕ) :
    ∃ (V : Type) (_ : Finite V) (K : PreAbstractSimplicialComplex V),
      (∀ s ∈ K, #s ≤ d + 1) ∧ (∃ s ∈ K, #s = d + 1) ∧ ¬ IsRepresentable K (2 * d) := by
  classical
  refine ⟨_, inferInstance, ((Cx.full (2 * d + 2)).skel d).barycentricSubdivision, fun s hs => ?_,
    ?_, not_isRepresentable_barycentricSubdivision_skel d⟩
  · exact TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (fun σ hσ => And.right hσ) hs
  · -- the chain of the faces `{0, …, i}`, `i ≤ d`
    let e : Fin (d + 1) → Fin (2 * d + 2 + 1) := Fin.castLE (by omega)
    let c : Fin (d + 1) → Face ((Cx.full (2 * d + 2)).skel d).toPre := fun i =>
      ⟨Iic (e i), ⟨⟨e i, mem_Iic.2 le_rfl⟩, by
        rw [Fin.card_Iic]
        exact Nat.succ_le_succ (Nat.le_of_lt_succ i.2)⟩⟩
    have hc : Function.Injective c := fun i j hij => by
      have h : Iic (e i) = Iic (e j) := congrArg Subtype.val hij
      exact Fin.castLE_injective _
        (le_antisymm (Iic_subset_Iic.1 h.subset) (Iic_subset_Iic.1 h.symm.subset))
    refine ⟨univ.image c, ?_, by rw [card_image_of_injective _ hc, card_univ, Fintype.card_fin]⟩
    refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
      ⟨univ_nonempty.image c, fun σ hσ τ hτ => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hσ
    obtain ⟨j, -, rfl⟩ := mem_image.1 hτ
    exact (le_total i j).imp (fun h => Iic_subset_Iic.2 h) fun h => Iic_subset_Iic.2 h

/-- **Wegner's suggestion for `d ≥ 3`** (M. Tancer, arXiv:1107.1170, with the theorem of van Kampen,
Shapiro and Wu): if a complex `L` of dimension at most `d`, `d ≥ 3`, does not embed in `ℝ^{2d}`, its
barycentric subdivision is not `2d`-representable. -/
theorem not_isRepresentable_barycentricSubdivision_of_not_embeds (hd : 3 ≤ d) {L : Cx N}
    (hL : ∀ τ ∈ L.faces, #τ ≤ d + 1)
    (h : ¬ ∃ f : L.space → EuclideanSpace ℝ (Fin (2 * d)), Topology.IsEmbedding f) :
    ¬ IsRepresentable L.barycentricSubdivision (2 * d) :=
  not_isRepresentable_barycentricSubdivision_of_vanKampenClass_ne_zero (by omega) fun h0 =>
    h (((VanKampen.vanKampen_shapiro_wu hd hL).out 1 3).1 h0)

end TopComb

end
