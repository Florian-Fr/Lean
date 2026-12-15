module

public import ColorfulBU.CyclicCovers
public import TopComb.Simplicial.FineSubdivision
public import TopComb.Simplicial.SphereFaces
public import TopComb.Covering.JoinSphereHomeomorph

@[expose] public section

/-!
# The colorful `ℤ/p` covering theorem

Theorem 6.6 of arXiv:2309.14539, and its case `p = 2` (Remark 6.7). The sphere is the
realization of a complex `K` with a simplicial `ℤ/p`-action that is free on `|K|`; its faces
have at most `(p − 1)d` vertices by invariance of domain
(`AbstractSimplicialComplex.card_le_of_injective_sphere`). A fine
equivariant subdivision `T` of `K` (lib `hasFineSubdivision`) is subdivided once more; a vertex
of the barycentric subdivision `T'` is a face `F` of `T`, labelled `(i, g)` with the barycenter
of `F` in `g • A_i^{(|F|)}`, equivariantly along orbit representatives. Theorem 6.1 for `T'`
gives a face carrying a whole orbit of labels, excluded by the empty intersections, or a facet
labelled `{(i, u) | u ≠ s i}`. The faces of a chain have distinct sizes, so the labels of that
facet index the `A_i^{(j)}` bijectively, and the barycenters lie in one small simplex of `T`.
Small simplices meet no family of closed sets with empty intersection
(`TopComb.FineSubdivision.exists_sep`). Remark 6.7 on the round sphere `Sᵈ` applies the case
`p = 2` to the boundary of the cross-polytope, whose realization is antipodally homeomorphic to
`Sᵈ` (`TopComb.JoinSphere.realizationHomeomorphSphere`).
-/

noncomputable section

open Finset TopComb TopComb.Examples AbstractSimplicialComplex TopComb.JoinSphere
open TopComb.FineSubdivision TauCeti TauCeti.SetLike
open scoped Pointwise Classical

namespace ColorfulBU

universe u

variable {p d : ℕ} [Fact p.Prime]

theorem card_facetLabels (s : Fin d → ZMod p) :
    Fintype.card {a : Fin d × ZMod p // a.2 ≠ s a.1} = (p - 1) * d := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun i u => u ≠ s i),
    Fintype.card_sigma]
  have : ∀ i : Fin d, Fintype.card {u : ZMod p // u ≠ s i} = p - 1 := fun i => by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  simp [this, mul_comm]

/-- Theorem 6.6 of arXiv:2309.14539 for a complex whose faces have at most `(p − 1)d` vertices;
`theorem_6_6` derives this bound from `|K| ≅ Sⁿ`. -/
private theorem theorem_6_6_of_card_le [NeZero d] {V : Type u} (K : AbstractSimplicialComplex V)
    [MulAction (Cyc p) V] [K.IsSimplicialAction (Cyc p)]
    (e : K.Realization ≃ₜ Sphere ((p - 1) * d - 1))
    (hfree : let _ := K.realizationMulAction (Cyc p); IsFreeAction (Cyc p) K.Realization)
    (hdim : ∀ σ ∈ K, σ.card ≤ (p - 1) * d)
    (A : Fin d → Fin ((p - 1) * d) → Set K.Realization) (hA : ∀ i j, IsClosed (A i j))
    (hcov : let _ := K.realizationMulAction (Cyc p);
      ∀ j x, ∃ (i : Fin d) (c : ZMod p), x ∈ Multiplicative.ofAdd c • A i j)
    (hempty : let _ := K.realizationMulAction (Cyc p);
      ∀ i (π : ZMod p → Fin ((p - 1) * d)), Function.Injective π →
        ⋂ t, Multiplicative.ofAdd t • A i (π t) = ∅)
    (s : Fin d → ZMod p) :
    let _ := K.realizationMulAction (Cyc p)
    ∃ π : {a : Fin d × ZMod p // a.2 ≠ s a.1} ≃ Fin ((p - 1) * d),
      (⋂ a, Multiplicative.ofAdd a.1.2 • A a.1.1 (π a)).Nonempty := by
  intro _
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hN : 0 < (p - 1) * d := Nat.mul_pos (by omega) hd
  have : CompactSpace K.Realization := e.symm.compactSpace
  have : Finite V := (compactSpace_realization_iff_finite K).mp inferInstance
  have := K.continuousConstSMul_realization (Cyc p)
  have hclsmul : ∀ (c : ZMod p) i j, IsClosed (Multiplicative.ofAdd c • A i j) := fun c i j =>
    (hA i j).smul _
  by_contra hno
  push Not at hno
  -- uniform scales for the two kinds of families with empty intersection
  obtain ⟨δ₁, hδ₁, hsep₁⟩ := exists_pos_forall_of_antitone (α := Fin d ×
      {π : ZMod p → Fin ((p - 1) * d) // Function.Injective π})
    (fun δ a => ∀ y : ZMod p → K.Realization,
      (∀ t, y t ∈ Multiplicative.ofAdd t • A a.1 (a.2.1 t)) →
        ¬ ∀ t t' v, |(y t).1 v - (y t').1 v| < δ)
    (fun a δ δ' hδ h y hy hs => h y hy fun t t' v => (hs t t' v).trans_le hδ)
    (fun a => exists_sep _ (fun t => hclsmul t _ _) (hempty a.1 a.2.1 a.2.2))
  have hτ : Nonempty {a : Fin d × ZMod p // a.2 ≠ s a.1} :=
    ⟨⟨(⟨0, hd⟩, s ⟨0, hd⟩ + 1), by simp⟩⟩
  obtain ⟨δ₂, hδ₂, hsep₂⟩ := exists_pos_forall_of_antitone
      (α := {a : Fin d × ZMod p // a.2 ≠ s a.1} ≃ Fin ((p - 1) * d))
    (fun δ π => ∀ y : {a : Fin d × ZMod p // a.2 ≠ s a.1} → K.Realization,
      (∀ a, y a ∈ Multiplicative.ofAdd a.1.2 • A a.1.1 (π a)) →
        ¬ ∀ a a' v, |(y a).1 v - (y a').1 v| < δ)
    (fun a δ δ' hδ h y hy hs => h y hy fun t t' v => (hs t t' v).trans_le hδ)
    (fun π => exists_sep _ (fun a => hclsmul _ _ _) (hno π))
  -- a fine equivariant subdivision
  obtain ⟨W, L, i₁, i₂, Λ, h, hΛ, heq, hD, hmesh⟩ :=
    hasFineSubdivision (G := Cyc p) (K := K) hN hdim (ε := min δ₁ δ₂ / 4)
      (by positivity)
  let _ := L.realizationMulAction (Cyc p)
  let _ := L.faceMulAction (Cyc p)
  have _ := IsSimplicialAction.barycentricSubdivision (K := L) (G := Cyc p)
  have hfreeL : IsFreeAction (Cyc p) L.Realization := hfree.of_map_smul heq
  have hfreeF : ∀ (g : Cyc p) (F : Face L), g • F = F → g = 1 := fun g F hgF =>
    IsSimplicialAction.eq_one_of_smul_face_eq_of_isFreeAction_realization hfreeL g F.2
      (by rw [← faceMulAction_smul_val]; exact congrArg Subtype.val hgF)
  -- barycenters of faces of `L`, as points of `|K|`
  let z : Face L → K.Realization := fun F =>
    h ⟨L.faceBarycenter F, faceBarycenter_mem_realization L F.2⟩
  have hz : ∀ (g : Cyc p) F, z (g • F) = g • z F := fun g F => by
    show h _ = g • h _
    rw [← heq]
    congr 1
    apply Subtype.ext
    rw [realizationMulAction_smul_val]
    exact L.faceBarycenter_smul g F
  have hsmall : ∀ (G' : Face L) (F F' : Face L), F.1 ⊆ G'.1 → F'.1 ⊆ G'.1 →
      ∀ v, |(z F).1 v - (z F').1 v| < min δ₁ δ₂ := by
    intro G' F F' hF hF' v
    simp only [z, hΛ]
    rw [faceBarycenter_apply_eq_bary, faceBarycenter_apply_eq_bary]
    have hr : ∀ a ∈ G'.1, ∀ b ∈ G'.1,
        ‖Λ (Finsupp.single a 1) v - Λ (Finsupp.single b 1) v‖ ≤ min δ₁ δ₂ / 4 :=
      fun a ha b hb => by
        rw [Real.norm_eq_abs]
        exact hmesh G'.1 G'.2 a ha b hb v
    have h1 := TopComb.Pseudomanifold.norm_bary_sub_bary_le hF
      (L.isRelLowerSet_faces.prop_of_mem F.2) hr le_rfl
    have h2 := TopComb.Pseudomanifold.norm_bary_sub_bary_le hF'
      (L.isRelLowerSet_faces.prop_of_mem F'.2) hr le_rfl
    rw [Real.norm_eq_abs] at h1 h2
    rw [abs_sub_comm] at h2
    have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have h3 : (1 - ((G'.1.card : ℕ) : ℝ)⁻¹) * (min δ₁ δ₂ / 4) ≤ min δ₁ δ₂ / 4 :=
      mul_le_of_le_one_left (by positivity) (by linarith [inv_nonneg.mpr (Nat.cast_nonneg
        (α := ℝ) G'.1.card)])
    linarith [abs_sub_le (TopComb.Pseudomanifold.bary (fun a => Λ (Finsupp.single a 1) v) F.1)
      (TopComb.Pseudomanifold.bary (fun a => Λ (Finsupp.single a 1) v) G'.1)
      (TopComb.Pseudomanifold.bary (fun a => Λ (Finsupp.single a 1) v) F'.1)]
  -- the index of a face: its size minus one
  have hcardF : ∀ F : Face L, F.1.card - 1 < (p - 1) * d := fun F => by
    have := (L.isRelLowerSet_faces.prop_of_mem F.2).card_pos
    have := hD F.1 F.2
    omega
  let jF : Face L → Fin ((p - 1) * d) := fun F => ⟨F.1.card - 1, hcardF F⟩
  have hjF : ∀ (g : Cyc p) F, jF (g • F) = jF F := fun g F => by
    simp only [jF, faceMulAction_smul_val, card_map]
  -- orbit representatives and equivariant labels
  let R : Face L → Face L := fun F =>
    (Quotient.mk (MulAction.orbitRel (Cyc p) (Face L)) F).out
  have hR : ∀ F, ∃ g : Cyc p, g • R F = F := fun F => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (Quotient.mk_out (s := MulAction.orbitRel (Cyc p) (Face L)) F)
    refine ⟨g⁻¹, ?_⟩
    show g⁻¹ • (Quotient.mk (MulAction.orbitRel (Cyc p) (Face L)) F).out = F
    rw [← hg, inv_smul_smul]
  have hRsmul : ∀ (c : Cyc p) F, R (c • F) = R F := fun c F => by
    simp only [R]
    congr 1
    exact Quotient.sound (MulAction.mem_orbit F c)
  let gF : Face L → Cyc p := fun F => (hR F).choose
  have hgF : ∀ F, gF F • R F = F := fun F => (hR F).choose_spec
  have huniq : ∀ (g g' : Cyc p) (F : Face L), g • F = g' • F → g = g' := fun g g' F hgg => by
    have := hfreeF (g'⁻¹ * g) F (by rw [mul_smul, hgg, inv_smul_smul])
    rw [inv_mul_eq_one] at this
    exact this.symm
  have hgFsmul : ∀ (c : Cyc p) F, gF (c • F) = c * gF F := fun c F =>
    huniq _ _ (R F) (by rw [← hRsmul c F, hgF, hRsmul c F, mul_smul, hgF])
  have hRR : ∀ F, R (R F) = R F := fun F => by rw [← hRsmul (gF F) (R F), hgF]
  have hjR : ∀ F, jF (R F) = jF F := fun F => by rw [← hjF (gF F) (R F), hgF]
  have hch : ∀ F, ∃ (i : Fin d) (c : ZMod p), z (R F) ∈ Multiplicative.ofAdd c • A i (jF F) :=
    fun F => by
      have := hcov (jF (R F)) (z (R F))
      rwa [hjR] at this
  let iF : Face L → Fin d := fun F => (hch F).choose
  let uF : Face L → ZMod p := fun F => (hch F).choose_spec.choose
  have huF : ∀ F, z (R F) ∈ Multiplicative.ofAdd (uF F) • A (iF F) (jF F) := fun F =>
    (hch F).choose_spec.choose_spec
  let ℓ : Face L → Fin d × ZMod p := fun F =>
    (iF (R F), Multiplicative.toAdd (gF F) + uF (R F))
  have hℓmem : ∀ F, z F ∈ Multiplicative.ofAdd (ℓ F).2 • A (ℓ F).1 (jF F) := fun F => by
    have h0 := huF (R F)
    rw [hRR] at h0
    have h1 := Set.smul_mem_smul_set (a := gF F) h0
    rw [← hz, hgF, smul_smul, hjR] at h1
    simpa [ℓ, ofAdd_add] using h1
  have hℓ : ∀ (c : ZMod p) F, ℓ (Multiplicative.ofAdd c • F) = ((ℓ F).1, c + (ℓ F).2) := by
    intro c F
    simp only [ℓ, hRsmul, hgFsmul, toAdd_mul, toAdd_ofAdd, add_assoc]
  -- Theorem 6.1 for the barycentric subdivision of `L`
  let e' := (L.barycentricSubdivisionRealizationHomeomorph.trans h).trans e
  have hchain_top : ∀ σ ∈ L.barycentricSubdivision, ∃ G' ∈ σ, ∀ F ∈ σ, F.1 ⊆ G'.1 := by
    intro σ hσ
    obtain ⟨G', hG', hmax⟩ := exists_max_image σ (fun F : Face L => F.1.card)
      ((L.barycentricSubdivision.isRelLowerSet_faces.prop_of_mem hσ))
    refine ⟨G', hG', fun F hF => ?_⟩
    rcases PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision hσ hF hG'
      with hs | hs
    · exact hs
    · exact (eq_of_subset_of_card_le hs (hmax F hF)) ▸ subset_refl _
  have hcard_inj : ∀ σ ∈ L.barycentricSubdivision, ∀ F ∈ σ, ∀ F' ∈ σ,
      jF F = jF F' → F = F' := by
    intro σ hσ F hF F' hF' hj
    have h1 := (L.isRelLowerSet_faces.prop_of_mem F.2).card_pos
    have h2 := (L.isRelLowerSet_faces.prop_of_mem F'.2).card_pos
    have hc : F.1.card = F'.1.card := by
      have := congrArg Fin.val hj
      simp only [jF] at this
      omega
    apply Subtype.ext
    rcases PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision hσ hF hF'
      with hs | hs
    · exact eq_of_subset_of_card_le hs hc.ge
    · exact (eq_of_subset_of_card_le hs hc.le).symm
  rcases theorem_6_1 L.barycentricSubdivision e' ℓ hℓ s with
    ⟨σ, hσ, hcardσ, j, himg⟩ | ⟨σ, hmax, himg⟩
  · -- a face carrying a whole orbit of labels
    have hex : ∀ t : ZMod p, ∃ F ∈ σ, ℓ F = (j, t) := fun t =>
      mem_image.mp (himg ▸ mem_image_of_mem _ (mem_univ t))
    choose Ft hFt hℓFt using hex
    have hπ : Function.Injective fun t => jF (Ft t) := fun t t' htt => by
      have := hcard_inj σ hσ _ (hFt t) _ (hFt t') htt
      have := congrArg Prod.snd ((hℓFt t).symm.trans ((congrArg ℓ this).trans (hℓFt t')))
      exact this
    obtain ⟨G', -, hG'⟩ := hchain_top σ hσ
    refine hsep₁ (j, ⟨_, hπ⟩) (fun t => z (Ft t)) (fun t => ?_) fun t t' v =>
      (hsmall G' _ _ (hG' _ (hFt t)) (hG' _ (hFt t')) v).trans_le (min_le_left _ _)
    have := hℓmem (Ft t)
    rwa [hℓFt t] at this
  · -- a facet labelled `{(i, u) | u ≠ s i}`
    have hσ := hmax.1
    have hex : ∀ a : {a : Fin d × ZMod p // a.2 ≠ s a.1}, ∃ F ∈ σ, ℓ F = a.1 := fun a =>
      mem_image.mp (himg ▸ mem_filter.mpr ⟨mem_univ _, a.2⟩)
    choose Fa hFa hℓFa using hex
    have hπ : Function.Injective fun a => jF (Fa a) := fun a a' haa => by
      have := hcard_inj σ hσ _ (hFa a) _ (hFa a') haa
      exact Subtype.ext ((hℓFa a).symm.trans ((congrArg ℓ this).trans (hℓFa a')))
    have hbij : Function.Bijective fun a => jF (Fa a) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hπ, by rw [card_facetLabels, Fintype.card_fin]⟩
    obtain ⟨G', -, hG'⟩ := hchain_top σ hσ
    refine hsep₂ (Equiv.ofBijective _ hbij) (fun a => z (Fa a)) (fun a => ?_) fun a a' v =>
      (hsmall G' _ _ (hG' _ (hFa a)) (hG' _ (hFa a')) v).trans_le (min_le_right _ _)
    have := hℓmem (Fa a)
    rw [hℓFa a] at this
    exact this

/-- **Theorem 6.6** of arXiv:2309.14539 (colorful `ℤ/p` covering theorem). Let `K` be a
complex with `|K| ≅ Sⁿ`, `n = (p − 1)d − 1`, and a simplicial `ℤ/p`-action free on `|K|`. Let
`A_i^{(j)} ⊆ |K|` (`i ∈ [d]`, `j ∈ [n + 1]`) be closed with `⋃_{i,c} c • A_i^{(j)} = |K|` for
every `j` and `⋂_t t • A_i^{(j_t)} = ∅` for every `i` and distinct `j_0, …, j_{p−1}`. Then for
every `s : [d] → ℤ/p` there is a bijection `π` from `{(i, u) | u ≠ s i}` to `[n + 1]` with
`⋂_{(i,u)} u • A_i^{(π(i,u))} ≠ ∅`. -/
theorem theorem_6_6 [NeZero d] {V : Type u} (K : AbstractSimplicialComplex V)
    [MulAction (Cyc p) V] [K.IsSimplicialAction (Cyc p)]
    (e : K.Realization ≃ₜ Sphere ((p - 1) * d - 1))
    (hfree : let _ := K.realizationMulAction (Cyc p); IsFreeAction (Cyc p) K.Realization)
    (A : Fin d → Fin ((p - 1) * d) → Set K.Realization) (hA : ∀ i j, IsClosed (A i j))
    (hcov : let _ := K.realizationMulAction (Cyc p);
      ∀ j x, ∃ (i : Fin d) (c : ZMod p), x ∈ Multiplicative.ofAdd c • A i j)
    (hempty : let _ := K.realizationMulAction (Cyc p);
      ∀ i (π : ZMod p → Fin ((p - 1) * d)), Function.Injective π →
        ⋂ t, Multiplicative.ofAdd t • A i (π t) = ∅)
    (s : Fin d → ZMod p) :
    let _ := K.realizationMulAction (Cyc p)
    ∃ π : {a : Fin d × ZMod p // a.2 ≠ s a.1} ≃ Fin ((p - 1) * d),
      (⋂ a, Multiplicative.ofAdd a.1.2 • A a.1.1 (π a)).Nonempty := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hN : 0 < (p - 1) * d := Nat.mul_pos (by omega) hd
  refine theorem_6_6_of_card_le K e hfree (fun σ hσ => ?_) A hA hcov hempty s
  have := AbstractSimplicialComplex.card_le_of_injective_sphere e.continuous e.injective hσ
  omega

/-- Remark 6.7 of arXiv:2309.14539 for a triangulated sphere: Theorem 6.6 for `p = 2`, in the
setting of Theorem 3.3. Let `K` be a complex with `|K| ≅ S^{d−1}` and a simplicial involution `τ`
free on `|K|`. Let `A_i^{(j)} ⊆ |K|` (`i, j ∈ [d]`) be closed with
`⋃_i (A_i^{(j)} ∪ τ A_i^{(j)}) = |K|` for every `j` and `A_i^{(j)} ∩ τ A_i^{(k)} = ∅` for `j ≠ k`.
Then for all signs `t : [d] → ℤ/2` there is a permutation `π` of `[d]` with
`⋂_i t_i • A_i^{(π i)} ≠ ∅`. -/
theorem remark_6_7_complex {d : ℕ} [NeZero d] {V : Type u} (K : AbstractSimplicialComplex V)
    [MulAction (Cyc 2) V] [K.IsSimplicialAction (Cyc 2)]
    (e : K.Realization ≃ₜ Sphere (d - 1))
    (hfree : let _ := K.realizationMulAction (Cyc 2); IsFreeAction (Cyc 2) K.Realization)
    (A : Fin d → Fin d → Set K.Realization) (hA : ∀ i j, IsClosed (A i j))
    (hcov : let _ := K.realizationMulAction (Cyc 2);
      ∀ j x, ∃ i, x ∈ A i j ∨ x ∈ Multiplicative.ofAdd (1 : ZMod 2) • A i j)
    (hdisj : let _ := K.realizationMulAction (Cyc 2);
      ∀ i j k, j ≠ k → Disjoint (A i j) (Multiplicative.ofAdd (1 : ZMod 2) • A i k))
    (t : Fin d → ZMod 2) :
    let _ := K.realizationMulAction (Cyc 2)
    ∃ π : Equiv.Perm (Fin d), (⋂ i, Multiplicative.ofAdd (t i) • A i (π i)).Nonempty := by
  intro _
  have hd : (2 - 1) * d = d := by omega
  have e' : K.Realization ≃ₜ Sphere ((2 - 1) * d - 1) := by rwa [hd]
  let c : Fin ((2 - 1) * d) ≃ Fin d := finCongr hd
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hne : ∀ u v : ZMod 2, u ≠ v + 1 → u = v := by decide
  have hne' : ∀ u : ZMod 2, u ≠ u + 1 := by decide
  have h66 := theorem_6_6 (p := 2) K e' hfree
    (fun i j => A i (c j)) (fun i j => hA i _)
    (fun j x => by
      obtain ⟨i, hx | hx⟩ := hcov (c j) x
      · exact ⟨i, 0, by rwa [ofAdd_zero, one_smul]⟩
      · exact ⟨i, 1, hx⟩)
    (fun i π hπ => by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      rw [Set.mem_iInter] at hy
      have h0 := hy 0
      rw [ofAdd_zero, one_smul] at h0
      have h01 : π 0 ≠ π 1 := fun h => zero_ne_one (hπ h)
      exact Set.disjoint_left.mp (hdisj i _ _ (c.injective.ne h01)) h0 (hy 1))
    (fun i => t i + 1)
  obtain ⟨π, x, hx⟩ := h66
  let E : Fin d ≃ {a : Fin d × ZMod 2 // a.2 ≠ t a.1 + 1} :=
    { toFun := fun i => ⟨(i, t i), hne' (t i)⟩
      invFun := fun a => a.1.1
      left_inv := fun i => rfl
      right_inv := fun a => Subtype.ext (Prod.ext rfl (hne _ _ a.2).symm) }
  refine ⟨(E.trans π).trans c, x, Set.mem_iInter.mpr fun i => ?_⟩
  exact Set.mem_iInter.mp hx (E i)

/-- **Remark 6.7** of arXiv:2309.14539: Theorem 6.6 for `p = 2` gives Theorem 3.3 on the round
sphere `Sᵈ`. Let `A_i^{(j)} ⊆ Sᵈ` (`i, j ∈ [d + 1]`) be closed with
`⋃_i (A_i^{(j)} ∪ −A_i^{(j)}) = Sᵈ` for every `j` and `A_i^{(j)} ∩ −A_i^{(k)} = ∅` for `j ≠ k`.
Then for all signs `t : [d + 1] → ℤ/2` there are a permutation `π` of `[d + 1]` and a point
`x ∈ Sᵈ` with `x ∈ A_i^{(π i)}` when `t i = 0` and `−x ∈ A_i^{(π i)}` when `t i = 1`. The
proof is `remark_6_7_complex` on the boundary of the cross-polytope. -/
theorem remark_6_7 {d : ℕ} (A : Fin (d + 1) → Fin (d + 1) → Set (Sphere d))
    (hA : ∀ i j, IsClosed (A i j))
    (hcov : ∀ j x, ∃ i, x ∈ A i j ∨ -x ∈ A i j)
    (hdisj : ∀ i j k, j ≠ k → Disjoint (A i j) ((fun x => -x) ⁻¹' A i k))
    (t : Fin (d + 1) → ZMod 2) :
    ∃ π : Equiv.Perm (Fin (d + 1)), ∃ x : Sphere d,
      ∀ i, (if t i = 0 then x else -x) ∈ A i (π i) := by
  let K := joinSphereCx 2 (d + 1) d
  let _ := K.realizationMulAction (Cyc 2)
  let h := realizationHomeomorphSphere d
  let g : Cyc 2 := Multiplicative.ofAdd 1
  have hginv : g⁻¹ = g := by decide
  have hg : ∀ x : K.Realization, h (g • x) = -h x := realizationHomeomorphSphere_smul
  have hmem : ∀ (x : K.Realization) (S : Set (Sphere d)),
      x ∈ g • (h ⁻¹' S) ↔ -h x ∈ S := fun x S => by
    rw [Set.mem_smul_set_iff_inv_smul_mem, hginv, Set.mem_preimage, hg]
  obtain ⟨π, x, hx⟩ := remark_6_7_complex (d := d + 1) K h joinSphereCx_isFreeAction
    (fun i j => h ⁻¹' A i j) (fun i j => (hA i j).preimage h.continuous)
    (fun j x => by
      obtain ⟨i, hi | hi⟩ := hcov j (h x)
      · exact ⟨i, Or.inl hi⟩
      · exact ⟨i, Or.inr ((hmem x _).mpr hi)⟩)
    (fun i j k hjk => Set.disjoint_left.mpr fun x hj hk =>
      Set.disjoint_left.mp (hdisj i j k hjk) hj ((hmem x _).mp hk))
    t
  refine ⟨π, h x, fun i => ?_⟩
  have hxi := Set.mem_iInter.mp hx i
  have ht : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases ht (t i) with h0 | h1
  · rw [ite_eq_left h0]
    rw [h0, ofAdd_zero, one_smul] at hxi
    exact hxi
  · rw [ite_eq_right (by rw [h1]; decide)]
    rw [h1] at hxi
    exact (hmem x _).mp hxi

end ColorfulBU
