module

public import FanCovering.Colorful
public import FanCovering.Product
public import TopComb.Simplicial.Staircase

@[expose] public section

/-!
# The colorful theorem on a product of spheres: Theorem 6.4

Theorem 6.4 of arXiv:2509.07247 follows the proof of Theorem 2.6 (`colorful_pattern`) on
`Sᵐ × S^q` with its `(ℤ/2)²`-action, for `m`, `q` without common binary digits
(`colorful_product_pattern`). Each sphere is modelled by the crosspolytope boundary with a fine
equivariant subdivision `Lₖ`; the product `|sd L₁| × |sd L₂|` maps to the order complex of the
pairs of faces by the staircase map (`TopComb.Staircase`). A pair `(F₁, F₂)` uses the covering
`|F₁| − 1 + |F₂| − 1`, with an index `i` and a group element `γ` such that `γ` moves the pair of
barycenters into `A_i^{(j)}`, chosen equivariantly on the free orbits (`exists_orbit_choice`).
The label of the pair is `χ(γ) (x_i^{(j)}, 1)` with the character `χ(a, b) = ab`; its staircase
extension is odd in each factor, so Hopf's theorem (`TopComb.hopf`) gives a zero. The pairs of
the chain carrying the zero have pairwise different coverings, and the zero splits them by the
sign of `χ`. Closed sets with empty intersection are separated in `|∂◇| × |∂◇|`
(`FineSubdivision.exists_sep_of_embedding`), and the barycenters lie in one small product of
simplices.
-/

noncomputable section

open Finset TopComb TopComb.Examples AbstractSimplicialComplex TopComb.TopologicalHall
open TopComb.FineSubdivision TauCeti TauCeti.SetLike

attribute [local instance] Classical.decEq Classical.propDecidable

namespace FanCovering

attribute [local instance] swapAction

/-! ### The action of `(ℤ/2)²` on `Sᵐ × S^q` -/

/-- `±1` acting on a sphere. -/
def sgnSphere {n : ℕ} (a : ℤˣ) (y : Sphere n) : Sphere n := if a = 1 then y else -y

theorem sgnSphere_one {n : ℕ} (y : Sphere n) : sgnSphere 1 y = y := by simp [sgnSphere]

theorem sgnSphere_neg_one {n : ℕ} (y : Sphere n) : sgnSphere (-1) y = -y := by
  simp [sgnSphere]

theorem continuous_sgnSphere {n : ℕ} (a : ℤˣ) : Continuous (sgnSphere (n := n) a) := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · rw [show sgnSphere (n := n) 1 = id from funext sgnSphere_one]; exact continuous_id
  · rw [show sgnSphere (n := n) (-1) = (fun y => -y) from funext sgnSphere_neg_one]
    exact continuous_neg

/-- `(a, b) (y, y') = (a y, b y')`. -/
def prodAct {m q : ℕ} (g : ℤˣ × ℤˣ) (v : Sphere m × Sphere q) : Sphere m × Sphere q :=
  (sgnSphere g.1 v.1, sgnSphere g.2 v.2)

theorem continuous_prodAct {m q : ℕ} (g : ℤˣ × ℤˣ) :
    Continuous (prodAct (m := m) (q := q) g) :=
  ((continuous_sgnSphere g.1).comp continuous_fst).prodMk
    ((continuous_sgnSphere g.2).comp continuous_snd)


theorem sgnSphere_mul {n : ℕ} (a b : ℤˣ) (y : Sphere n) :
    sgnSphere (a * b) y = sgnSphere a (sgnSphere b y) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [sgnSphere_one, sgnSphere_neg_one]

/-- The character `(a, b) ↦ ab` of `(ℤ/2)²`. -/
def chi (g : ℤˣ × ℤˣ) : ℤˣ := g.1 * g.2

theorem chi_mul_inv (g g' : ℤˣ × ℤˣ) : chi (g * g'⁻¹) = chi g * chi g' := by
  simp only [chi, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Int.units_inv_eq_self]
  exact mul_mul_mul_comm _ _ _ _

theorem crossSphere_smul {n : ℕ} (a : ℤˣ) (p : (crossCx (n + 1)).Realization) :
    let _ := (crossCx (n + 1)).realizationMulAction ℤˣ
    crossSphere (a • p) = sgnSphere a (crossSphere p) := by
  intro _
  rcases Int.units_eq_one_or a with rfl | rfl
  · rw [one_smul, sgnSphere_one]
  · rw [crossSphere_neg, sgnSphere_neg_one]

variable {e M : ℕ}

/-- **The colorful theorem on `Sᵐ × S^q`.** If `m` and `q` have no common binary digit and
`e + 1 = m + q`, let `A_0^{(j)}, …, A_M^{(j)} ⊆ Sᵐ × S^q` be closed whose `(ℤ/2)²`-orbits cover
for each `j ∈ [e + 2]`, and let `x_0^{(j)}, …, x_M^{(j)} ∈ ℝᵉ`. Then there are disjoint
`S, T ⊆ [e + 2]`, indices `ι j` and group elements `γ j` with
`conv{x_{ι j}^{(j)} | j ∈ S} ∩ conv{x_{ι j}^{(j)} | j ∈ T} ≠ ∅`, `χ(γ j) = 1` on `S`,
`χ(γ j) = −1` on `T`, and a point `v` with `γ j v ∈ A_{ι j}^{(j)}` for all `j ∈ S ∪ T`. -/
theorem colorful_product_pattern {m q : ℕ} (hbits : DisjointBits m q) (he : e + 1 = m + q)
    (A : Fin (e + 2) → Fin (M + 1) → Set (Sphere m × Sphere q))
    (hA : ∀ j i, IsClosed (A j i))
    (hcov : ∀ j v, ∃ i, ∃ g : ℤˣ × ℤˣ, prodAct g v ∈ A j i)
    (x : Fin (e + 2) → Fin (M + 1) → Fin e → ℝ) :
    ∃ (S T : Finset (Fin (e + 2))) (ι : Fin (e + 2) → Fin (M + 1))
      (γ : Fin (e + 2) → ℤˣ × ℤˣ), ColorfulRadon x S T ι ∧ (∀ j ∈ S, chi (γ j) = 1) ∧
      (∀ j ∈ T, chi (γ j) = -1) ∧ ∃ v, ∀ j ∈ S ∪ T, prodAct (γ j) v ∈ A j (ι j) := by
  let K1 := crossCx (m + 1)
  let K2 := crossCx (q + 1)
  let _ := K1.realizationMulAction ℤˣ
  let _ := K2.realizationMulAction ℤˣ
  have : CompactSpace K1.Realization :=
    (compactSpace_realization_iff_finite K1).mpr inferInstance
  have : CompactSpace K2.Realization :=
    (compactSpace_realization_iff_finite K2).mpr inferInstance
  let Wm : K1.Realization × K2.Realization → Sphere m × Sphere q := fun p =>
    (crossSphere p.1, crossSphere p.2)
  have hWm : Continuous Wm :=
    (continuous_crossSphere.comp continuous_fst).prodMk (continuous_crossSphere.comp continuous_snd)
  by_contra hno
  -- the patterns, and the closed sets on `|∂◇| × |∂◇|` of a pattern
  let α := {a : Finset (Fin (e + 2)) × Finset (Fin (e + 2)) × (Fin (e + 2) → Fin (M + 1)) ×
    (Fin (e + 2) → ℤˣ × ℤˣ) // ColorfulRadon x a.1 a.2.1 a.2.2.1 ∧
      (∀ j ∈ a.1, chi (a.2.2.2 j) = 1) ∧ ∀ j ∈ a.2.1, chi (a.2.2.2 j) = -1}
  let τ : α → Type := fun a => {j // j ∈ a.1.1 ∪ a.1.2.1}
  let B : (a : α) → τ a → Set (K1.Realization × K2.Realization) := fun a t =>
    (fun p => prodAct (a.1.2.2.2 t.1) (Wm p)) ⁻¹' A t.1 (a.1.2.2.1 t.1)
  have hB : ∀ a t, IsClosed (B a t) := fun a t =>
    (hA t.1 _).preimage ((continuous_prodAct _).comp hWm)
  have hBe : ∀ a, ⋂ t, B a t = ∅ := fun a => by
    refine Set.eq_empty_of_forall_notMem fun p hp => hno ⟨a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2,
      a.2.1, a.2.2.1, a.2.2.2, Wm p, fun j hj => ?_⟩
    exact Set.mem_iInter.1 hp ⟨j, hj⟩
  let emb : K1.Realization × K2.Realization →
      ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin (q + 1) ⊕ Fin (q + 1))) → ℝ :=
    fun p => Sum.elim (p.1.1 : _ → ℝ) (p.2.1 : _ → ℝ)
  have hembc : Continuous emb := continuous_pi fun v => by
    rcases v with v | v
    · exact (continuous_apply v).comp ((continuous_realization_coe K1).comp continuous_fst)
    · exact (continuous_apply v).comp ((continuous_realization_coe K2).comp continuous_snd)
  have hembi : Function.Injective emb := fun p p' h => by
    refine Prod.ext (Subtype.ext (Finsupp.ext fun v => ?_)) (Subtype.ext (Finsupp.ext fun v => ?_))
    · exact congrFun h (Sum.inl v)
    · exact congrFun h (Sum.inr v)
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_of_antitone (α := α)
    (fun δ a => ∀ y : τ a → K1.Realization × K2.Realization, (∀ t, y t ∈ B a t) →
      ¬ ∀ t t' v, |emb (y t) v - emb (y t') v| < δ)
    (fun a δ δ' hδ h y hy hs => h y hy fun t t' v => (hs t t' v).trans_le hδ)
    (fun a => by
      have : Nonempty (τ a) := by
        obtain ⟨j, hj⟩ := a.2.1.nonempty
        exact ⟨⟨j, mem_union_left _ hj⟩⟩
      exact exists_sep_of_embedding emb hembc hembi _ (hB a) (hBe a))
  -- fine equivariant subdivisions of both factors
  obtain ⟨W1, L1, i₁, i₂, Λ1, h1, hΛ1, heq1, hD1, hmesh1⟩ :=
    hasFineSubdivision (G := ℤˣ) (K := K1) (D := m + 1) (by omega)
      (fun σ hσ => card_le_of_mem_crossCx hσ) (ε := δ / 2) (by positivity)
  obtain ⟨W2, L2, j₁, j₂, Λ2, h2, hΛ2, heq2, hD2, hmesh2⟩ :=
    hasFineSubdivision (G := ℤˣ) (K := K2) (D := q + 1) (by omega)
      (fun σ hσ => card_le_of_mem_crossCx hσ) (ε := δ / 2) (by positivity)
  let _ := L1.realizationMulAction ℤˣ
  let _ := L1.faceMulAction ℤˣ
  have _ := IsSimplicialAction.barycentricSubdivision (K := L1) (G := ℤˣ)
  let _ := L1.barycentricSubdivision.realizationMulAction ℤˣ
  let _ := L2.realizationMulAction ℤˣ
  let _ := L2.faceMulAction ℤˣ
  have _ := IsSimplicialAction.barycentricSubdivision (K := L2) (G := ℤˣ)
  let _ := L2.barycentricSubdivision.realizationMulAction ℤˣ
  have : CompactSpace L1.Realization := h1.symm.compactSpace
  have : Finite W1 := (compactSpace_realization_iff_finite L1).mp inferInstance
  have : Fintype (Face L1) := Fintype.ofFinite _
  have : CompactSpace L2.Realization := h2.symm.compactSpace
  have : Finite W2 := (compactSpace_realization_iff_finite L2).mp inferInstance
  have : Fintype (Face L2) := Fintype.ofFinite _
  -- barycenters of faces
  let z1 : Face L1 → K1.Realization := fun F =>
    h1 ⟨L1.faceBarycenter F, faceBarycenter_mem_realization L1 F.2⟩
  let z2 : Face L2 → K2.Realization := fun F =>
    h2 ⟨L2.faceBarycenter F, faceBarycenter_mem_realization L2 F.2⟩
  have hz1 : ∀ (g : ℤˣ) F, z1 (g • F) = g • z1 F := fun g F => by
    show h1 _ = g • h1 _
    rw [← heq1]
    congr 1
    apply Subtype.ext
    rw [realizationMulAction_smul_val]
    exact L1.faceBarycenter_smul g F
  have hz2 : ∀ (g : ℤˣ) F, z2 (g • F) = g • z2 F := fun g F => by
    show h2 _ = g • h2 _
    rw [← heq2]
    congr 1
    apply Subtype.ext
    rw [realizationMulAction_smul_val]
    exact L2.faceBarycenter_smul g F
  have hsmall1 : ∀ (G' : Face L1) (F F' : Face L1), F.1 ⊆ G'.1 → F'.1 ⊆ G'.1 →
      ∀ v, |(z1 F).1 v - (z1 F').1 v| < δ := by
    intro G' F F' hF hF' v
    simp only [z1, hΛ1]
    rw [faceBarycenter_apply_eq_bary, faceBarycenter_apply_eq_bary]
    refine lt_of_le_of_lt (abs_bary_sub_bary_le _ (L1.isRelLowerSet_faces.prop_of_mem F.2)
      (L1.isRelLowerSet_faces.prop_of_mem F'.2) hF hF' fun a ha b hb =>
        hmesh1 G'.1 G'.2 a ha b hb v) ?_
    linarith
  have hsmall2 : ∀ (G' : Face L2) (F F' : Face L2), F.1 ⊆ G'.1 → F'.1 ⊆ G'.1 →
      ∀ v, |(z2 F).1 v - (z2 F').1 v| < δ := by
    intro G' F F' hF hF' v
    simp only [z2, hΛ2]
    rw [faceBarycenter_apply_eq_bary, faceBarycenter_apply_eq_bary]
    refine lt_of_le_of_lt (abs_bary_sub_bary_le _ (L2.isRelLowerSet_faces.prop_of_mem F.2)
      (L2.isRelLowerSet_faces.prop_of_mem F'.2) hF hF' fun a ha b hb =>
        hmesh2 G'.1 G'.2 a ha b hb v) ?_
    linarith
  -- pairs of faces with the product action
  let Φ := Face L1 × Face L2
  let _ : MulAction (ℤˣ × ℤˣ) Φ :=
    { smul := fun g F => (g.1 • F.1, g.2 • F.2)
      one_smul := fun F => Prod.ext (one_smul _ _) (one_smul _ _)
      mul_smul := fun g g' F => Prod.ext (mul_smul _ _ _) (mul_smul _ _ _) }
  have hsmulΦ : ∀ (g : ℤˣ × ℤˣ) (F : Φ), g • F = (g.1 • F.1, g.2 • F.2) := fun _ _ => rfl
  let wp : Φ → Sphere m × Sphere q := fun F => Wm (z1 F.1, z2 F.2)
  have hwp : ∀ (g : ℤˣ × ℤˣ) F, wp (g • F) = prodAct g (wp F) := fun g F => by
    simp only [wp, Wm, hsmulΦ, hz1, hz2, prodAct]
    exact Prod.ext (crossSphere_smul _ _) (crossSphere_smul _ _)
  have hfree : ∀ (g : ℤˣ × ℤˣ) (F : Φ), g • F = F → g = 1 := fun g F hg => by
    have hw := hwp g F
    rw [hg] at hw
    have h1' : g.1 = 1 := by
      rcases Int.units_eq_one_or g.1 with h | h
      · exact h
      · have := congrArg Prod.fst hw
        simp only [prodAct, h, sgnSphere_neg_one] at this
        exact (Coupled.sphere_ne_neg _ this).elim
    have h2' : g.2 = 1 := by
      rcases Int.units_eq_one_or g.2 with h | h
      · exact h
      · have := congrArg Prod.snd hw
        simp only [prodAct, h, sgnSphere_neg_one] at this
        exact (Coupled.sphere_ne_neg _ this).elim
    exact Prod.ext h1' h2'
  -- the covering of a pair: the sum of the dimensions
  have hcardF : ∀ F : Φ, F.1.1.card - 1 + (F.2.1.card - 1) < e + 2 := fun F => by
    have := hD1 F.1.1 F.1.2
    have := hD2 F.2.1 F.2.2
    omega
  let jF : Φ → Fin (e + 2) := fun F => ⟨F.1.1.card - 1 + (F.2.1.card - 1), hcardF F⟩
  have hjF : ∀ (g : ℤˣ × ℤˣ) F, jF (g • F) = jF F := fun g F => by
    simp only [jF, hsmulΦ, faceMulAction_smul_val, card_map]
  obtain ⟨idx, hh, hidx, hhg, hQ⟩ := exists_orbit_choice hfree
    (fun F i => wp F ∈ A (jF F) i) fun F => by
      obtain ⟨i, g, hi⟩ := hcov (jF F) (wp F)
      exact ⟨i, g, by simp only [hwp, hjF]; exact hi⟩
  have hQ' : ∀ F, prodAct (hh F) (wp F) ∈ A (jF F) (idx F) := fun F => by
    have := hQ F
    simp only [hwp, hjF] at this
    exact this
  let xx : Φ → Fin e → ℝ := fun F => x (jF F) (idx F)
  let lab : Φ → (Fin e → ℝ) × ℝ := fun F =>
    if chi (hh F) = 1 then (xx F, 1) else (-xx F, -1)
  have hlab : ∀ g : ℤˣ × ℤˣ, chi g = -1 → ∀ F, lab (g • F) = -lab F := fun g hg F => by
    have hc : chi (hh (g • F)) = -chi (hh F) := by
      rw [hhg, chi_mul_inv, hg, mul_neg_one]
    simp only [lab, xx, hjF, hidx, hc]
    rcases Int.units_eq_one_or (chi (hh F)) with h | h
    · rw [h]; simp
    · rw [h]; simp
  -- weights of points of `|sd L1|` and `|sd L2|` are chain weights
  have hcw1 : ∀ y : L1.barycentricSubdivision.Realization, Staircase.IsChainWeight (⇑y.1) :=
    fun y => ⟨Realization.nonneg _ y, by
      rw [← Realization.sum_eq_one _ y, Finsupp.sum_fintype _ _ fun _ => rfl],
      fun F F' hF hF' => by
        rcases PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          (support_mem _ y) (Finsupp.mem_support_iff.2 hF) (Finsupp.mem_support_iff.2 hF')
          with hs | hs
        · exact Or.inl hs
        · exact Or.inr hs⟩
  have hcw2 : ∀ y : L2.barycentricSubdivision.Realization, Staircase.IsChainWeight (⇑y.1) :=
    fun y => ⟨Realization.nonneg _ y, by
      rw [← Realization.sum_eq_one _ y, Finsupp.sum_fintype _ _ fun _ => rfl],
      fun F F' hF hF' => by
        rcases PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
          (support_mem _ y) (Finsupp.mem_support_iff.2 hF) (Finsupp.mem_support_iff.2 hF')
          with hs | hs
        · exact Or.inl hs
        · exact Or.inr hs⟩
  -- the actions on faces preserve the order
  let oi1 : ℤˣ → Face L1 ≃o Face L1 := fun a =>
    { toEquiv := MulAction.toPerm a
      map_rel_iff' := fun {F G} => by
        show (a • F).1 ⊆ (a • G).1 ↔ F.1 ⊆ G.1
        rw [faceMulAction_smul_val, faceMulAction_smul_val]
        exact Finset.map_subset_map }
  let oi2 : ℤˣ → Face L2 ≃o Face L2 := fun a =>
    { toEquiv := MulAction.toPerm a
      map_rel_iff' := fun {F G} => by
        show (a • F).1 ⊆ (a • G).1 ↔ F.1 ⊆ G.1
        rw [faceMulAction_smul_val, faceMulAction_smul_val]
        exact Finset.map_subset_map }
  have hval1 : ∀ (a : ℤˣ) (y : L1.barycentricSubdivision.Realization) (F : Face L1),
      (a • y).1 (oi1 a F) = y.1 F := fun a y F => by
    rw [realizationMulAction_smul_val]
    exact Finsupp.mapDomain_apply_of_injective (MulAction.injective a) _ _
  have hval2 : ∀ (a : ℤˣ) (y : L2.barycentricSubdivision.Realization) (F : Face L2),
      (a • y).1 (oi2 a F) = y.1 F := fun a y F => by
    rw [realizationMulAction_smul_val]
    exact Finsupp.mapDomain_apply_of_injective (MulAction.injective a) _ _
  -- the staircase extension of the labels
  let Fs : L1.barycentricSubdivision.Realization → L2.barycentricSubdivision.Realization →
      (Fin e → ℝ) × ℝ := fun y1 y2 => ∑ F : Φ, Staircase.stair ⇑y1.1 ⇑y2.1 F • lab F
  have hFc : Continuous fun p : L1.barycentricSubdivision.Realization ×
      L2.barycentricSubdivision.Realization => Fs p.1 p.2 := by
    have hc : Continuous fun p : L1.barycentricSubdivision.Realization ×
        L2.barycentricSubdivision.Realization => ((⇑p.1.1 : Face L1 → ℝ), (⇑p.2.1 : Face L2 → ℝ)) :=
      ((continuous_realization_coe _).comp continuous_fst).prodMk
        ((continuous_realization_coe _).comp continuous_snd)
    exact continuous_finsetSum _ fun F _ =>
      ((Staircase.continuous_stair F).comp hc).smul continuous_const
  have hFo : ∀ g : ℤˣ × ℤˣ, chi g = -1 → ∀ y1 y2, Fs (g.1 • y1) (g.2 • y2) = -Fs y1 y2 := by
    intro g hg y1 y2
    simp only [Fs]
    rw [← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm Φ), ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun F _ => ?_
    have hst : Staircase.stair ⇑(g.1 • y1).1 ⇑(g.2 • y2).1 (g • F) =
        Staircase.stair ⇑y1.1 ⇑y2.1 F :=
      Staircase.stair_map (oi1 g.1) (oi2 g.2) _ _ (hval1 g.1 y1) (hval2 g.2 y2) F
    rw [MulAction.toPerm_apply, hst, hlab g hg F, smul_neg]
  -- the odd map `Sᵐ × S^q → ℝ^{m+q}` and Hopf's theorem
  let sdH1 := L1.barycentricSubdivisionRealizationHomeomorph
  let sdH2 := L2.barycentricSubdivisionRealizationHomeomorph
  let Y1 : Sphere m → L1.barycentricSubdivision.Realization := fun u =>
    sdH1.symm (h1.symm (crossPoint u))
  let Y2 : Sphere q → L2.barycentricSubdivision.Realization := fun u =>
    sdH2.symm (h2.symm (crossPoint u))
  have hY1c : Continuous Y1 :=
    sdH1.symm.continuous.comp (h1.symm.continuous.comp continuous_crossPoint)
  have hY2c : Continuous Y2 :=
    sdH2.symm.continuous.comp (h2.symm.continuous.comp continuous_crossPoint)
  have hhs1 : ∀ p : K1.Realization, h1.symm ((-1 : ℤˣ) • p) = (-1 : ℤˣ) • h1.symm p := fun p => by
    apply h1.injective
    rw [heq1, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hhs2 : ∀ p : K2.Realization, h2.symm ((-1 : ℤˣ) • p) = (-1 : ℤˣ) • h2.symm p := fun p => by
    apply h2.injective
    rw [heq2, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hY1 : ∀ u, Y1 (-u) = (-1 : ℤˣ) • Y1 u := fun u => by
    simp only [Y1]
    rw [crossPoint_neg, ← neg_one_smul_cross, hhs1,
      L1.barycentricSubdivisionRealizationHomeomorph_symm_smul]
  have hY2 : ∀ u, Y2 (-u) = (-1 : ℤˣ) • Y2 u := fun u => by
    simp only [Y2]
    rw [crossPoint_neg, ← neg_one_smul_cross, hhs2,
      L2.barycentricSubdivisionRealizationHomeomorph_symm_smul]
  let Gm : Sphere m × Sphere q → EuclideanSpace ℝ (Fin (m + q)) := fun u =>
    (EuclideanSpace.equiv (Fin (m + q)) ℝ).symm (castVec he (snocMap (Fs (Y1 u.1) (Y2 u.2))))
  have hFY : Continuous fun u : Sphere m × Sphere q => Fs (Y1 u.1) (Y2 u.2) :=
    hFc.comp (f := fun u : Sphere m × Sphere q => (Y1 u.1, Y2 u.2))
      ((hY1c.comp continuous_fst).prodMk (hY2c.comp continuous_snd))
  have hSY : Continuous fun u : Sphere m × Sphere q =>
      castVec he (snocMap (Fs (Y1 u.1) (Y2 u.2))) :=
    continuous_pi fun j => (continuous_apply (Fin.cast he.symm j)).comp
      (continuous_snocMap.comp hFY)
  have hGc : Continuous Gm := (EuclideanSpace.equiv (Fin (m + q)) ℝ).symm.continuous.comp hSY
  have hGneg : ∀ u w : Sphere m × Sphere q, Fs (Y1 w.1) (Y2 w.2) = -Fs (Y1 u.1) (Y2 u.2) →
      Gm w = -Gm u := fun u w hw => by
    simp only [Gm, hw, snocMap_neg]
    rw [← map_neg]
    rfl
  obtain ⟨u, hu⟩ := hopf hbits Gm hGc
    (fun a b => hGneg (a, b) (-a, b) (by
      have := hFo ((-1 : ℤˣ), 1) (by simp [chi]) (Y1 a) (Y2 b)
      simp only [one_smul] at this
      show Fs (Y1 (-a)) (Y2 b) = _
      rw [hY1]
      exact this))
    (fun a b => hGneg (a, b) (a, -b) (by
      have := hFo (1, (-1 : ℤˣ)) (by simp [chi]) (Y1 a) (Y2 b)
      simp only [one_smul] at this
      show Fs (Y1 a) (Y2 (-b)) = _
      rw [hY2]
      exact this))
  have hF0 : Fs (Y1 u.1) (Y2 u.2) = 0 := by
    apply snocMap_eq_zero
    funext k
    have := congrFun ((EuclideanSpace.equiv (Fin (m + q)) ℝ).symm.map_eq_zero_iff.1 hu)
      (Fin.cast he k)
    simpa [castVec] using this
  set y1 := Y1 u.1
  set y2 := Y2 u.2
  -- the chain carrying the zero
  set c : Φ → ℝ := Staircase.stair ⇑y1.1 ⇑y2.1 with hcdef
  have hc : Staircase.IsChainWeight c := Staircase.stair_isChainWeight (hcw1 y1) (hcw2 y2)
  set σ : Finset Φ := univ.filter fun F => c F ≠ 0 with hσdef
  have hmemσ : ∀ F, F ∈ σ ↔ c F ≠ 0 := fun F => by simp [hσdef]
  have hσsum : ∑ F ∈ σ, c F = 1 := by
    rw [hσdef, sum_filter_ne_zero]
    exact hc.sum_eq_one
  have hle : ∀ F F' : Φ, F ≤ F' → F.1.1 ⊆ F'.1.1 ∧ F.2.1 ⊆ F'.2.1 := fun F F' h => h
  have hcard_pos : ∀ F : Φ, 0 < F.1.1.card ∧ 0 < F.2.1.card := fun F =>
    ⟨(L1.isRelLowerSet_faces.prop_of_mem F.1.2).card_pos,
      (L2.isRelLowerSet_faces.prop_of_mem F.2.2).card_pos⟩
  have heq_of_le : ∀ F F' : Φ, F ≤ F' → F'.1.1.card + F'.2.1.card ≤ F.1.1.card + F.2.1.card →
      F = F' := fun F F' h hcd => by
    obtain ⟨h1', h2'⟩ := hle F F' h
    have c1 := card_le_card h1'
    have c2 := card_le_card h2'
    exact Prod.ext (Subtype.ext (eq_of_subset_of_card_le h1' (by omega)))
      (Subtype.ext (eq_of_subset_of_card_le h2' (by omega)))
  have hcard_inj : ∀ F ∈ σ, ∀ F' ∈ σ, jF F = jF F' → F = F' := by
    intro F hF F' hF' hj
    have hv := congrArg Fin.val hj
    simp only [jF] at hv
    have p1 := hcard_pos F
    have p2 := hcard_pos F'
    rcases hc.chain F F' ((hmemσ F).1 hF) ((hmemσ F').1 hF') with h | h
    · exact heq_of_le F F' h (by omega)
    · exact (heq_of_le F' F h (by omega)).symm
  have hσne : σ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, sum_empty] at hσsum
    exact zero_ne_one hσsum
  obtain ⟨G', hG'σ, hmax⟩ := exists_max_image σ (fun F : Φ => F.1.1.card + F.2.1.card) hσne
  have hG' : ∀ F ∈ σ, F.1.1 ⊆ G'.1.1 ∧ F.2.1 ⊆ G'.2.1 := fun F hF => by
    rcases hc.chain F G' ((hmemσ F).1 hF) ((hmemσ G').1 hG'σ) with h | h
    · exact hle F G' h
    · rw [heq_of_le G' F h (hmax F hF)]
      exact ⟨subset_refl _, subset_refl _⟩
  -- the zero splits the chain by the character
  have hnn : ∀ F, 0 ≤ c F := fun F => Staircase.stair_nonneg _ _ F
  set P := σ.filter fun F => chi (hh F) = 1 with hP
  set N := σ.filter fun F => ¬ chi (hh F) = 1 with hN
  have hlabP : ∀ F, chi (hh F) = 1 → lab F = (xx F, 1) := fun F hv => by
    simp only [lab]; rw [ite_eq_left hv]
  have hlabN : ∀ F, ¬ chi (hh F) = 1 → lab F = (-xx F, -1) := fun F hv => by
    simp only [lab]; rw [ite_eq_right hv]
  have hsplit : Fs y1 y2 = ∑ F ∈ P, c F • lab F + ∑ F ∈ N, c F • lab F := by
    rw [sum_filter_add_sum_filter_not]
    exact (sum_subset (subset_univ _) fun F _ hF => by
      have h0 : c F = 0 := not_not.1 fun h => hF ((hmemσ F).2 h)
      show c F • lab F = 0
      rw [h0, zero_smul]).symm
  have hPs : ∑ F ∈ P, c F • lab F = (∑ F ∈ P, c F • xx F, ∑ F ∈ P, c F) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨sum_congr rfl fun F hF => by rw [hlabP F (mem_filter.1 hF).2]; rfl,
      sum_congr rfl fun F hF => by rw [hlabP F (mem_filter.1 hF).2]; simp⟩
  have hNs : ∑ F ∈ N, c F • lab F = (-∑ F ∈ N, c F • xx F, -∑ F ∈ N, c F) := by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, ← sum_neg_distrib, ← sum_neg_distrib]
    exact ⟨sum_congr rfl fun F hF => by rw [hlabN F (mem_filter.1 hF).2]; simp,
      sum_congr rfl fun F hF => by rw [hlabN F (mem_filter.1 hF).2]; simp⟩
  rw [hsplit, hPs, hNs, Prod.mk_add_mk, Prod.mk_eq_zero] at hF0
  obtain ⟨hx0, hs0⟩ := hF0
  have hsum1 : ∑ F ∈ P, c F + ∑ F ∈ N, c F = 1 := by
    rw [sum_filter_add_sum_filter_not, hσsum]
  have hPpos : 0 < ∑ F ∈ P, c F := by linarith
  have hNpos : 0 < ∑ F ∈ N, c F := by linarith
  have hcP : P.centerMass c xx ∈ convexHull ℝ (xx '' P) :=
    P.centerMass_mem_convexHull (fun F _ => hnn F) hPpos
      fun F hF => Set.mem_image_of_mem _ (mem_coe.2 hF)
  have hcN : P.centerMass c xx ∈ convexHull ℝ (xx '' N) := by
    have hcm : P.centerMass c xx = N.centerMass c xx := by
      simp only [centerMass]
      rw [show ∑ F ∈ P, c F = ∑ F ∈ N, c F by linarith,
        show ∑ F ∈ P, c F • xx F = ∑ F ∈ N, c F • xx F by
          rw [← sub_eq_zero]; rw [← hx0]; abel]
    rw [hcm]
    exact N.centerMass_mem_convexHull (fun F _ => hnn F) hNpos
      fun F hF => Set.mem_image_of_mem _ (mem_coe.2 hF)
  -- the coverings used, with their indices and group elements
  let ι : Fin (e + 2) → Fin (M + 1) := fun j =>
    if hj : ∃ F ∈ σ, jF F = j then idx hj.choose else 0
  let γ : Fin (e + 2) → ℤˣ × ℤˣ := fun j =>
    if hj : ∃ F ∈ σ, jF F = j then hh hj.choose else 1
  have hι : ∀ F ∈ σ, ι (jF F) = idx F := fun F hF => by
    have hj : ∃ F' ∈ σ, jF F' = jF F := ⟨F, hF, rfl⟩
    simp only [ι, hj, dite_true]
    rw [hcard_inj _ hj.choose_spec.1 F hF hj.choose_spec.2]
  have hγ : ∀ F ∈ σ, γ (jF F) = hh F := fun F hF => by
    have hj : ∃ F' ∈ σ, jF F' = jF F := ⟨F, hF, rfl⟩
    simp only [γ, hj, dite_true]
    rw [hcard_inj _ hj.choose_spec.1 F hF hj.choose_spec.2]
  have hPσ : P ⊆ σ := filter_subset _ _
  have hNσ : N ⊆ σ := filter_subset _ _
  have hPN : Disjoint P N := disjoint_filter_filter_not _ _ _
  have hST : Disjoint (P.image jF) (N.image jF) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hj
    obtain ⟨F', hF', hFF'⟩ := mem_image.1 hj'
    exact disjoint_left.1 hPN hF (hcard_inj F' (hNσ hF') F (hPσ hF) hFF' ▸ hF')
  have himg : ∀ Q ⊆ σ, (fun j => x j (ι j)) '' ↑(Q.image jF) = xx '' ↑Q := fun Q hQ => by
    rw [coe_image, Set.image_image]
    refine Set.image_congr fun F hF => ?_
    simp only [xx, hι F (hQ (mem_coe.1 hF))]
  have hSchi : ∀ j ∈ P.image jF, chi (γ j) = 1 := fun j hj => by
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hj
    rw [hγ F (hPσ hF)]
    exact (mem_filter.1 hF).2
  have hTchi : ∀ j ∈ N.image jF, chi (γ j) = -1 := fun j hj => by
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hj
    rw [hγ F (hNσ hF)]
    exact (Int.units_eq_one_or _).resolve_left (mem_filter.1 hF).2
  let a : α := ⟨(P.image jF, N.image jF, ι, γ), ⟨hST, P.centerMass c xx,
    by rw [himg P hPσ]; exact hcP, by rw [himg N hNσ]; exact hcN⟩, hSchi, hTchi⟩
  have hpick : ∀ t : τ a, ∃ F ∈ σ, jF F = t.1 := fun t => by
    rcases mem_union.1 t.2 with hS | hT
    · obtain ⟨F, hF, hFt⟩ := mem_image.1 hS
      exact ⟨F, hPσ hF, hFt⟩
    · obtain ⟨F, hF, hFt⟩ := mem_image.1 hT
      exact ⟨F, hNσ hF, hFt⟩
  choose Ft hFtσ hFtj using hpick
  refine hsep a (fun t => (z1 (Ft t).1, z2 (Ft t).2)) (fun t => ?_) fun t t' v => ?_
  · have hjt := hFtj t
    show prodAct (γ t.1) (wp (Ft t)) ∈ A t.1 (ι t.1)
    rw [← hjt, hγ _ (hFtσ t), hι _ (hFtσ t)]
    exact hQ' _
  · rcases v with v | v
    · exact hsmall1 G'.1 _ _ (hG' _ (hFtσ t)).1 (hG' _ (hFtσ t')).1 v
    · exact hsmall2 G'.2 _ _ (hG' _ (hFtσ t)).2 (hG' _ (hFtσ t')).2 v

theorem prodAct_one {m q : ℕ} (v : Sphere m × Sphere q) : prodAct 1 v = v := by
  simp [prodAct, sgnSphere_one]

theorem prodAct_mul {m q : ℕ} (g g' : ℤˣ × ℤˣ) (v : Sphere m × Sphere q) :
    prodAct (g * g') v = prodAct g (prodAct g' v) := by
  simp only [prodAct, Prod.fst_mul, Prod.snd_mul, sgnSphere_mul]

theorem chi_eq_one_or (g : ℤˣ × ℤˣ) : chi g = 1 ∨ chi g = -1 := Int.units_eq_one_or _

/-- With `χ(g) = −1`, `g` is `g₁` or `g₂`. -/
theorem prodAct_of_chi_neg {m q : ℕ} {g : ℤˣ × ℤˣ} (hg : chi g = -1) (v : Sphere m × Sphere q) :
    prodAct g v = act₁₂ (decide (g.1 = -1)) v := by
  obtain ⟨a, b⟩ := g
  simp only [chi] at hg
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · simp at hg
  · simp [prodAct, act₁₂, g₂, sgnSphere_one, sgnSphere_neg_one]
  · simp [prodAct, act₁₂, g₁, sgnSphere_one, sgnSphere_neg_one]
  · simp at hg

/-- With `χ(g) = 1`, `g` is `1` or `g₁g₂`. -/
theorem prodAct_of_chi_one {m q : ℕ} {g : ℤˣ × ℤˣ} (hg : chi g = 1) (v : Sphere m × Sphere q) :
    prodAct g v = act₀₃ (decide (g.1 = -1)) v := by
  obtain ⟨a, b⟩ := g
  simp only [chi] at hg
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · simp [prodAct, act₀₃, sgnSphere_one]
  · simp at hg
  · simp at hg
  · simp [prodAct, act₀₃, g₁, g₂, sgnSphere_neg_one]

/-- **The colorful theorem on `Sᵐ × S^q` for one point set.** If `m` and `q` have no common
binary digit and `e + 1 = m + q`, let `A_0^{(j)}, …, A_M^{(j)} ⊆ Sᵐ × S^q` (`j ∈ [e + 2]`) be
closed with `A_i^{(j)} ∩ g A_i^{(k)} = ∅` for `j ≠ k` and `χ(g) = −1` (`g = g₁, g₂`), whose
`(ℤ/2)²`-orbits cover for every `j`, and let `x_0, …, x_M ∈ ℝᵉ`. Then there are disjoint
`S, T ⊆ [M + 1]` with `conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`, a map `π` injective on `S ∪ T`
and a point `v` with `γ v ∈ A_i^{(π i)}` for some `γ` with `χ(γ) = 1` if `i ∈ S`, and for some
`γ` with `χ(γ) = −1` if `i ∈ T`. -/
theorem colorful_product {m q : ℕ} (hbits : DisjointBits m q) (he : e + 1 = m + q)
    (A : Fin (e + 2) → Fin (M + 1) → Set (Sphere m × Sphere q))
    (hA : ∀ j i, IsClosed (A j i))
    (hd : ∀ i j k, j ≠ k → ∀ g : ℤˣ × ℤˣ, chi g = -1 → ∀ v ∈ A j i, prodAct g v ∉ A k i)
    (hcov : ∀ j v, ∃ i, ∃ g : ℤˣ × ℤˣ, prodAct g v ∈ A j i)
    (x : Fin (M + 1) → Fin e → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ π : Fin (M + 1) → Fin (e + 2), Set.InjOn π ↑(S ∪ T) ∧ ∃ v,
        (∀ i ∈ S, ∃ g, chi g = 1 ∧ prodAct g v ∈ A (π i) i) ∧
        ∀ i ∈ T, ∃ g, chi g = -1 ∧ prodAct g v ∈ A (π i) i := by
  obtain ⟨S, T, ι, γ, ⟨hST0, hmeet⟩, hS1, hT1, v, hv⟩ :=
    colorful_product_pattern hbits he A hA hcov fun _ => x
  have hST : Disjoint (S.image ι) (T.image ι) := disjoint_left.2 fun i hi hi' => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
    obtain ⟨ℓ, hℓ, hℓj⟩ := mem_image.1 hi'
    have hne : ℓ ≠ j := fun h => disjoint_left.1 hST0 hj (h ▸ hℓ)
    have hw := hv j (mem_union_left _ hj)
    have hw' := hv ℓ (mem_union_right _ hℓ)
    have hg : chi (γ ℓ * (γ j)⁻¹) = -1 := by
      rw [chi_mul_inv, hT1 ℓ hℓ, hS1 j hj, mul_one]
    refine hd (ι j) j ℓ hne.symm _ hg _ hw ?_
    rw [← prodAct_mul, mul_assoc, inv_mul_cancel, mul_one, ← hℓj]
    exact hw'
  obtain ⟨π, hπ, hπS, hπT⟩ := exists_inv_of_disjoint_image hST
  refine ⟨S.image ι, T.image ι, hST, ?_, π, hπ, v, fun i hi => ?_, fun i hi => ?_⟩
  · simpa only [coe_image, Set.image_image] using hmeet
  · have := hv _ (mem_union_left _ (hπS i hi).1)
    rw [(hπS i hi).2] at this
    exact ⟨_, hS1 _ (hπS i hi).1, this⟩
  · have := hv _ (mem_union_right _ (hπT i hi).1)
    rw [(hπT i hi).2] at this
    exact ⟨_, hT1 _ (hπT i hi).1, this⟩

theorem two_mul_two_pow_sub_two_add_two (t : ℕ) : 2 * 2 ^ t - 2 + 2 = 2 * 2 ^ t := by
  have := Nat.one_le_two_pow (n := t)
  omega

/-- **Theorem 6.4.** Let `d = 2ᵗ`, `x₀, …, x_M ∈ ℝ^{2d−2}`, and let
`A_0^{(j)}, …, A_M^{(j)} ⊆ Sᵈ × S^{d−1}` (`j ∈ [2d]`) be closed with `A_i^{(j)} ∩ g₁A_i^{(k)} = ∅`
and `A_i^{(j)} ∩ g₂A_i^{(k)} = ∅` for `j ≠ k`, whose orbits `G · A_i^{(j)}` cover for every `j`.
Then there are disjoint `S, T` with `conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅`, choices
`α(i) ∈ {g₁, g₂}` (`true`, `false`) for `i ∈ S` and `β(i) ∈ {g₁g₂, 1}` (`true`, `false`) for
`i ∈ T`, and `π` injective on `S ∪ T`, such that
`⋂_{i ∈ S} α(i)A_i^{(π i)} ∩ ⋂_{i ∈ T} β(i)A_i^{(π i)} ≠ ∅`. Theorem 6.4 of arXiv:2509.07247. -/
theorem theorem_6_4 (t M : ℕ)
    (A : Fin (2 * 2 ^ t) → Fin (M + 1) → Set (Sphere (2 ^ t) × Sphere (2 ^ t - 1)))
    (hA : ∀ j i, IsClosed (A j i))
    (hd : ∀ i j k, j ≠ k → ∀ v ∈ A j i, g₁ v ∉ A k i ∧ g₂ v ∉ A k i)
    (hcov : ∀ j v, ∃ i, v ∈ A j i ∨ g₁ v ∈ A j i ∨ g₂ v ∈ A j i ∨ g₁ (g₂ v) ∈ A j i)
    (x : Fin (M + 1) → Fin (2 * 2 ^ t - 2) → ℝ) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ π : Fin (M + 1) → Fin (2 * 2 ^ t), Set.InjOn π ↑(S ∪ T) ∧
      ∃ (α β : Fin (M + 1) → Bool) (v : Sphere (2 ^ t) × Sphere (2 ^ t - 1)),
        (∀ i ∈ S, act₁₂ (α i) v ∈ A (π i) i) ∧ ∀ i ∈ T, act₀₃ (β i) v ∈ A (π i) i := by
  have hc := two_mul_two_pow_sub_two_add_two t
  let A' : Fin (2 * 2 ^ t - 2 + 2) → Fin (M + 1) → Set (Sphere (2 ^ t) × Sphere (2 ^ t - 1)) :=
    fun j => A (Fin.cast hc j)
  have hd' : ∀ i j k, j ≠ k → ∀ g : ℤˣ × ℤˣ, chi g = -1 → ∀ v ∈ A' j i, prodAct g v ∉ A' k i :=
    fun i j k hjk g hg v hv => by
      rw [prodAct_of_chi_neg hg]
      have := hd i (Fin.cast hc j) (Fin.cast hc k) (fun h => hjk (Fin.cast_injective hc h)) v hv
      cases decide (g.1 = -1)
      · exact this.2
      · exact this.1
  have hcov' : ∀ j v, ∃ i, ∃ g : ℤˣ × ℤˣ, prodAct g v ∈ A' j i := fun j v => by
    obtain ⟨i, h | h | h | h⟩ := hcov (Fin.cast hc j) v
    · exact ⟨i, 1, by rw [prodAct_one]; exact h⟩
    · exact ⟨i, (-1, 1), by rwa [prodAct_of_chi_neg (by simp [chi])]⟩
    · exact ⟨i, (1, -1), by rwa [prodAct_of_chi_neg (by simp [chi])]⟩
    · exact ⟨i, (-1, -1), by rwa [prodAct_of_chi_one (by simp [chi])]⟩
  obtain ⟨S, T, hST, hmeet, π, hπ, v, hS, hT⟩ := colorful_product (disjointBits_two_pow t)
    (two_mul_two_pow_sub_two_add_one t) A' (fun j i => hA _ i) hd' hcov' x
  choose gS hgS hvS using hS
  choose gT hgT hvT using hT
  refine ⟨T, S, hST.symm, by rwa [Set.inter_comm], fun i => Fin.cast hc (π i),
    fun i hi i' hi' h => hπ (by rw [coe_union, Set.union_comm, ← coe_union]; exact hi)
      (by rw [coe_union, Set.union_comm, ← coe_union]; exact hi') (Fin.cast_injective hc h),
    fun i => if hi : i ∈ T then decide ((gT i hi).1 = -1) else false,
    fun i => if hi : i ∈ S then decide ((gS i hi).1 = -1) else false, v,
    fun i hi => ?_, fun i hi => ?_⟩
  · have := hvT i hi
    rw [prodAct_of_chi_neg (hgT i hi)] at this
    simpa only [hi, dite_true] using this
  · have := hvS i hi
    rw [prodAct_of_chi_one (hgS i hi)] at this
    simpa only [hi, dite_true] using this

end FanCovering
