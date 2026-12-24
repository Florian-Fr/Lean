module

public import TopComb.Cech.NerveMaps.Extension
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic

@[expose] public section

/-!
# The value of a cocycle on the boundary of a simplex

For a singular cochain `c` of degree `k` on the boundary `∂Δ^{k+1}` let `rimSum c` be the
alternating sum of its values on the facets, the value on the boundary cycle of the simplex. It
vanishes on coboundaries.

* `NerveMaps.exists_cocycle_of_small`: a cochain that satisfies the cocycle condition on the
  simplices that lie in a member of an open covering is, on these simplices, the sum of a cocycle
  and a coboundary;
* `NerveMaps.exists_rimSum_ne_zero`: there is a `ℤ/2`-cocycle `κ` of degree `k` on `∂Δ^{k+1}` with
  `rimSum κ ≠ 0`. The cocycle is constructed by induction: with a retraction `r` onto `∂Δᵏ` of the
  boundary `∂Δ^{k+1}` without the barycentre of one facet and the opposite vertex, it is the image
  of `r^*κ` under the connecting homomorphism.
-/

noncomputable section

open CategoryTheory Convexity Finset MonoidalCategory Opposite Simplicial TauCeti
open TopComb.AlexanderSpanier TopComb.TopObstruction

namespace TopComb.NerveMaps

section Small

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {k : ℕ}

/-- **Cocycles on small simplices.** Let `W` be an open covering of `X` and `κ` a cochain with
`δκ = 0` on the simplices that lie in a member of `W`. Then `κ = κ' + δβ` on these simplices for a
cocycle `κ'` and a cochain `β`. -/
theorem exists_cocycle_of_small {ι : Type} (W : ι → Set X) (hW : ∀ i, IsOpen (W i))
    (hcov : ⋃ i, W i = Set.univ) (κ : C(ObSimplex (k + 2), X) → R)
    (hκ : ∀ σ : C(ObSimplex (k + 3), X), (∃ i, Set.range σ ⊆ W i) → scob κ σ = 0) :
    ∃ κ' : C(ObSimplex (k + 2), X) → R, scob κ' = 0 ∧ ∃ β : C(ObSimplex (k + 1), X) → R,
      ∀ σ : C(ObSimplex (k + 2), X), (∃ i, Set.range σ ⊆ W i) → κ σ = κ' σ + scob β σ := by
  classical
  let X' : TopCat.{0} := TopCat.of X
  let S : SSet.{0} := X'.smallSingularSubcomplex W
  let CS := (S.chainComplex (𝟙_ (ModuleCat.{0} R))).linearYonedaObj R (𝟙_ (ModuleCat.{0} R))
  let val (n : ℕ) : CS.X n ≃ₗ[ℤ] (S _⦋n⦌ → R) := cochainValuesEquiv R (ModuleCat.of R R) S n
  have val_d (n : ℕ) (c : CS.X n) (σ : S _⦋n + 1⦌) : val (n + 1) (CS.d n (n + 1) c) σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • val n c (S.δ i σ) :=
    cochainValuesEquiv_linearYonedaObj_d R (ModuleCat.of R R) S n c σ
  let ev (n : ℕ) (τ : S _⦋n⦌) : C(ObSimplex (n + 1), X) := X'.toSSetObjEquiv (op ⦋n⦌) τ.1
  have hmem (n : ℕ) (σ : C(ObSimplex (n + 1), X)) (h : ∃ i, Set.range σ ⊆ W i) :
      (X'.toSSetObjEquiv (op ⦋n⦌)).symm σ ∈ (X'.smallSingularSubcomplex W).obj (op ⦋n⦌) :=
    (TopCat.mem_smallSingularSubcomplex_iff X' W _).2 (by simpa using h)
  let κS : CS.X (k + 1) := (val (k + 1)).symm fun τ => κ (ev _ τ)
  have hκS (τ) : val (k + 1) κS τ = κ (ev _ τ) := congrFun ((val (k + 1)).apply_symm_apply _) τ
  have hd : CS.d (k + 1) (k + 2) κS = 0 := by
    refine (val (k + 2)).injective (funext fun τ => ?_)
    rw [map_zero, val_d]
    refine (Finset.sum_congr rfl fun i _ => congrArg _ (hκS _)).trans (hκ (ev _ τ)
      ((TopCat.mem_smallSingularSubcomplex_iff X' W _).1 τ.2))
  have hq := TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι (𝟙_ (ModuleCat.{0} R)) R
    (𝟙_ (ModuleCat.{0} R)) (X := X') W hW hcov
  let f : ResidueTwo.Cochains R X' ⟶ CS :=
    SSet.cochainComplexMap (R := 𝟙_ (ModuleCat.{0} R)) (k := R) (M := 𝟙_ (ModuleCat.{0} R))
      (X'.smallSingularSubcomplex W).ι
  have hf : IsIso (HomologicalComplex.homologyMap f (k + 1)) := inferInstance
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap f (k + 1))).2
      (CS.homologyπ (k + 1) (CS.moduleCatCyclesMk κS (k + 2) (by simp) hd))
  obtain ⟨c, hc, rfl⟩ := ResidueTwo.exists_cls (R := R) (X := X') y
  obtain ⟨κ', rfl⟩ := scochain.surjective c
  have hfc : CS.d (k + 1) (k + 2) (f.f (k + 1) (scochain κ')) = 0 :=
    (HomologicalComplex.Hom.comm_apply f _ _ _).trans
      ((congrArg (f.f (k + 2)) hc).trans (map_zero (f.f (k + 2)).hom))
  have h1 := (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk f (scochain κ') (k + 2)
    (by simp) hc).symm.trans hy
  have h2 := (CS.moduleCat_homologyπ_eq_iff (n := k + 1) (CochainComplex.prev_nat_succ k) _ _).1
    h1.symm
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at h2
  obtain ⟨b, hb⟩ := h2
  let β (σ : C(ObSimplex (k + 1), X)) : R :=
    if h : ∃ i, Set.range σ ⊆ W i then
      val k b ⟨(X'.toSSetObjEquiv (op ⦋k⦌)).symm σ, hmem k σ h⟩ else 0
  have hβ (σ : C(ObSimplex (k + 1), X)) (h : ∃ i, Set.range σ ⊆ W i) :
      β σ = val k b ⟨(X'.toSSetObjEquiv (op ⦋k⦌)).symm σ, hmem k σ h⟩ := by
    unfold β
    rw [dite_eq_left h]
  refine ⟨κ', (SRepresents.scob_eq_zero ⟨hc, rfl⟩), β, fun σ hσ => ?_⟩
  let τ : S _⦋k + 1⦌ := ⟨(X'.toSSetObjEquiv (op ⦋k + 1⦌)).symm σ, hmem _ σ hσ⟩
  have h3 := congrFun (congrArg (val (k + 1)) hb) τ
  rw [map_sub, Pi.sub_apply, hκS, val_d] at h3
  have h4 : val (k + 1) (f.f (k + 1) (scochain κ')) τ = κ' σ :=
    (cochainValuesEquiv_chainComplexMap R (ModuleCat.of R R) _ _ _ _ _).trans
      (values_scochain κ' _)
  rw [h4] at h3
  refine (sub_eq_iff_eq_add'.1 h3.symm).trans (congrArg _ ?_)
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have hj : ∃ i, Set.range (σ.comp (simplexMap j.succAbove)) ⊆ W i :=
    ⟨hσ.choose, (Set.range_comp_subset_range (simplexMap j.succAbove) σ).trans hσ.choose_spec⟩
  exact (congrArg (val k b) (Subtype.ext rfl)).trans (hβ _ hj).symm

end Small

section RimSum

variable {R : Type*} [AddCommGroup R] {k l m : ℕ}

theorem layerFace_comp (h : l ≤ m) (h' : k ≤ m) (e : Fin l → Fin (m + 1)) (e' : Fin k → Fin l) :
    (layerFace h e).comp (simplexMap e') = layerFace h' (e ∘ e') :=
  ContinuousMap.ext fun p => Subtype.ext (StdSimplex.map_comp p e' e).symm

/-- **The value of a cochain on the boundary of the simplex**: the alternating sum of the values on
the facets. -/
def rimSum (c : C(ObSimplex k, Rim k) → R) : R :=
  ∑ j : Fin (k + 1), (-1 : ℤ) ^ j.val • c (Layer.facet j)

/-- The value of a coboundary is zero. -/
theorem rimSum_scob (b : C(ObSimplex k, Rim (k + 1)) → R) : rimSum (scob b) = 0 := by
  let t (a : Fin k → Fin (k + 2)) : R := b (layerFace (Nat.le_succ k) a)
  refine Eq.trans (sum_congr rfl fun j _ => congrArg _ ?_)
    (congrFun (coboundary_coboundary t) id)
  refine sum_congr rfl fun i _ => congrArg _ (congrArg b ?_)
  exact layerFace_comp le_rfl _ j.succAbove i.succAbove

end RimSum

section Retraction

variable {k : ℕ}

/-- The boundary of the simplex without the points at which all coordinates but the first are
equal: the barycentre of the facet opposite the first vertex, and this vertex. -/
def rimOpen (k : ℕ) : Set (Rim (k + 2)) :=
  {w | ∃ i j : Fin (k + 2), w.1.weights i.succ ≠ w.1.weights j.succ}

/-- The least of the coordinates but the first. -/
def rimMin (w : Rim (k + 2)) : ℝ :=
  univ.inf' univ_nonempty fun i : Fin (k + 2) => w.1.weights i.succ

theorem rimMin_le (w : Rim (k + 2)) (i : Fin (k + 2)) : rimMin w ≤ w.1.weights i.succ :=
  inf'_le _ (mem_univ i)

theorem continuous_rimMin : Continuous (rimMin (k := k)) :=
  Continuous.finset_inf'_apply _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i.succ).comp continuous_subtype_val

/-- The sum of the excesses over the least coordinate. -/
def rimExcess (w : Rim (k + 2)) : ℝ := ∑ i : Fin (k + 2), (w.1.weights i.succ - rimMin w)

theorem rimExcess_pos {w : Rim (k + 2)} (hw : w ∈ rimOpen k) : 0 < rimExcess w := by
  have h (i : Fin (k + 2)) : 0 ≤ w.1.weights i.succ - rimMin w := sub_nonneg.2 (rimMin_le w i)
  refine (sum_nonneg fun i _ => h i).lt_of_ne fun h0 => ?_
  obtain ⟨i, j, hij⟩ := hw
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => h i).1 h0.symm
  exact hij ((sub_eq_zero.1 (h1 i (mem_univ i))).trans (sub_eq_zero.1 (h1 j (mem_univ j))).symm)

/-- The point of the boundary of the facet with the coordinates `(wᵢ - m)/e`, where `m` is the least
coordinate and `e` the sum of the excesses. -/
def rimPoint (w : rimOpen k) : ObSimplex (k + 2) where
  weights := Finsupp.equivFunOnFinite.symm fun i : Fin (k + 2) =>
    (w.1.1.weights i.succ - rimMin w.1) / rimExcess w.1
  nonneg i := div_nonneg (sub_nonneg.2 (rimMin_le w.1 i)) (rimExcess_pos w.2).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ i : Fin (k + 2), (w.1.1.weights i.succ - rimMin w.1) / rimExcess w.1 = 1
    rw [← sum_div]
    exact div_self (rimExcess_pos w.2).ne'

theorem rimPoint_weights (w : rimOpen k) (i : Fin (k + 2)) : (rimPoint w).weights i =
    (w.1.1.weights i.succ - rimMin w.1) / rimExcess w.1 := rfl

theorem continuous_rimPoint : Continuous (rimPoint (k := k)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 2))).continuous_iff]
  have hc (i : Fin (k + 2)) : Continuous fun w : rimOpen k =>
      w.1.1.weights i.succ - rimMin w.1 :=
    ((StdSimplex.continuous_weights_apply ℝ i.succ).comp
      (continuous_subtype_val.comp continuous_subtype_val)).sub
        (continuous_rimMin.comp continuous_subtype_val)
  refine continuous_pi fun i => (hc i).div ?_ fun w => (rimExcess_pos w.2).ne'
  exact continuous_finsetSum _ fun i _ => hc i

theorem rimPoint_mem (w : rimOpen k) : (rimPoint w).weights.support.card ≤ k + 1 := by
  refine (mem_rim_iff _).2 ?_
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty
    fun i : Fin (k + 2) => w.1.1.weights i.succ
  refine ⟨i, ?_⟩
  rw [rimPoint_weights, show rimMin w.1 = _ from hi, sub_self, zero_div]

/-- **The retraction** onto the boundary of the facet opposite the first vertex. -/
def rimRetract : C(rimOpen k, Rim (k + 1)) :=
  ⟨fun w => ⟨rimPoint w, rimPoint_mem w⟩, continuous_rimPoint.subtype_mk _⟩

theorem weights_facet_zero_succ (p : ObSimplex (k + 2)) (i : Fin (k + 2)) :
    (Layer.facet (0 : Fin (k + 3)) p).1.weights i.succ = p.weights i := by
  change (p.map (0 : Fin (k + 3)).succAbove).weights i.succ = _
  rw [StdSimplex.weights_map, ← Fin.succAbove_zero]
  exact (Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _)

theorem weights_map_succAbove_self (p : ObSimplex k) (j : Fin (k + 1)) :
    (p.map j.succAbove).weights j = 0 := by
  rw [← Finsupp.notMem_support_iff, Layer.support_map]
  simp [Fin.succAbove_ne]

theorem facet_zero_mem_rimOpen (p : ObSimplex (k + 1)) (j : Fin (k + 2)) :
    Layer.facet (0 : Fin (k + 3)) (p.map j.succAbove) ∈ rimOpen k := by
  obtain ⟨i, hi⟩ := (p.map j.succAbove).support_weights_nonempty
  refine ⟨i, j, ?_⟩
  rw [weights_facet_zero_succ, weights_facet_zero_succ, weights_map_succAbove_self]
  exact Finsupp.mem_support_iff.1 hi

/-- The retraction is the identity on the boundary of the facet. -/
theorem rimRetract_facet (p : ObSimplex (k + 1)) (j : Fin (k + 2)) :
    rimRetract ⟨_, facet_zero_mem_rimOpen p j⟩ = Layer.facet j p := by
  have h0 : rimMin (Layer.facet (0 : Fin (k + 3)) (p.map j.succAbove)) = 0 := by
    refine le_antisymm ((rimMin_le _ j).trans ?_) (le_inf' _ _ fun i _ => StdSimplex.nonneg _ _)
    rw [weights_facet_zero_succ, weights_map_succAbove_self]
  have h1 : rimExcess (Layer.facet (0 : Fin (k + 3)) (p.map j.succAbove)) = 1 := by
    simp only [rimExcess, h0, sub_zero, weights_facet_zero_succ]
    exact StdSimplex.total_of_fintype _
  refine Subtype.ext (StdSimplex.ext (Finsupp.ext fun i => ?_))
  refine (rimPoint_weights _ i).trans ?_
  rw [h0, h1, sub_zero, div_one, weights_facet_zero_succ]
  rfl

end Retraction

/-- **A cocycle with nonzero value on the boundary of the simplex.** -/
theorem exists_rimSum_ne_zero (k : ℕ) :
    ∃ κ : C(ObSimplex (k + 1), Rim (k + 1)) → ZMod 2, scob κ = 0 ∧ rimSum κ ≠ 0 := by
  classical
  induction k with
  | zero =>
    let p₀ : ObSimplex 1 := StdSimplex.single 0
    refine ⟨fun σ => if (σ p₀).1.weights 0 = 0 then 0 else 1, funext fun σ => ?_, ?_⟩
    · -- the first coordinate is `0` or `1`, hence constant on a simplex
      have hval (w : Rim 1) : w.1.weights 0 = 0 ∨ w.1.weights 0 = 1 := by
        obtain ⟨i, hi⟩ := (mem_rim_iff w.1).1 w.2
        have ht := StdSimplex.total_of_fintype w.1
        rw [Fin.sum_univ_two] at ht
        match i, hi with
        | 0, h => exact Or.inl h
        | 1, h => exact Or.inr (by rwa [h, add_zero] at ht)
      let g (p : ObSimplex 2) : ℝ := (σ p).1.weights 0
      have hg : Continuous g := (StdSimplex.continuous_weights_apply ℝ 0).comp
        (continuous_subtype_val.comp σ.continuous)
      have hclopen : IsClopen {p | g p = 0} := by
        refine ⟨isClosed_eq hg continuous_const, ?_⟩
        rw [← isClosed_compl_iff]
        have : {p | g p = 0}ᶜ = {p | g p = 1} := by
          ext p
          change ¬ g p = 0 ↔ g p = 1
          rcases hval (σ p) with h | h
          · rw [show g p = 0 from h]
            simp
          · rw [show g p = 1 from h]
            simp
        rw [this]
        exact isClosed_eq hg continuous_const
      have hall (p p' : ObSimplex 2) : g p = 0 ↔ g p' = 0 := by
        rcases isClopen_iff.1 hclopen with h | h
        · exact iff_of_false (fun h' => (h ▸ h' : p ∈ (∅ : Set _))) fun h' =>
            (h ▸ h' : p' ∈ (∅ : Set _))
        · exact iff_of_true (h ▸ Set.mem_univ p : p ∈ {p | g p = 0})
            (h ▸ Set.mem_univ p' : p' ∈ {p | g p = 0})
      rw [scob, Fin.sum_univ_two]
      have h := hall (simplexMap (0 : Fin 2).succAbove p₀) (simplexMap (1 : Fin 2).succAbove p₀)
      change ((-1 : ℤ) ^ 0 • if g (simplexMap (0 : Fin 2).succAbove p₀) = 0 then (0 : ZMod 2)
        else 1) + ((-1 : ℤ) ^ 1 • if g (simplexMap (1 : Fin 2).succAbove p₀) = 0 then (0 : ZMod 2)
        else 1) = 0
      rw [if_congr h rfl rfl]
      split_ifs <;> decide
    · rw [rimSum, Fin.sum_univ_two]
      have h0 : (Layer.facet (0 : Fin 2) p₀).1.weights 0 = 0 := weights_map_succAbove_self p₀ 0
      have h1 : (Layer.facet (1 : Fin 2) p₀).1.weights 0 ≠ 0 := by
        have h2 : (Layer.facet (1 : Fin 2) p₀).1.weights 1 = 0 := weights_map_succAbove_self p₀ 1
        have ht := StdSimplex.total_of_fintype (Layer.facet (1 : Fin 2) p₀).1
        rw [Fin.sum_univ_two, h2, add_zero] at ht
        rw [ht]
        exact one_ne_zero
      rw [ite_eq_left h0, ite_eq_right h1]
      decide
  | succ k ih =>
    obtain ⟨κ, hκ, h1⟩ := ih
    -- the pullback under the retraction, extended by zero
    let α (σ : C(ObSimplex (k + 1), Rim (k + 2))) : ZMod 2 :=
      if h : ∀ p, σ p ∈ rimOpen k then
        κ (rimRetract.comp ⟨fun p => ⟨σ p, h p⟩, σ.continuous.subtype_mk _⟩) else 0
    have hα (σ : C(ObSimplex (k + 1), Rim (k + 2))) (h : ∀ p, σ p ∈ rimOpen k) :
        α σ = κ (rimRetract.comp ⟨fun p => ⟨σ p, h p⟩, σ.continuous.subtype_mk _⟩) :=
      dite_eq_left h
    have hαc (σ : C(ObSimplex (k + 2), Rim (k + 2))) (h : ∀ p, σ p ∈ rimOpen k) :
        scob α σ = 0 := by
      refine Eq.trans (sum_congr rfl fun j _ => congrArg _ (hα _ fun p => h _)) (congrFun hκ
        (rimRetract.comp ⟨fun p => ⟨σ p, h p⟩, σ.continuous.subtype_mk _⟩))
    -- the open covering
    let U : Set (Rim (k + 2)) := {w | 0 < w.1.weights 0} ∪ rimOpen k
    let V : Set (Rim (k + 2)) := {w | ∃ i : Fin (k + 2), w.1.weights i.succ ≠ 0}
    have hc (i : Fin (k + 3)) : Continuous fun w : Rim (k + 2) => w.1.weights i :=
      (StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val
    have hW : IsOpen (rimOpen k) := by
      have : rimOpen k = ⋃ i : Fin (k + 2), ⋃ j : Fin (k + 2),
          {w | w.1.weights i.succ ≠ w.1.weights j.succ} := by ext; simp [rimOpen]
      rw [this]
      exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_ne_fun (hc _) (hc _)
    have hU : IsOpen U := (isOpen_lt continuous_const (hc 0)).union hW
    have hV : IsOpen V := by
      have : V = ⋃ i : Fin (k + 2), {w | w.1.weights i.succ ≠ 0} := by ext; simp [V]
      rw [this]
      exact isOpen_iUnion fun i => isOpen_ne_fun (hc _) continuous_const
    have hcov : ⋃ i, (![U, V] : Fin 2 → Set (Rim (k + 2))) i = Set.univ := by
      refine Set.eq_univ_of_forall fun w => ?_
      by_cases h : w ∈ V
      · exact Set.mem_iUnion.2 ⟨1, h⟩
      · refine Set.mem_iUnion.2 ⟨0, Or.inl ?_⟩
        have h' (i : Fin (k + 2)) : w.1.weights i.succ = 0 := by
          by_contra hi
          exact h ⟨i, hi⟩
        have ht := StdSimplex.total_of_fintype w.1
        rw [Fin.sum_univ_succ, sum_eq_zero fun i _ => h' i, add_zero] at ht
        exact one_pos.trans_eq ht.symm
    have hUV (w : Rim (k + 2)) (h : w ∈ U) (h' : w ∈ V) : w ∈ rimOpen k := by
      rcases h with h | h
      · obtain ⟨i, hi⟩ := h'
        obtain ⟨j, hj⟩ := (mem_rim_iff w.1).1 w.2
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h0 : j = 0 => by
          rw [h0] at hj
          exact h.ne' hj)
        exact ⟨i, j, by rwa [hj]⟩
      · exact h
    -- the coboundary on the simplices in `V`, extended by zero
    let c (σ : C(ObSimplex (k + 2), Rim (k + 2))) : ZMod 2 :=
      if ∀ p, σ p ∈ V then scob α σ else 0
    have hcV (σ : C(ObSimplex (k + 2), Rim (k + 2))) (h : ∀ p, σ p ∈ V) : c σ = scob α σ :=
      ite_eq_left h
    have hcU (σ : C(ObSimplex (k + 2), Rim (k + 2))) (h : ∀ p, σ p ∈ U) : c σ = 0 := by
      by_cases h' : ∀ p, σ p ∈ V
      · rw [hcV σ h', hαc σ fun p => hUV _ (h p) (h' p)]
      · exact ite_eq_right h'
    obtain ⟨c', hc', β, hβ⟩ := exists_cocycle_of_small ![U, V]
      (Fin.forall_fin_two.2 ⟨hU, hV⟩) hcov c fun σ hσ => by
        obtain ⟨i, hi⟩ := hσ
        have hi' (p) : σ p ∈ (![U, V] : Fin 2 → Set (Rim (k + 2))) i := hi ⟨p, rfl⟩
        match i, hi' with
        | 0, h => exact sum_eq_zero fun j _ => by rw [hcU _ fun p => h _, smul_zero]
        | 1, h =>
          refine Eq.trans (sum_congr rfl fun j _ => ?_) (congrFun (scob_scob α) σ)
          rw [hcV _ fun p => h _]
    refine ⟨c', hc', fun h => h1 ?_⟩
    have h0V (p) : Layer.facet (0 : Fin (k + 3)) p ∈ V := by
      obtain ⟨i, hi⟩ := p.support_weights_nonempty
      exact ⟨i, by rw [weights_facet_zero_succ]; exact Finsupp.mem_support_iff.1 hi⟩
    have hsU (j : Fin (k + 2)) (p) : Layer.facet j.succ p ∈ U := by
      by_cases h0 : 0 < (Layer.facet j.succ p).1.weights 0
      · exact Or.inl h0
      · obtain ⟨i, hi⟩ := (Layer.facet j.succ p).1.support_weights_nonempty
        have hi' := Finsupp.mem_support_iff.1 hi
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun h : i = 0 => by
          rw [h] at hi'
          exact h0 ((StdSimplex.nonneg _ _).lt_of_ne' hi'))
        refine Or.inr ⟨i, j, ?_⟩
        rwa [show (Layer.facet j.succ p).1.weights j.succ = 0 from
          weights_map_succAbove_self p j.succ]
    have hsum : rimSum c = 0 := by
      have h2 : rimSum c = rimSum c' + rimSum (scob β) := by
        rw [rimSum, rimSum, rimSum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [← smul_add, hβ]
        refine Fin.cases ⟨1, ?_⟩ (fun j => ⟨0, ?_⟩) j
        · rintro _ ⟨p, rfl⟩
          exact h0V p
        · rintro _ ⟨p, rfl⟩
          exact hsU j p
      rw [h2, h, rimSum_scob, add_zero]
    rw [rimSum, Fin.sum_univ_succ, sum_eq_zero fun j _ => by rw [hcU _ (hsU j), smul_zero],
      add_zero, Fin.val_zero, pow_zero, one_smul, hcV _ h0V] at hsum
    refine Eq.trans (sum_congr rfl fun j _ => congrArg _ ?_) hsum
    rw [hα _ fun p => facet_zero_mem_rimOpen p j]
    exact congrArg κ (ContinuousMap.ext fun p => (rimRetract_facet p j).symm)

end TopComb.NerveMaps
