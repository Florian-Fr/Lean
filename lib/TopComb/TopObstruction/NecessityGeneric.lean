module

public import TopComb.AKS.Extension
public import TopComb.Basic.ProbabilitySimplex
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# Generic straight homotopies between equivariant maps

A finite group `G` acts on a finite vertex set `U` and linearly on a real vector space `V` through
`ρ`. Let `K` be an invariant complex on `U` and `L` an invariant subcomplex such that the action is
free on the faces outside `L` (`RelFreeCx G K L`). Two equivariant maps `Φ, g : |K| → V` can be
replaced by arbitrarily close ones for which the segments from `Φ q` to `g q` avoid `0` for all
points `q` of the faces with fewer than `dim V` vertices (`exists_generic_homotopy`), if this holds
on `|L|`, `Φ` has no zeros on the faces with at most `dim V` vertices and `g` has none at all.

* `exists_differentiable_equivariant_approx`: approximation by differentiable equivariant maps;
* `pert ρ K L z q`: the perturbation `∑_{c ∈ K ∖ L} (∏_{u ∈ c} q u) • ∑_h ρ h (z (h⁻¹ • c))`,
  equivariant in `q` for every family `z` of vectors indexed by the faces, and zero on `|L|`;
* `exists_small_generic`: for generic `z` the segments from `Φ q` to `g q + pert z q` avoid `0` on
  the faces outside `L` with fewer than `dim V` vertices.

The exceptional families `z` for one face with `k` vertices are the image of a differentiable map
from a space whose dimension is `dim V - k` less than the dimension of the space of all families,
so their complement is dense (`dimH_image_le`).
-/

noncomputable section

open Finset Metric Set Topology

namespace TopComb.TopObstruction

open AKS (pAct fAct)

variable {G : Type*} [Group G] {U : Type*} [MulAction G U]

/-- An invariant complex `K` of nonempty faces and an invariant subcomplex `L` such that the action
is free on the faces outside `L`. -/
structure RelFreeCx (G : Type*) [Group G] {U : Type*} [MulAction G U] (K L : Set (Finset U)) :
    Prop where
  nonempty : ∀ c ∈ K, c.Nonempty
  down : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K
  inv : ∀ (g : G), ∀ c ∈ K, fAct g c ∈ K
  left_subset : L ⊆ K
  left_down : ∀ c ∈ L, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ L
  left_inv : ∀ (g : G), ∀ c ∈ L, fAct g c ∈ L
  free : ∀ (g : G), ∀ c ∈ K, c ∉ L → fAct g c = c → g = 1

/-- The absolute case: a free complex and the empty subcomplex. -/
theorem _root_.TopComb.AKS.FreeCx.relFreeCx {K : Set (Finset U)} (hK : AKS.FreeCx G K) :
    RelFreeCx G K ∅ where
  nonempty := hK.nonempty
  down := hK.down
  inv := hK.inv
  left_subset := Set.empty_subset _
  left_down _ h := absurd h (Set.notMem_empty _)
  left_inv _ _ h := absurd h (Set.notMem_empty _)
  free g c hc _ := hK.free g c hc

variable [Fintype U] {K L : Set (Finset U)}

/-- The realization of the faces with at most `n` vertices is compact. -/
theorem isCompact_realization_skel (hne : ∀ c ∈ K, c.Nonempty)
    (hdown : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K) (n : ℕ) :
    IsCompact (Realization (AKS.skel K n)) := by
  have hf : AKS.FreeCx (⊥ : Subgroup (Equiv.Perm U)) K :=
    { nonempty := hne
      down := hdown
      inv := fun g c hc => by rw [Subsingleton.elim g 1, AKS.fAct_one]; exact hc
      free := fun g c _ _ => Subsingleton.elim g 1 }
  exact (compact_simplex U).of_isClosed_subset (AKS.isClosed_realization_skel hf n)
    fun p hp => ⟨hp.1, hp.2.1⟩

theorem isCompact_realization (hne : ∀ c ∈ K, c.Nonempty)
    (hdown : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K) :
    IsCompact (Realization K) := by
  rw [← AKS.realization_skel_card]
  exact isCompact_realization_skel hne hdown _

theorem pAct_mem_realization (hinv : ∀ (g : G), ∀ c ∈ K, fAct g c ∈ K) (g : G) {p : U → ℝ}
    (hp : p ∈ Realization K) : pAct g p ∈ Realization K :=
  ⟨fun _ => hp.1 _, by rw [AKS.sum_pAct]; exact hp.2.1, by
    rw [AKS.supp_pAct]; exact hinv g _ hp.2.2⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem differentiable_pAct (g : G) : Differentiable ℝ (pAct g : (U → ℝ) → U → ℝ) :=
  differentiable_pi.2 fun _ => differentiable_apply _

/-! ## Differentiable approximation -/

/-- **Equivariant approximation**: an equivariant continuous map on a compact invariant set is
uniformly close to the restriction of a differentiable equivariant map. -/
theorem exists_differentiable_equivariant_approx [Fintype G] [FiniteDimensional ℝ V]
    (ρ : G →* (V ≃L[ℝ] V)) {S : Set (U → ℝ)} (hS : IsCompact S)
    (hinv : ∀ g : G, ∀ q ∈ S, pAct g q ∈ S) {f : (U → ℝ) → V} (hf : ContinuousOn f S)
    (hfe : ∀ g : G, ∀ q ∈ S, f (pAct g q) = ρ g (f q)) {η : ℝ} (hη : 0 < η) :
    ∃ f' : (U → ℝ) → V, Differentiable ℝ f' ∧ (∀ (g : G) q, f' (pAct g q) = ρ g (f' q)) ∧
      ∀ q ∈ S, ‖f' q - f q‖ < η := by
  classical
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hS.isClosed
    (⟨S.domRestrict f, hf.domRestrict⟩ : C(S, V))
  have hFf : ∀ q ∈ S, F q = f q := fun q hq => DFunLike.congr_fun hF ⟨q, hq⟩
  set M : ℝ := ∑ g : G, ‖(ρ g : V →L[ℝ] V)‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun g _ => norm_nonneg _
  have hη' : 0 < η / (M + 1) := by positivity
  obtain ⟨h, hh, hhF⟩ : ∃ h : (U → ℝ) → V, Differentiable ℝ h ∧
      ∀ q ∈ S, dist (h q) (F q) < η / (M + 1) := by
    have hd := ContinuousMap.dense_setOfPred_contDiff (E := U → ℝ) (F := V) F
    rw [mem_closure_iff_nhds_basis
      (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)] at hd
    obtain ⟨h, hh, hh'⟩ := hd (S, η / (M + 1)) ⟨hS, hη'⟩
    have hh2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := hh
    exact ⟨h, hh2.differentiable (by simp), hh'⟩
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨fun q => ∑ g : G, (Fintype.card G : ℝ)⁻¹ • ρ g (h (pAct g⁻¹ q)), ?_, ?_, ?_⟩
  · refine Differentiable.fun_sum fun g _ => ?_
    exact ((ρ g : V →L[ℝ] V).differentiable.comp
      (hh.comp (differentiable_pAct g⁻¹))).const_smul _
  · intro k q
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => ?_).symm
    rw [Equiv.coe_mulLeft, map_mul, ← AKS.pAct_mul, mul_inv_rev, inv_mul_cancel_right, map_smul]
    rfl
  · intro q hq
    have h1 : f q = ∑ g : G, (Fintype.card G : ℝ)⁻¹ • ρ g (f (pAct g⁻¹ q)) := by
      have : ∀ g : G, ρ g (f (pAct g⁻¹ q)) = f q := by
        intro g
        rw [← hfe g _ (hinv _ q hq), ← AKS.pAct_mul, mul_inv_cancel, AKS.pAct_one]
      simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [mul_inv_cancel₀ hcard.ne', one_smul]
    rw [h1, ← Finset.sum_sub_distrib, ← mem_ball_zero_iff]
    simp only [← smul_sub]
    refine (convex_ball (0 : V) η).sum_mem (fun _ _ => (inv_pos.2 hcard).le) ?_ fun g _ => ?_
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    · rw [mem_ball_zero_iff, ← map_sub]
      have h2 : ‖h (pAct g⁻¹ q) - f (pAct g⁻¹ q)‖ < η / (M + 1) := by
        have := hhF _ (hinv g⁻¹ q hq)
        rwa [hFf _ (hinv g⁻¹ q hq), dist_eq_norm] at this
      have h3 : ‖(ρ g : V →L[ℝ] V)‖ ≤ M :=
        Finset.single_le_sum (f := fun g : G => ‖(ρ g : V →L[ℝ] V)‖)
          (fun g _ => norm_nonneg _) (mem_univ g)
      calc ‖ρ g (h (pAct g⁻¹ q) - f (pAct g⁻¹ q))‖
          ≤ ‖(ρ g : V →L[ℝ] V)‖ * ‖h (pAct g⁻¹ q) - f (pAct g⁻¹ q)‖ :=
            (ρ g : V →L[ℝ] V).le_opNorm _
        _ ≤ M * (η / (M + 1)) := by gcongr
        _ < η := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith

/-! ## The equivariant perturbation -/

variable [Fintype G]

open scoped Classical in
/-- The equivariant perturbation of a family `z` of vectors indexed by the faces. -/
def pert (ρ : G →* (V ≃L[ℝ] V)) (K L : Set (Finset U)) (z : Finset U → V) (q : U → ℝ) : V :=
  ∑ c : Finset U, if c ∈ K ∧ c ∉ L then (∏ u ∈ c, q u) • ∑ g : G, ρ g (z (fAct g⁻¹ c)) else 0

theorem pert_add (ρ : G →* (V ≃L[ℝ] V)) (z z' : Finset U → V) (q : U → ℝ) :
    pert ρ K L (z + z') q = pert ρ K L z q + pert ρ K L z' q := by
  classical
  simp only [pert, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, smul_add]
  · rw [add_zero]

theorem pert_zero (ρ : G →* (V ≃L[ℝ] V)) (q : U → ℝ) : pert ρ K L 0 q = 0 := by
  simp [pert]

theorem pert_pAct (hK : RelFreeCx G K L) (ρ : G →* (V ≃L[ℝ] V)) (z : Finset U → V) (k : G)
    (q : U → ℝ) : pert ρ K L z (pAct k q) = ρ k (pert ρ K L z q) := by
  classical
  have hmem : ∀ (S : Set (Finset U)), (∀ (g : G), ∀ c ∈ S, fAct g c ∈ S) → ∀ c,
      fAct k c ∈ S ↔ c ∈ S := fun S hS c =>
    ⟨fun h => by simpa [AKS.fAct_inv_fAct] using hS k⁻¹ _ h, hS k c⟩
  let ek : Finset U ≃ Finset U := ⟨fAct k, fAct k⁻¹, AKS.fAct_inv_fAct k, fun c => by
    rw [← AKS.fAct_mul, mul_inv_cancel, AKS.fAct_one]⟩
  rw [pert, pert, map_sum]
  refine (Fintype.sum_equiv ek _ _ fun c => ?_).symm
  change _ = if fAct k c ∈ K ∧ fAct k c ∉ L then _ else _
  rw [hmem K hK.inv, hmem L hK.left_inv]
  split_ifs
  · have h1 : ∏ u ∈ fAct k c, pAct k q u = ∏ u ∈ c, q u := by
      rw [fAct, Finset.prod_map]
      simp [pAct]
    change _ = (∏ u ∈ fAct k c, pAct k q u) • _
    rw [h1, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => ?_
    change _ = ρ (k * g) (z (fAct (k * g)⁻¹ (fAct k c)))
    rw [← AKS.fAct_mul, mul_inv_rev, inv_mul_cancel_right, map_mul]
    rfl
  · rw [map_zero]

/-- The perturbation vanishes on `|L|`. -/
theorem pert_eq_zero_of_mem (hK : RelFreeCx G K L) (ρ : G →* (V ≃L[ℝ] V)) (z : Finset U → V)
    {q : U → ℝ} (hq : q ∈ Realization L) : pert ρ K L z q = 0 := by
  classical
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · obtain ⟨u, hu, hqu⟩ : ∃ u ∈ c, q u = 0 := by
      by_contra! h
      exact hc.2 (hK.left_down _ hq.2.2 c (fun u hu => mem_supp.2 (h u hu))
        (hK.nonempty c hc.1))
    rw [Finset.prod_eq_zero hu hqu, zero_smul]
  · rfl

/-- At a point in the interior of a face `τ` outside `L`, the vector of `τ` enters the
perturbation with the coefficient `∏_{u ∈ τ} q u`. -/
theorem pert_eq_add [DecidableEq U] (hK : RelFreeCx G K L) (ρ : G →* (V ≃L[ℝ] V))
    (z : Finset U → V) {q : U → ℝ} (hqK : supp q ∈ K) (hqL : supp q ∉ L) :
    pert ρ K L z q = pert ρ K L (Function.update z (supp q) 0) q +
      (∏ u ∈ supp q, q u) • z (supp q) := by
  classical
  have hz : z = Function.update z (supp q) 0 + Pi.single (supp q) (z (supp q)) := by
    funext c
    by_cases hc : c = supp q
    · subst hc; simp
    · simp [hc]
  conv_lhs => rw [hz]
  rw [pert_add]
  congr 1
  rw [pert, Finset.sum_eq_single (supp q)]
  · rw [ite_eq_left ⟨hqK, hqL⟩, Finset.sum_eq_single 1]
    · simp only [inv_one, AKS.fAct_one, Pi.single_eq_same, map_one]
      rfl
    · intro g _ hg
      rw [Pi.single_eq_of_ne, map_zero]
      intro h
      exact hg (inv_eq_one.1 (hK.free _ _ hqK hqL h))
    · simp
  · intro c _ hc
    split_ifs
    · by_cases hsub : c ⊆ supp q
      · rw [Finset.sum_eq_zero, smul_zero]
        intro g _
        rw [Pi.single_eq_of_ne, map_zero]
        intro h
        refine hc (Finset.eq_of_subset_of_card_le hsub ?_)
        rw [← h, AKS.card_fAct]
      · obtain ⟨u, hu, hqu⟩ := Finset.not_subset.1 hsub
        rw [Finset.prod_eq_zero hu (by simpa [mem_supp] using hqu), zero_smul]
    · rfl
  · simp

theorem differentiable_pert (ρ : G →* (V ≃L[ℝ] V)) :
    Differentiable ℝ fun p : (Finset U → V) × (U → ℝ) => pert ρ K L p.1 p.2 := by
  classical
  refine Differentiable.fun_sum fun c _ => ?_
  split_ifs
  · fun_prop
  · exact differentiable_const _

/-! ## Generic families -/

/-- The point with the coordinates `a u` for `u ≠ u₀` and with coordinate sum `1`. (The value
`a u₀` is used as the time of a homotopy.) -/
private def facePt [DecidableEq U] (u₀ : U) (a : U → ℝ) : U → ℝ :=
  fun u => if u = u₀ then 1 - (∑ w, a w - a u₀) else a u

private theorem differentiable_facePt [DecidableEq U] (u₀ : U) :
    Differentiable ℝ (facePt u₀ : (U → ℝ) → U → ℝ) := by
  refine differentiable_pi.2 fun u => ?_
  unfold facePt
  split_ifs <;> fun_prop

private theorem facePt_update [DecidableEq U] (u₀ : U) (t : ℝ) {q : U → ℝ} (hq : ∑ u, q u = 1) :
    facePt u₀ (Function.update q u₀ t) = q := by
  funext u
  by_cases hu : u = u₀
  · subst hu
    have h1 : ∑ w, Function.update q u t w = t + ∑ w ∈ univ.erase u, q w := by
      rw [← Finset.add_sum_erase _ _ (mem_univ u), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun w hw =>
        Function.update_of_ne (Finset.ne_of_mem_erase hw) _ _
    rw [← Finset.add_sum_erase _ _ (mem_univ u)] at hq
    simp only [facePt, ite_true, h1, Function.update_self]
    linarith
  · simp [facePt, hu]

/-- The families `z` for which the straight homotopy to the perturbed map has a zero in the
interior of the face `τ` at a time `t ≠ 0`. -/
def badFamilies (ρ : G →* (V ≃L[ℝ] V)) (K L : Set (Finset U)) (Φ g : (U → ℝ) → V)
    (τ : Finset U) : Set (Finset U → V) :=
  {z | ∃ q : U → ℝ, supp q = τ ∧ ∑ u, q u = 1 ∧ ∃ t : ℝ, t ≠ 0 ∧
    (1 - t) • Φ q + t • (g q + pert ρ K L z q) = 0}

private theorem differentiableOn_solve [DecidableEq U] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : G →* (V ≃L[ℝ] V)) {Φ g : (U → ℝ) → V} (hΦ : Differentiable ℝ Φ)
    (hg : Differentiable ℝ g) (τ : Finset U) {t : E → ℝ} {q : E → U → ℝ} {w : E → Finset U → V}
    (ht : Differentiable ℝ t) (hq : Differentiable ℝ q) (hw : Differentiable ℝ w) :
    DifferentiableOn ℝ (fun p => w p - Pi.single τ ((t p * ∏ u ∈ τ, q p u)⁻¹ •
      ((1 - t p) • Φ (q p) + t p • (g (q p) + pert ρ K L (w p) (q p)))))
      {p | t p * ∏ u ∈ τ, q p u ≠ 0} := by
  have hqu : ∀ u, Differentiable ℝ fun p => q p u := differentiable_pi.1 hq
  have hprod : Differentiable ℝ fun p => t p * ∏ u ∈ τ, q p u := by fun_prop
  have h0 : Differentiable ℝ fun p => pert ρ K L (w p) (q p) :=
    Differentiable.comp (g := fun p : (Finset U → V) × (U → ℝ) => pert ρ K L p.1 p.2)
      (differentiable_pert ρ) (hw.prodMk hq)
  have h1 : Differentiable ℝ fun p => (1 - t p) • Φ (q p) +
      t p • (g (q p) + pert ρ K L (w p) (q p)) :=
    (((differentiable_const (1 : ℝ)).sub ht).smul (hΦ.comp hq)).add
      (ht.smul ((hg.comp hq).add h0))
  have hv := (hprod.differentiableOn.inv fun p (hp : p ∈ {p | t p * ∏ u ∈ τ, q p u ≠ 0}) =>
    hp).smul h1.differentiableOn
  exact hw.differentiableOn.sub ((ContinuousLinearMap.single ℝ (fun _ : Finset U => V)
    τ).differentiable.comp_differentiableOn hv)

/-- **Dimension of the exceptional families** for a face with fewer than `dim V` vertices. -/
theorem dimH_badFamilies_lt [FiniteDimensional ℝ V] (hK : RelFreeCx G K L)
    (ρ : G →* (V ≃L[ℝ] V)) {Φ g : (U → ℝ) → V} (hΦ : Differentiable ℝ Φ) (hg : Differentiable ℝ g)
    {τ : Finset U} (hτK : τ ∈ K) (hτL : τ ∉ L) (hcard : τ.card < Module.finrank ℝ V) :
    dimH (badFamilies ρ K L Φ g τ) < Module.finrank ℝ (Finset U → V) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hK.nonempty τ hτK
  let W : Submodule ℝ (Finset U → V) := LinearMap.ker (LinearMap.proj τ)
  -- extension by zero from `τ`
  let ι : (τ → ℝ) → U → ℝ := fun a u => if h : u ∈ τ then a ⟨u, h⟩ else 0
  have hι : Differentiable ℝ ι := by
    refine differentiable_pi.2 fun u => ?_
    by_cases h : u ∈ τ
    · simpa only [ι, dite_eq_left h] using differentiable_apply (𝕜 := ℝ) (⟨u, h⟩ : τ)
    · simpa only [ι, dite_eq_right h] using differentiable_const (𝕜 := ℝ) (0 : ℝ)
  let q : (τ → ℝ) × W → U → ℝ := fun p => facePt u₀ (ι p.1)
  have hq : Differentiable ℝ q :=
    (differentiable_facePt u₀).comp (hι.comp differentiable_fst)
  let t : (τ → ℝ) × W → ℝ := fun p => ι p.1 u₀
  have ht : Differentiable ℝ t :=
    (differentiable_apply u₀).comp (hι.comp differentiable_fst)
  have hw : Differentiable ℝ fun p : (τ → ℝ) × W => (p.2 : Finset U → V) :=
    W.subtypeL.differentiable.comp differentiable_snd
  let v : (τ → ℝ) × W → V := fun p => (t p * ∏ u ∈ τ, q p u)⁻¹ •
    ((1 - t p) • Φ (q p) + t p • (g (q p) + pert ρ K L p.2 (q p)))
  let F : (τ → ℝ) × W → Finset U → V := fun p => (p.2 : Finset U → V) - Pi.single τ (v p)
  let s : Set ((τ → ℝ) × W) := {p | t p * ∏ u ∈ τ, q p u ≠ 0}
  have hF : DifferentiableOn ℝ F s := differentiableOn_solve ρ hΦ hg τ ht hq hw
  have hsub : badFamilies ρ K L Φ g τ ⊆ F '' s := by
    rintro z ⟨q₀, hsupp, hsum, t₀, ht₀, h0⟩
    have hq0 : ∀ u, u ∉ τ → q₀ u = 0 := fun u hu => by
      by_contra h
      exact hu (hsupp ▸ mem_supp.2 h)
    have hP : ∏ u ∈ τ, q₀ u ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun u hu => mem_supp.1 (hsupp.symm ▸ hu)
    let p : (τ → ℝ) × W := (fun u => Function.update q₀ u₀ t₀ u,
      ⟨Function.update z τ 0, by simp [W, LinearMap.mem_ker]⟩)
    have hιp : ι p.1 = Function.update q₀ u₀ t₀ := by
      funext u
      by_cases hu : u ∈ τ
      · simp [ι, p, hu]
      · have : u ≠ u₀ := fun h => hu (h ▸ hu₀)
        simp [ι, hu, this, hq0 u hu]
    have hqp : q p = q₀ := by
      simp only [q, hιp, facePt_update u₀ t₀ hsum]
    have htp : t p = t₀ := by simp only [t, hιp, Function.update_self]
    refine ⟨p, ?_, ?_⟩
    · simp only [s, Set.mem_ofPred_eq, hqp, htp]
      exact mul_ne_zero ht₀ hP
    · have hadd := pert_eq_add hK ρ z (q := q₀) (hsupp.symm ▸ hτK) (hsupp.symm ▸ hτL)
      rw [hsupp] at hadd
      have hvp : v p = -z τ := by
        simp only [v, hqp, htp]
        rw [inv_smul_eq_iff₀ (mul_ne_zero ht₀ hP)]
        rw [hadd] at h0
        change (1 - t₀) • Φ q₀ + t₀ • (g q₀ + pert ρ K L (Function.update z τ 0) q₀) = _
        rw [← sub_eq_zero]
        refine Eq.trans ?_ h0
        module
      funext c
      simp only [F, hvp, Pi.sub_apply]
      by_cases hc : c = τ
      · subst hc; simp [p]
      · simp [p, hc]
  have hdim : Module.finrank ℝ ((τ → ℝ) × W) < Module.finrank ℝ (Finset U → V) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj τ : (Finset U → V) →ₗ[ℝ] V)
    rw [LinearMap.range_eq_top.2 (LinearMap.proj_surjective τ), finrank_top] at h1
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    change τ.card + Module.finrank ℝ (LinearMap.ker _) < _
    omega
  calc dimH (badFamilies ρ K L Φ g τ) ≤ dimH (F '' s) := dimH_mono hsub
    _ ≤ dimH s := hF.dimH_image_le
    _ ≤ dimH (univ : Set ((τ → ℝ) × W)) := dimH_mono (Set.subset_univ _)
    _ = Module.finrank ℝ ((τ → ℝ) × W) := Real.dimH_univ_eq_finrank _
    _ < _ := by exact_mod_cast hdim

/-- **Generic families**: in every neighbourhood of `0` there is a family `z` for which the
segments from `Φ q` to `g q + pert z q`, without the starting point, avoid `0` for all points `q`
of the faces outside `L` with fewer than `dim V` vertices. -/
theorem exists_small_generic [FiniteDimensional ℝ V] (hK : RelFreeCx G K L)
    (ρ : G →* (V ≃L[ℝ] V)) {Φ g : (U → ℝ) → V} (hΦ : Differentiable ℝ Φ) (hg : Differentiable ℝ g)
    {N : Set (Finset U → V)} (hN : N ∈ 𝓝 0) :
    ∃ z ∈ N, ∀ q : U → ℝ, ∑ u, q u = 1 → supp q ∈ K → supp q ∉ L →
      (supp q).card < Module.finrank ℝ V → ∀ t : ℝ, t ≠ 0 →
        (1 - t) • Φ q + t • (g q + pert ρ K L z q) ≠ 0 := by
  classical
  let T : Finset (Finset U) :=
    univ.filter fun τ => τ ∈ K ∧ τ ∉ L ∧ τ.card < Module.finrank ℝ V
  have hT' : ∀ q : U → ℝ, supp q ∈ K → supp q ∉ L →
      (supp q).card < Module.finrank ℝ V → supp q ∈ T := fun q hqK hqL hcard =>
    Finset.mem_filter.2 ⟨mem_univ _, hqK, hqL, hcard⟩
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨0, mem_of_mem_nhds hN, fun q _ hqK hqL hcard => ?_⟩
    exact absurd (hT ▸ hT' q hqK hqL hcard) (Finset.notMem_empty _)
  have hdim : dimH (⋃ τ ∈ (T : Set (Finset U)), badFamilies ρ K L Φ g τ) <
      Module.finrank ℝ (Finset U → V) := by
    have h : ∀ τ ∈ T, dimH (badFamilies ρ K L Φ g τ) < Module.finrank ℝ (Finset U → V) := by
      intro τ hτ
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hτ).2
      exact dimH_badFamilies_lt hK ρ hΦ hg h1 h2 h3
    obtain ⟨τ, hτ⟩ := hT
    have hbot : (⊥ : ENNReal) < Module.finrank ℝ (Finset U → V) := bot_le.trans_lt (h τ hτ)
    rw [dimH_bUnion T.countable_toSet]
    simp only [Finset.mem_coe]
    rw [← Finset.sup_eq_iSup]
    exact (Finset.sup_lt_iff hbot).2 h
  obtain ⟨z, hz, hzN⟩ := (dense_compl_of_dimH_lt_finrank hdim).inter_nhds_nonempty hN
  refine ⟨z, hzN, fun q hq hqK hqL hcard t ht h0 => hz ?_⟩
  exact Set.mem_biUnion (hT' q hqK hqL hcard)
    ⟨q, rfl, hq, t, ht, h0⟩

/-- **Generic straight homotopies.** Let `Φ, g : |K| → V` be equivariant, `Φ` without zeros on the
faces with at most `dim V` vertices, `g` without zeros, and let the segments from `Φ q` to `g q`
avoid `0` for `q ∈ |L|`. Then there are equivariant maps `Φ'` and `g'` such that `Φ'` is closer
to `Φ` than `0` on the faces with at most `dim V` vertices, `g'` has no zeros on `|K|`, and the
segments from `Φ' q` to `g' q` avoid `0` for `q` in `|L|` or in a face with fewer than `dim V`
vertices. -/
theorem exists_generic_homotopy [FiniteDimensional ℝ V] (hK : RelFreeCx G K L)
    (ρ : G →* (V ≃L[ℝ] V)) {Φ g : (U → ℝ) → V} (hΦ : ContinuousOn Φ (Realization K))
    (hg : ContinuousOn g (Realization K))
    (hΦe : ∀ h : G, ∀ q ∈ Realization K, Φ (pAct h q) = ρ h (Φ q))
    (hge : ∀ h : G, ∀ q ∈ Realization K, g (pAct h q) = ρ h (g q))
    (hΦ0 : ∀ q ∈ Realization K, (supp q).card ≤ Module.finrank ℝ V → Φ q ≠ 0)
    (hg0 : ∀ q ∈ Realization K, g q ≠ 0)
    (hL : ∀ q ∈ Realization L, (0 : V) ∉ segment ℝ (Φ q) (g q)) :
    ∃ Φ' g' : (U → ℝ) → V, Continuous Φ' ∧ Continuous g' ∧
      (∀ (h : G) q, Φ' (pAct h q) = ρ h (Φ' q)) ∧ (∀ (h : G) q, g' (pAct h q) = ρ h (g' q)) ∧
      (∀ q ∈ Realization K, (supp q).card ≤ Module.finrank ℝ V → ‖Φ' q - Φ q‖ < ‖Φ q‖) ∧
      (∀ q ∈ Realization K, g' q ≠ 0) ∧
      (∀ q ∈ Realization L, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • Φ' q + t • g' q ≠ 0) ∧
      ∀ q ∈ Realization K, (supp q).card < Module.finrank ℝ V → ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • Φ' q + t • g' q ≠ 0 := by
  have hKc : IsCompact (Realization K) := isCompact_realization hK.nonempty hK.down
  have hLc : IsCompact (Realization L) :=
    isCompact_realization (fun c hc => hK.nonempty c (hK.left_subset hc)) hK.left_down
  have hLK : Realization L ⊆ Realization K := fun q hq => ⟨hq.1, hq.2.1, hK.left_subset hq.2.2⟩
  have hSK : Realization (AKS.skel K (Module.finrank ℝ V)) ⊆ Realization K :=
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  -- a common lower bound
  obtain ⟨r₁, hr₁, h₁⟩ := (isCompact_realization_skel hK.nonempty hK.down
    (Module.finrank ℝ V)).exists_forall_le' (hΦ.mono hSK).norm
    fun q hq => norm_pos_iff.2 (hΦ0 q (hSK hq) hq.2.2.2)
  obtain ⟨r₂, hr₂, h₂⟩ := hKc.exists_forall_le' hg.norm fun q hq => norm_pos_iff.2 (hg0 q hq)
  obtain ⟨r₃, hr₃, h₃⟩ := (isCompact_Icc.prod hLc).exists_forall_le'
    (f := fun p : ℝ × (U → ℝ) => ‖(1 - p.1) • Φ p.2 + p.1 • g p.2‖) (a := 0)
    (((continuousOn_const.sub continuousOn_fst).smul
      ((hΦ.mono hLK).comp continuousOn_snd mapsTo_snd_prod)).add
      (continuousOn_fst.smul ((hg.mono hLK).comp continuousOn_snd mapsTo_snd_prod))).norm (by
      rintro ⟨t, q⟩ ⟨ht, hq⟩
      refine norm_pos_iff.2 fun h => hL q hq ?_
      rw [segment_eq_image]
      exact ⟨t, ht, h⟩)
  obtain ⟨r, hr, hlt⟩ := exists_between (lt_min hr₁ (lt_min hr₂ hr₃))
  rw [lt_min_iff, lt_min_iff] at hlt
  have hinv : ∀ h : G, ∀ q ∈ Realization K, pAct h q ∈ Realization K := fun h q hq =>
    pAct_mem_realization hK.inv h hq
  obtain ⟨Φ', hΦ'd, hΦ'e, hΦ'a⟩ :=
    exists_differentiable_equivariant_approx ρ hKc hinv hΦ hΦe hr
  obtain ⟨g₁, hg₁d, hg₁e, hg₁a⟩ :=
    exists_differentiable_equivariant_approx ρ hKc hinv hg hge (half_pos hr)
  have hpc : Continuous fun p : (Finset U → V) × (U → ℝ) => pert ρ K L p.1 p.2 :=
    (differentiable_pert ρ).continuous
  have hN : {z : Finset U → V | ∀ q ∈ Realization K, ‖pert ρ K L z q‖ < r / 2} ∈ 𝓝 0 := by
    refine hKc.eventually_forall_of_forall_eventually
      (P := fun z q => ‖pert ρ K L z q‖ < r / 2) fun q _ => ?_
    refine hpc.norm.continuousAt.eventually_lt continuousAt_const ?_
    rw [pert_zero, norm_zero]
    exact half_pos hr
  obtain ⟨z, hzN, hz⟩ := exists_small_generic hK ρ hΦ'd hg₁d hN
  have hg'a : ∀ q ∈ Realization K, ‖g₁ q + pert ρ K L z q - g q‖ < r := by
    intro q hq
    have h1 := norm_add_le (g₁ q - g q) (pert ρ K L z q)
    rw [show g₁ q - g q + pert ρ K L z q = g₁ q + pert ρ K L z q - g q by abel] at h1
    linarith [hg₁a q hq, hzN q hq]
  have hΦ'0 : ∀ q ∈ Realization K, (supp q).card ≤ Module.finrank ℝ V →
      ‖Φ' q - Φ q‖ < ‖Φ q‖ := fun q hq hcard =>
    (hΦ'a q hq).trans (hlt.1.trans_le (h₁ q ⟨hq.1, hq.2.1, hq.2.2, hcard⟩))
  have hHL : ∀ q ∈ Realization L, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • Φ' q + t • (g₁ q + pert ρ K L z q) ≠ 0 := by
    intro q hq t ht h0
    have h4 : ‖(1 - t) • (Φ' q - Φ q) + t • (g₁ q + pert ρ K L z q - g q)‖ < r := by
      rw [← mem_ball_zero_iff]
      exact convex_ball (0 : V) r (mem_ball_zero_iff.2 (hΦ'a q (hLK hq)))
        (mem_ball_zero_iff.2 (hg'a q (hLK hq))) (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h5 : (1 - t) • (Φ' q - Φ q) + t • (g₁ q + pert ρ K L z q - g q) =
        -((1 - t) • Φ q + t • g q) := by
      rw [← sub_eq_zero]
      refine Eq.trans ?_ h0
      module
    rw [h5, norm_neg] at h4
    exact absurd (h₃ (t, q) ⟨ht, hq⟩) (not_le.2 (h4.trans hlt.2.2))
  refine ⟨Φ', fun q => g₁ q + pert ρ K L z q, hΦ'd.continuous,
    hg₁d.continuous.add (hpc.comp (continuous_const.prodMk continuous_id)), hΦ'e, ?_, hΦ'0, ?_, hHL,
    ?_⟩
  · intro h q
    simp only [hg₁e, pert_pAct hK, map_add]
  · intro q hq h0
    beta_reduce at h0
    have := hg'a q hq
    rw [h0, zero_sub, norm_neg] at this
    exact absurd (h₂ q hq) (not_le.2 (this.trans hlt.2.1))
  · intro q hq hcard t ht
    by_cases hqL : supp q ∈ L
    · exact hHL q ⟨hq.1, hq.2.1, hqL⟩ t ht
    by_cases ht0 : t = 0
    · subst ht0
      intro h0
      have := hΦ'0 q hq hcard.le
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      rw [h0, zero_sub, norm_neg] at this
      exact lt_irrefl _ this
    · exact hz q hq.2.1 hq.2.2 hqL hcard t ht0

end TopComb.TopObstruction
