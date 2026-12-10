module

public import AdmissiblePrescribable.RelCore.Witness
public import AdmissiblePrescribable.PLApprox.GP
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# The relative bound (relative Core Lemma)

Carriers `j ∈ κ` have a fixed subspace `V j ≤ ℝ^{d+1}` and a free tail `G j ⊆ σ` with
`dim V j + #G j ≤ d + 1`. For free points `p : σ → ℝ^d` with lifts `(p u, 1)` put
`S j = V j ⊔ span (p(G j), 1)` and `W = ⋂ⱼ S j`.

`relBound`: there is a partition `𝓑` of `κ` such that for an open dense set of `p`
* every block is independent: `dim S j = dim V j + #G j`;
* `dim W + #𝓑 (d + 1) ≤ ∑_{B ∈ 𝓑} c B + (d + 1)`, with
  `c B = dim ⋂_{j ∈ B} V j + #⋂_{j ∈ B} G j` (`cfun`).

With all `V j = 0` this is the bound behind the Core Lemma (`CoreLemma/Main.lean`).

Proof: Dilworth (`exists_dilworth`, `supermod_cfun`) gives `δ` and `𝓑`; the witness
(`exists_witness`, in `EuclideanSpace`) gives free vectors with nonzero last coordinate, which are
rescaled to lifted points. Semicontinuity: `dim W = dim M + ∑ dim S j - dim (Δ ⊔ ∏ S j)`
(`finrank_iInf_add`, with `Δ` the diagonal of `M^κ`), and `∏ S j` is the span of the fixed
`∏ V j` and of vectors affine in `p`, so `exists_open_dense_le_finrank` applies.
-/

noncomputable section

open Finset Module Submodule

namespace AdmissiblePrescribable

namespace RelCore

/-! ### Intersections through the diagonal -/

section Diag

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] {κ : Type*}
  [Fintype κ] [DecidableEq κ]

/-- The diagonal `M → M^κ`. -/
def diagL (M : Type*) [AddCommGroup M] [Module ℝ M] (κ : Type*) : M →ₗ[ℝ] (κ → M) :=
  LinearMap.pi fun _ => LinearMap.id

omit [FiniteDimensional ℝ M] [Fintype κ] [DecidableEq κ] in
theorem diagL_injective [Nonempty κ] : Function.Injective (diagL M κ) := fun a b h => by
  have := congrFun h (Classical.arbitrary κ)
  simpa [diagL] using this

/-- `∏ⱼ S j ≃ ∀ j, S j`. -/
def piSubEquiv (S : κ → Submodule ℝ M) : ↥(Submodule.pi Set.univ S) ≃ₗ[ℝ] ∀ j, ↥(S j) where
  toFun z j := ⟨z.1 j, (Submodule.mem_pi.1 z.2) j (Set.mem_univ _)⟩
  invFun y := ⟨fun j => (y j).1, Submodule.mem_pi.2 fun j _ => (y j).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq κ] in
theorem finrank_pi_sub (S : κ → Submodule ℝ M) :
    finrank ℝ ↥(Submodule.pi Set.univ S) = ∑ j, finrank ℝ (S j) := by
  rw [(piSubEquiv S).finrank_eq, Module.finrank_pi_fintype]

omit [DecidableEq κ] in
/-- `dim ⋂ⱼ S j + dim (Δ ⊔ ∏ⱼ S j) = dim M + ∑ⱼ dim S j`. -/
theorem finrank_iInf_add [Nonempty κ] (S : κ → Submodule ℝ M) :
    finrank ℝ ↥(⨅ j, S j) + finrank ℝ ↥(LinearMap.range (diagL M κ) ⊔ Submodule.pi Set.univ S) =
      finrank ℝ M + ∑ j, finrank ℝ (S j) := by
  have hinf : LinearMap.range (diagL M κ) ⊓ Submodule.pi Set.univ S = (⨅ j, S j).map (diagL M κ) := by
    ext z
    simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      true_implies, Submodule.mem_map, Submodule.mem_iInf]
    constructor
    · rintro ⟨⟨m, rfl⟩, h⟩
      exact ⟨m, fun j => by simpa [diagL] using h j, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, rfl⟩, fun j => by simpa [diagL] using hm j⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (diagL M κ))
    (Submodule.pi Set.univ S)
  rw [hinf, (Submodule.equivMapOfInjective _ diagL_injective _).finrank_eq.symm,
    LinearMap.finrank_range_of_inj diagL_injective, finrank_pi_sub] at h1
  omega

variable {σ : Type*}

omit [FiniteDimensional ℝ M] [Fintype κ] in
/-- `∏ⱼ (V j ⊔ span x(G j)) = ∏ⱼ V j ⊔ span {single j (x u) | u ∈ G j}`. -/
theorem pi_sup_span [Fintype κ] (V : κ → Submodule ℝ M) (G : κ → Finset σ) (x : σ → M) :
    Submodule.pi Set.univ (fun j => V j ⊔ span ℝ (x '' (G j : Set σ))) =
      Submodule.pi Set.univ V ⊔
        span ℝ (Set.range fun q : Σ j, ↥(G j) => Pi.single q.1 (x q.2)) := by
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_pi] at hz
    rw [← Finset.univ_sum_single z]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hz j (Set.mem_univ _))
    rw [← hab, Pi.single_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [Submodule.mem_pi]
      intro i _
      by_cases hij : i = j
      · subst hij; simpa using ha
      · simp [hij]
    · have : Pi.single j b = LinearMap.single ℝ (fun _ => M) j b := rfl
      rw [this]
      have hmap : (span ℝ (x '' (G j : Set σ))).map (LinearMap.single ℝ (fun _ => M) j) ≤
          span ℝ (Set.range fun q : Σ j, ↥(G j) => Pi.single q.1 (x q.2)) := by
        rw [Submodule.map_span, span_le]
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact subset_span ⟨⟨j, ⟨u, hu⟩⟩, rfl⟩
      exact hmap (Submodule.mem_map_of_mem hb)
  · refine sup_le (Submodule.pi_mono fun j _ => le_sup_left) ?_
    rw [span_le]
    rintro _ ⟨⟨j, u⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_pi]
    intro i _
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same]
      exact Submodule.mem_sup_right (subset_span ⟨u, u.2, rfl⟩)
    · simp [hij]

end Diag

/-! ### Lifted points -/

section Lift

open PLApprox (liftw)

variable {d : ℕ} {σ : Type*}

/-- The lifted point `(p u, 1)`. -/
def liftP (p : σ → Fin d → ℝ) (u : σ) : Fin (d + 1) → ℝ := liftw (p u) 1

/-- `p ↦ (p u, 1)` as an affine map. -/
def liftA (u : σ) : (σ → Fin d → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) where
  toFun p := liftP p u
  linear :=
    { toFun := fun p => liftw (p u) 0
      map_add' := fun p q => by funext k; simp only [liftw, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c p => by
        funext k; simp only [liftw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  map_vadd' p q := by
    funext k
    simp only [liftP, liftw, vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    split_ifs <;> simp

theorem liftA_apply (u : σ) (p : σ → Fin d → ℝ) : liftA u p = liftP p u := rfl

theorem liftP_last (p : σ → Fin d → ℝ) (u : σ) : liftP p u (Fin.last d) = 1 := by
  simp [liftP, liftw]

/-- A vector with last coordinate `1` is a lift. -/
theorem eq_liftw_of_last {v : Fin (d + 1) → ℝ} (h : v (Fin.last d) = 1) :
    v = liftw (fun i => v (Fin.castSucc i)) 1 := by
  funext k
  unfold liftw
  split_ifs with hk
  · rfl
  · have : k = Fin.last d := Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
    rw [this, h]

end Lift

/-! ### Transport of the witness to `ℝ^{d+1}` -/

section Transport

variable {d : ℕ} {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- `EuclideanSpace ℝ (Fin (d+1)) ≃ ℝ^{d+1}`. -/
abbrev eucE (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)

theorem finrank_comap_eucE (X : Submodule ℝ (Fin (d + 1) → ℝ)) :
    finrank ℝ ↥(X.comap (eucE d).toLinearMap) = finrank ℝ X := by
  rw [Submodule.comap_equiv_eq_map_symm]
  exact LinearEquiv.finrank_map_eq _ _

omit [Fintype κ] [DecidableEq κ] in
theorem cfun_comap_eucE (V : κ → Submodule ℝ (Fin (d + 1) → ℝ)) (G : κ → Finset σ)
    (I : Finset κ) : cfun (fun j => (V j).comap (eucE d).toLinearMap) G I = cfun V G I := by
  have h : (⨅ j ∈ I, (V j).comap (eucE d).toLinearMap) =
      (⨅ j ∈ I, V j).comap (eucE d).toLinearMap := by
    ext x; simp [Submodule.mem_iInf]
  unfold cfun capV
  rw [h, finrank_comap_eucE]

/-- The witness in `ℝ^{d+1}`: independent blocks, nonzero last coordinates, and the bound. -/
theorem exists_witness_fin (V : κ → Submodule ℝ (Fin (d + 1) → ℝ)) (G : κ → Finset σ)
    (hdim : ∀ j, finrank ℝ (V j) + #(G j) ≤ d + 1) {δ : κ → ℕ}
    (hδ : Feasible (cfun V G) (d + 1) δ) :
    ∃ x₀ : σ → Fin (d + 1) → ℝ,
      (∀ j, finrank ℝ ↥(V j ⊔ span ℝ (x₀ '' (G j : Set σ))) = finrank ℝ (V j) + #(G j)) ∧
      (∀ u, x₀ u (Fin.last d) ≠ 0) ∧
      finrank ℝ ↥(⨅ j, V j ⊔ span ℝ (x₀ '' (G j : Set σ))) + ∑ j, δ j ≤ d + 1 := by
  classical
  set e := eucE d
  let V' : κ → Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := fun j => (V j).comap e.toLinearMap
  have hD : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := finrank_euclideanSpace_fin
  have hdim' : ∀ j, finrank ℝ (V' j) + #(G j) ≤ finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    intro j; rw [hD, finrank_comap_eucE]; exact hdim j
  have hδ' : Feasible (cfun V' G) (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))) δ := by
    intro I hI; rw [hD, cfun_comap_eucE]; exact hδ I hI
  obtain ⟨x', hblk, hlast, hW⟩ := exists_witness V' G hdim' hδ'
    (ℓ := EuclideanSpace.single (Fin.last d) 1) (by simp)
  have hmap : ∀ X : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))),
      finrank ℝ ↥(X.map e.toLinearMap) = finrank ℝ X := fun X => LinearEquiv.finrank_map_eq _ _
  have hS : ∀ j, (V' j ⊔ span ℝ (x' '' (G j : Set σ))).map e.toLinearMap =
      V j ⊔ span ℝ ((fun u => e (x' u)) '' (G j : Set σ)) := by
    intro j
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective e.surjective, Submodule.map_span,
      ← Set.image_comp]
    rfl
  refine ⟨fun u => e (x' u), fun j => ?_, fun u => ?_, ?_⟩
  · rw [← hS, hmap, hblk, finrank_comap_eucE]
  · have := hlast u
    rwa [EuclideanSpace.inner_single_left, map_one, one_mul] at this
  · have hinf : (⨅ j, V' j ⊔ span ℝ (x' '' (G j : Set σ))).map e.toLinearMap =
        ⨅ j, V j ⊔ span ℝ ((fun u => e (x' u)) '' (G j : Set σ)) := by
      rw [show e.toLinearMap = (e.symm.symm : _ ≃ₗ[ℝ] _).toLinearMap from rfl,
        Submodule.map_equiv_eq_comap_symm, Submodule.comap_iInf]
      refine iInf_congr fun j => ?_
      rw [← Submodule.map_equiv_eq_comap_symm, ← hS]
      rfl
    rw [← hinf, hmap]
    rw [hD] at hW
    exact hW

end Transport

/-! ### The relative bound -/

section Thm1

variable {d : ℕ} {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

/-- Block `j` at lifted points: `S j = V j ⊔ span (p(G j), 1)`. -/
abbrev blockSp (V : κ → Submodule ℝ (Fin (d + 1) → ℝ)) (G : κ → Finset σ) (p : σ → Fin d → ℝ)
    (j : κ) : Submodule ℝ (Fin (d + 1) → ℝ) :=
  V j ⊔ span ℝ (liftP p '' (G j : Set σ))

/-- `W = ⋂ⱼ S j`. -/
abbrev relW (V : κ → Submodule ℝ (Fin (d + 1) → ℝ)) (G : κ → Finset σ) (p : σ → Fin d → ℝ) :
    Submodule ℝ (Fin (d + 1) → ℝ) :=
  ⨅ j, blockSp V G p j

omit [Fintype σ] [DecidableEq σ] in
theorem span_smul_image {M : Type*} [AddCommGroup M] [Module ℝ M] (x : σ → M) (c : σ → ℝ)
    (hc : ∀ u, c u ≠ 0) (A : Set σ) :
    span ℝ ((fun u => c u • x u) '' A) = span ℝ (x '' A) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.smul_mem _ _ (subset_span ⟨u, hu, rfl⟩)
  · rw [span_le]
    rintro _ ⟨u, hu, rfl⟩
    have : x u = (c u)⁻¹ • (c u • x u) := by rw [smul_smul, inv_mul_cancel₀ (hc u), one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (subset_span ⟨u, hu, rfl⟩)

/-- **The relative bound.** -/
theorem relBound [Nonempty κ] (V : κ → Submodule ℝ (Fin (d + 1) → ℝ)) (G : κ → Finset σ)
    (hdim : ∀ j, finrank ℝ (V j) + #(G j) ≤ d + 1) :
    ∃ 𝓑 : Finset (Finset κ), (∀ B ∈ 𝓑, B.Nonempty) ∧
      (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') ∧ (∀ i, ∃ B ∈ 𝓑, i ∈ B) ∧
      ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
        (∀ j, finrank ℝ ↥(blockSp V G p j) = finrank ℝ (V j) + #(G j)) ∧
        finrank ℝ ↥(relW V G p) + #𝓑 * (d + 1) ≤ ∑ B ∈ 𝓑, cfun V G B + (d + 1) := by
  classical
  have hM : finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := Module.finrank_fin_fun ℝ
  obtain ⟨δ, hδ, 𝓑, h𝓑ne, h𝓑d, h𝓑c, hsum⟩ := exists_dilworth (cfun V G) (supermod_cfun V G)
    (D := d + 1) fun I hI => by
      have := cfun_le V G (fun j => by rw [hM]; exact hdim j) hI
      rwa [hM] at this
  refine ⟨𝓑, h𝓑ne, h𝓑d, h𝓑c, ?_⟩
  obtain ⟨x₀, hblk, hlast, hW⟩ := exists_witness_fin V G hdim hδ
  -- rescale the witness to lifted points
  let p₀ : σ → Fin d → ℝ := fun u i => (x₀ u (Fin.last d))⁻¹ * x₀ u (Fin.castSucc i)
  have hlift : ∀ u, liftP p₀ u = (x₀ u (Fin.last d))⁻¹ • x₀ u := by
    intro u
    have h1 : ((x₀ u (Fin.last d))⁻¹ • x₀ u) (Fin.last d) = 1 := by
      simp [inv_mul_cancel₀ (hlast u)]
    rw [eq_liftw_of_last h1]
    rfl
  have hspan : ∀ A : Set σ, span ℝ (liftP p₀ '' A) = span ℝ (x₀ '' A) := by
    intro A
    rw [show liftP p₀ = fun u => (x₀ u (Fin.last d))⁻¹ • x₀ u from funext hlift]
    exact span_smul_image x₀ _ (fun u => inv_ne_zero (hlast u)) A
  have hblk₀ : ∀ j, finrank ℝ ↥(blockSp V G p₀ j) = finrank ℝ (V j) + #(G j) := fun j => by
    rw [blockSp, hspan]; exact hblk j
  -- generic blocks
  have hB : ∀ j, ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      finrank ℝ (V j) + #(G j) ≤ finrank ℝ ↥(V j ⊔ span ℝ ((fun u => liftA u p) '' (G j : Set σ))) :=
    fun j => by
      have hi : ∀ p : σ → Fin d → ℝ, (fun u => liftA u p) '' (G j : Set σ) = liftP p '' G j :=
        fun p => Set.image_congr fun u _ => liftA_apply u p
      obtain ⟨O, hO, hOd, hk⟩ := exists_open_dense_le_finrank_finset (fun u => liftA (d := d) u)
        (V j) (G j) (r := finrank ℝ (V j) + #(G j)) (p₀ := p₀) (by rw [hi]; exact (hblk₀ j).ge)
      exact ⟨O, hO, hOd, hk⟩
  choose OB hOB hOBd hBk using hB
  -- generic intersection
  let U₀ : Submodule ℝ (κ → Fin (d + 1) → ℝ) :=
    LinearMap.range (diagL (Fin (d + 1) → ℝ) κ) ⊔ Submodule.pi Set.univ V
  let φ : (Σ j, ↥(G j)) → (σ → Fin d → ℝ) →ᵃ[ℝ] (κ → Fin (d + 1) → ℝ) := fun q =>
    (LinearMap.single ℝ (fun _ => Fin (d + 1) → ℝ) q.1).toAffineMap.comp (liftA q.2)
  have hU : ∀ p, U₀ ⊔ span ℝ (Set.range fun q => φ q p) =
      LinearMap.range (diagL (Fin (d + 1) → ℝ) κ) ⊔ Submodule.pi Set.univ (blockSp V G p) := by
    intro p
    rw [show Submodule.pi Set.univ (blockSp V G p) = _ from pi_sup_span V G (liftP p),
      ← sup_assoc]
    congr 3
  obtain ⟨OW, hOW, hOWd, hWk⟩ := exists_open_dense_le_finrank φ U₀ (p₀ := p₀) le_rfl
  have hOd : Dense ((⋂ j, OB j) ∩ OW) :=
    Dense.inter_of_isOpen_left (dense_iInter_of_isOpen hOB hOBd) hOWd (isOpen_iInter_of_finite hOB)
  refine ⟨(⋂ j, OB j) ∩ OW, (isOpen_iInter_of_finite hOB).inter hOW, hOd, fun p hp => ?_⟩
  have hblkp : ∀ j, finrank ℝ ↥(blockSp V G p j) = finrank ℝ (V j) + #(G j) := fun j =>
    le_antisymm (finrank_sup_span_le _ _ _) (hBk j p (Set.mem_iInter.1 hp.1 j))
  refine ⟨hblkp, ?_⟩
  have e1 : finrank ℝ ↥(relW V G p) + _ = _ := finrank_iInf_add (blockSp V G p)
  have e0 : finrank ℝ ↥(relW V G p₀) + _ = _ := finrank_iInf_add (blockSp V G p₀)
  have hk := hWk p hp.2
  rw [hU, hU] at hk
  rw [Finset.sum_congr rfl fun j _ => hblkp j] at e1
  rw [Finset.sum_congr rfl fun j _ => hblk₀ j] at e0
  have hW₀ : relW V G p₀ = ⨅ j, V j ⊔ span ℝ (x₀ '' (G j : Set σ)) := by
    simp only [relW, blockSp, hspan]
  rw [← hW₀] at hW
  rw [hM] at e0 e1
  omega

/-! ### Minimal points -/

omit [DecidableEq σ] in
/-- Near a point with independent blocks, the blocks stay independent and `W` does not grow, on an
open dense set. -/
theorem exists_open_dense_le_relW [Nonempty κ] (V : κ → Submodule ℝ (Fin (d + 1) → ℝ))
    (G : κ → Finset σ) {p₀ : σ → Fin d → ℝ}
    (hblk₀ : ∀ j, finrank ℝ ↥(blockSp V G p₀ j) = finrank ℝ (V j) + #(G j)) :
    ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      (∀ j, finrank ℝ ↥(blockSp V G p j) = finrank ℝ (V j) + #(G j)) ∧
      finrank ℝ ↥(relW V G p) ≤ finrank ℝ ↥(relW V G p₀) := by
  classical
  have hB : ∀ j, ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O,
      finrank ℝ (V j) + #(G j) ≤ finrank ℝ ↥(V j ⊔ span ℝ ((fun u => liftA u p) '' (G j : Set σ))) :=
    fun j => by
      have hi : ∀ p : σ → Fin d → ℝ, (fun u => liftA u p) '' (G j : Set σ) = liftP p '' G j :=
        fun p => Set.image_congr fun u _ => liftA_apply u p
      obtain ⟨O, hO, hOd, hk⟩ := exists_open_dense_le_finrank_finset (fun u => liftA (d := d) u)
        (V j) (G j) (r := finrank ℝ (V j) + #(G j)) (p₀ := p₀) (by rw [hi]; exact (hblk₀ j).ge)
      exact ⟨O, hO, hOd, hk⟩
  choose OB hOB hOBd hBk using hB
  let U₀ : Submodule ℝ (κ → Fin (d + 1) → ℝ) :=
    LinearMap.range (diagL (Fin (d + 1) → ℝ) κ) ⊔ Submodule.pi Set.univ V
  let φ : (Σ j, ↥(G j)) → (σ → Fin d → ℝ) →ᵃ[ℝ] (κ → Fin (d + 1) → ℝ) := fun q =>
    (LinearMap.single ℝ (fun _ => Fin (d + 1) → ℝ) q.1).toAffineMap.comp (liftA q.2)
  have hU : ∀ p, U₀ ⊔ span ℝ (Set.range fun q => φ q p) =
      LinearMap.range (diagL (Fin (d + 1) → ℝ) κ) ⊔ Submodule.pi Set.univ (blockSp V G p) := by
    intro p
    rw [show Submodule.pi Set.univ (blockSp V G p) = _ from pi_sup_span V G (liftP p),
      ← sup_assoc]
    congr 3
  obtain ⟨OW, hOW, hOWd, hWk⟩ := exists_open_dense_le_finrank φ U₀ (p₀ := p₀) le_rfl
  have hOd : Dense ((⋂ j, OB j) ∩ OW) :=
    Dense.inter_of_isOpen_left (dense_iInter_of_isOpen hOB hOBd) hOWd (isOpen_iInter_of_finite hOB)
  refine ⟨(⋂ j, OB j) ∩ OW, (isOpen_iInter_of_finite hOB).inter hOW, hOd, fun p hp => ?_⟩
  have hblkp : ∀ j, finrank ℝ ↥(blockSp V G p j) = finrank ℝ (V j) + #(G j) := fun j =>
    le_antisymm (finrank_sup_span_le _ _ _) (hBk j p (Set.mem_iInter.1 hp.1 j))
  refine ⟨hblkp, ?_⟩
  have e1 : finrank ℝ ↥(relW V G p) + _ = _ := finrank_iInf_add (blockSp V G p)
  have e0 : finrank ℝ ↥(relW V G p₀) + _ = _ := finrank_iInf_add (blockSp V G p₀)
  have hk := hWk p hp.2
  rw [hU, hU] at hk
  rw [Finset.sum_congr rfl fun j _ => hblkp j] at e1
  rw [Finset.sum_congr rfl fun j _ => hblk₀ j] at e0
  omega

/-- `p` has independent blocks and minimal `dim W` among such points. This depends only on the
functions `p ↦ blockSp V G p j` and `p ↦ relW V G p`. -/
def IsMinPt (V : κ → Submodule ℝ (Fin (d + 1) → ℝ)) (G : κ → Finset σ) (p : σ → Fin d → ℝ) :
    Prop :=
  (∀ j, finrank ℝ ↥(blockSp V G p j) = finrank ℝ (V j) + #(G j)) ∧
    ∀ p' : σ → Fin d → ℝ, (∀ j, finrank ℝ ↥(blockSp V G p' j) = finrank ℝ (V j) + #(G j)) →
      finrank ℝ ↥(relW V G p) ≤ finrank ℝ ↥(relW V G p')

/-- Minimal points form a dense open set. -/
theorem exists_open_dense_isMinPt [Nonempty κ] (V : κ → Submodule ℝ (Fin (d + 1) → ℝ))
    (G : κ → Finset σ) (hdim : ∀ j, finrank ℝ (V j) + #(G j) ≤ d + 1) :
    ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧ ∀ p ∈ O, IsMinPt V G p := by
  classical
  obtain ⟨𝓑₁, _, _, _, O₁, _, hO₁d, hO₁⟩ := relBound V G hdim
  obtain ⟨p₁, hp₁⟩ := hO₁d.nonempty
  have hex : ∃ n, ∃ p, (∀ j, finrank ℝ ↥(blockSp V G p j) = finrank ℝ (V j) + #(G j)) ∧
      finrank ℝ ↥(relW V G p) = n := ⟨_, p₁, (hO₁ p₁ hp₁).1, rfl⟩
  obtain ⟨p₀, hblk₀, hp₀⟩ := Nat.find_spec hex
  obtain ⟨O, hO, hOd, hgood⟩ := exists_open_dense_le_relW V G hblk₀
  refine ⟨O, hO, hOd, fun p hp => ⟨(hgood p hp).1, fun p' hp' => ?_⟩⟩
  have h1 := (hgood p hp).2
  have h2 := Nat.find_min' hex ⟨p', hp', rfl⟩
  omega

/-- **The relative bound at minimal points.** -/
theorem relBound_of_isMinPt [Nonempty κ] (V : κ → Submodule ℝ (Fin (d + 1) → ℝ))
    (G : κ → Finset σ) (hdim : ∀ j, finrank ℝ (V j) + #(G j) ≤ d + 1) :
    ∃ 𝓑 : Finset (Finset κ), (∀ B ∈ 𝓑, B.Nonempty) ∧
      (∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ≠ B' → Disjoint B B') ∧ (∀ i, ∃ B ∈ 𝓑, i ∈ B) ∧
      ∀ p, IsMinPt V G p →
        finrank ℝ ↥(relW V G p) + #𝓑 * (d + 1) ≤ ∑ B ∈ 𝓑, cfun V G B + (d + 1) := by
  obtain ⟨𝓑, h1, h2, h3, O, -, hOd, hgood⟩ := relBound V G hdim
  refine ⟨𝓑, h1, h2, h3, fun p hp => ?_⟩
  obtain ⟨p', hp'⟩ := hOd.nonempty
  have := hp.2 p' (hgood p' hp').1
  have := (hgood p' hp').2
  omega

omit [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- `relW` depends only on the set of pairs `(V j, G j)`. -/
theorem relW_eq_of_pairs {κ' : Type*} [Fintype κ'] {V : κ → Submodule ℝ (Fin (d + 1) → ℝ)}
    {G : κ → Finset σ} {V' : κ' → Submodule ℝ (Fin (d + 1) → ℝ)} {G' : κ' → Finset σ}
    (h : ∀ j, ∃ j', V j = V' j' ∧ G j = G' j') (h' : ∀ j', ∃ j, V' j' = V j ∧ G' j' = G j)
    (p : σ → Fin d → ℝ) : relW V G p = relW V' G' p := by
  apply le_antisymm
  · refine le_iInf fun j' => ?_
    obtain ⟨j, hV, hG⟩ := h' j'
    exact (iInf_le _ j).trans (by simp only [blockSp, hV, hG, le_refl])
  · refine le_iInf fun j => ?_
    obtain ⟨j', hV, hG⟩ := h j
    exact (iInf_le _ j').trans (by simp only [blockSp, hV, hG, le_refl])

omit [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] in
/-- Minimal points depend only on the set of pairs `(V j, G j)`. -/
theorem IsMinPt.of_pairs {κ' : Type*} [Fintype κ'] {V : κ → Submodule ℝ (Fin (d + 1) → ℝ)}
    {G : κ → Finset σ} {V' : κ' → Submodule ℝ (Fin (d + 1) → ℝ)} {G' : κ' → Finset σ}
    (h : ∀ j, ∃ j', V j = V' j' ∧ G j = G' j') (h' : ∀ j', ∃ j, V' j' = V j ∧ G' j' = G j)
    {p : σ → Fin d → ℝ} (hp : IsMinPt V' G' p) : IsMinPt V G p := by
  have hblk : ∀ q : σ → Fin d → ℝ,
      (∀ j', finrank ℝ ↥(blockSp V' G' q j') = finrank ℝ (V' j') + #(G' j')) →
      ∀ j, finrank ℝ ↥(blockSp V G q j) = finrank ℝ (V j) + #(G j) := fun q hq j => by
    obtain ⟨j', hV, hG⟩ := h j
    have e : blockSp V G q j = blockSp V' G' q j' := by simp only [blockSp, hV, hG]
    rw [e, hV, hG]; exact hq j'
  have hblk' : ∀ q : σ → Fin d → ℝ,
      (∀ j, finrank ℝ ↥(blockSp V G q j) = finrank ℝ (V j) + #(G j)) →
      ∀ j', finrank ℝ ↥(blockSp V' G' q j') = finrank ℝ (V' j') + #(G' j') := fun q hq j' => by
    obtain ⟨j, hV, hG⟩ := h' j'
    have e : blockSp V' G' q j' = blockSp V G q j := by simp only [blockSp, hV, hG]
    rw [e, hV, hG]; exact hq j
  refine ⟨hblk p hp.1, fun q hq => ?_⟩
  rw [relW_eq_of_pairs h h' p, relW_eq_of_pairs h h' q]
  exact hp.2 q (hblk' q hq)

end Thm1

end RelCore

end AdmissiblePrescribable
