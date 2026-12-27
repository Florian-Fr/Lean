module

public import TopComb.TopObstruction.NecessityCollar
public import TopComb.TopObstruction.NecessityGeneric
public import TopComb.TopObstruction.Primary

@[expose] public section

/-!
# The obstruction cochain is a coboundary if a map without zeros exists

Let a finite group `G` act on a finite simplicial complex `K` and linearly on a real vector space
`V` of dimension `m + 1` through `ρ`, and let `L` be an invariant subcomplex such that the action is
free on the faces outside `L` (`RelFreeCx G K L`). Let `Φ, g : |K| → V` be equivariant maps such
that `Φ` has no zeros on the faces with at most `m + 1` vertices, `g` has no zeros, and the
segments from `Φ q` to `g q` avoid `0` for `q ∈ |L|`. Then the obstruction cochain `obs b Φ` is the
coboundary of an integer cochain on the ordered `m`-faces that vanishes on the faces of `L` and is
equivariant for the character `chiDet ρ = sign det ρ` (`exists_isEqv_cobdry_eq_obs`). The cochain is
alternating as well. In the absolute case `L = ∅` the action is free on `K` and nothing is assumed
on `Φ` and `g` together (`exists_isEqv_cobdry_eq_obs_of_freeCx`).

This is the necessity of the primary obstruction in the top dimension, see T. tom Dieck,
*Transformation Groups*, II.3, stated with mapping degrees. It is used in the nonexistence part of
Theorem 1.2 of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory* (arXiv:1202.5504).

For the proof, `Φ` and `g` are replaced by close maps for which the segments from `Φ q` to `g q`
avoid `0` on the faces with at most `m` vertices (`exists_generic_homotopy`). The cochain
`homotopyCochain b K Φ g` is `-1` times the degree of the straight homotopy
`(t, q) ↦ (1 - t) Φ q + t g q` on `(0, 1) ×` the open face, and its coboundary is computed by the
collar identity (`brouwerDegree_eq_sum_cylDeg`).
-/

noncomputable section

open Finset Set TauCeti

namespace TopComb.TopObstruction

open AKS (pAct fAct)

variable {U : Type*} [DecidableEq U]

/-! ## Points of an ordered face -/

/-- The point of the ordered face `x` with the barycentric coordinates `β`. -/
def facePoint {k : ℕ} (x : Fin k → U) (β : Fin k → ℝ) : U → ℝ :=
  fun u => ∑ i, if x i = u then β i else 0

theorem continuous_facePoint {k : ℕ} (x : Fin k → U) : Continuous (facePoint x) := by
  refine continuous_pi fun u => continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

theorem facePoint_smul {G : Type*} [Group G] [MulAction G U] {k : ℕ} (g : G) (x : Fin k → U)
    (β : Fin k → ℝ) : facePoint (fun i => g • x i) β = pAct g (facePoint x β) := by
  funext u
  simp only [facePoint, pAct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eq_inv_smul_iff]

theorem facePoint_comp_perm {k : ℕ} (x : Fin k → U) (β : Fin k → ℝ) (π : Equiv.Perm (Fin k)) :
    facePoint (x ∘ π) (β ∘ π) = facePoint x β := by
  funext u
  exact Equiv.sum_comp π fun i => if x i = u then β i else 0

theorem facePoint_insertNth {k : ℕ} (x : Fin (k + 1) → U) (j : Fin (k + 1)) (μ : Fin k → ℝ) :
    facePoint x (j.insertNth 0 μ) = facePoint (x ∘ j.succAbove) μ := by
  funext u
  simp [facePoint, Fin.sum_univ_succAbove _ j]

variable [Fintype U]

theorem supp_facePoint_subset {k : ℕ} (x : Fin k → U) (β : Fin k → ℝ) :
    supp (facePoint x β) ⊆ (univ.filter fun i => β i ≠ 0).image x := by
  intro u hu
  rw [mem_supp] at hu
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  by_cases h : x i = u
  · exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨mem_univ _, by simpa [h] using hi⟩, h⟩
  · simp [h] at hi

theorem card_supp_facePoint_le {k : ℕ} (x : Fin k → U) (β : Fin k → ℝ) {s : Finset (Fin k)}
    (hs : ∀ i ∈ s, β i = 0) : (supp (facePoint x β)).card ≤ k - s.card := by
  refine (Finset.card_le_card (supp_facePoint_subset x β)).trans (Finset.card_image_le.trans ?_)
  have h : (univ.filter fun i => β i ≠ 0) ⊆ sᶜ := fun i hi => by
    rw [Finset.mem_compl]
    exact fun h' => (Finset.mem_filter.1 hi).2 (hs i h')
  simpa [Finset.card_compl] using Finset.card_le_card h

theorem facePoint_mem_realization {K : Set (Finset U)}
    (hdown : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K) {k : ℕ} {x : Fin k → U}
    (hx : FaceTuple K x) {β : Fin k → ℝ} (hβ : β ∈ simplex (Fin k)) :
    facePoint x β ∈ Realization K := by
  have hsum : ∑ u, facePoint x β u = 1 := by
    simp only [facePoint]
    rw [Finset.sum_comm, ← hβ.2]
    exact Finset.sum_congr rfl fun i _ => by simp
  obtain ⟨-, c, hc, hxc⟩ := hx
  refine ⟨fun u => Finset.sum_nonneg fun i _ => ?_, hsum, hdown c hc _ ?_
    (AKS.supp_nonempty_of_sum hsum)⟩
  · split_ifs
    · exact hβ.1 i
    · exact le_rfl
  · refine (supp_facePoint_subset x β).trans fun u hu => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    exact hxc i

/-! ## The cochain of a straight homotopy -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V)

omit [Fintype U] in
theorem chart_eq_facePoint (x : Fin (m + 2) → U) (v : V) :
    chart b x v = facePoint x (bary b v) := rfl

variable [FiniteDimensional ℝ V]

open scoped Classical in
/-- The cochain of the straight homotopy from `Φ` to `g`: the value on an ordered face `z` of `K`
is `-1` times the degree at `0` of `(t, q) ↦ (1 - t) Φ q + t g q` on `(0, 1) ×` the open face,
and the value on the other tuples is `0`. -/
def homotopyCochain (K : Set (Finset U)) (Φ g : (U → ℝ) → V) (z : Fin (m + 1) → U) : ℤ :=
  if FaceTuple K z then
    -cylDeg b (fun μ => Φ (facePoint z μ)) (fun μ => g (facePoint z μ)) else 0

theorem homotopyCochain_eq_zero {K : Set (Finset U)} {L : Set (Finset U)}
    (hdown : ∀ c ∈ L, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ L) {Φ g : (U → ℝ) → V}
    (hL : ∀ q ∈ Realization L, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • Φ q + t • g q ≠ 0)
    {z : Fin (m + 1) → U} (hz : FaceTuple L z) : homotopyCochain b K Φ g z = 0 := by
  unfold homotopyCochain
  split_ifs
  · rw [cylDeg_eq_zero b fun μ hμ => hL _ (facePoint_mem_realization hdown hz hμ), neg_zero]
  · rfl

omit [Fintype U] in
/-- The cochain of a straight homotopy is alternating. -/
theorem isAlt_homotopyCochain (K : Set (Finset U)) (Φ g : (U → ℝ) → V) :
    IsAlt (homotopyCochain b K Φ g) := by
  intro z π
  unfold homotopyCochain
  by_cases h : FaceTuple K z
  · rw [ite_eq_left h, ite_eq_left ((faceTuple_comp_perm π).2 h)]
    have h1 : ∀ μ, facePoint (z ∘ π) μ = facePoint z (μ ∘ π.symm) := by
      intro μ
      rw [← facePoint_comp_perm z (μ ∘ π.symm) π]
      congr 1
      funext i
      simp
    simp only [h1]
    rw [cylDeg_comp_perm b π.symm (fun μ => Φ (facePoint z μ)) (fun μ => g (facePoint z μ)),
      Equiv.Perm.sign_symm]
    ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((faceTuple_comp_perm π).1 h'), mul_zero]

omit [Fintype U] in
/-- The cochain of a straight homotopy between equivariant maps is equivariant for the character
`sign det ρ`. -/
theorem isEqv_homotopyCochain {G : Type*} [Group G] [MulAction G U] (ρ : G →* (V ≃L[ℝ] V))
    {K : Set (Finset U)} (hinv : ∀ (g : G), ∀ c ∈ K, fAct g c ∈ K) {Φ g : (U → ℝ) → V}
    (hΦ : ∀ (h : G) q, Φ (pAct h q) = ρ h (Φ q)) (hg : ∀ (h : G) q, g (pAct h q) = ρ h (g q)) :
    IsEqv ⊤ (chiDet ρ) (homotopyCochain b K Φ g) := by
  have hsmul : ∀ (h : G) (z : Fin (m + 1) → U), FaceTuple K z → FaceTuple K fun i => h • z i := by
    rintro h z ⟨hz, c, hc, hzc⟩
    exact ⟨(MulAction.injective h).comp hz, fAct h c, hinv h c hc, fun i =>
      AKS.mem_fAct.2 (by simpa using hzc i)⟩
  intro h _ z
  unfold homotopyCochain
  by_cases hz : FaceTuple K z
  · rw [ite_eq_left hz, ite_eq_left (hsmul h z hz), cylDeg_comp_linear b (ρ h)
      (f₀ := fun μ => Φ (facePoint z μ)) (f₁ := fun μ => g (facePoint z μ))
      (fun μ _ => by rw [facePoint_smul, hΦ]) (fun μ _ => by rw [facePoint_smul, hg]), coe_chiDet]
    change -((SignType.sign (LinearMap.det _) : ℤ) * _) = _
    ring
  · rw [ite_eq_right hz, ite_eq_right fun h' => hz ?_, mul_zero]
    simpa using hsmul h⁻¹ _ h'

/-- **The coboundary of the cochain of a straight homotopy** from `Φ` to a map `g` without zeros is
the obstruction cochain of `Φ`, if the homotopy has no zeros on the faces of codimension two. -/
theorem cobdry_homotopyCochain {K : Set (Finset U)}
    (hdown : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K) {Φ g : (U → ℝ) → V}
    (hΦ : ContinuousOn Φ (Realization K)) (hg : ContinuousOn g (Realization K))
    (hΦ0 : ∀ q ∈ Realization K, (supp q).card ≤ m + 1 → Φ q ≠ 0)
    (hg0 : ∀ q ∈ Realization K, g q ≠ 0)
    (hH : ∀ q ∈ Realization K, (supp q).card ≤ m → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • Φ q + t • g q ≠ 0)
    {x : Fin (m + 2) → U} (hx : FaceTuple K x) :
    cobdry (homotopyCochain b K Φ g) x = obs b Φ x := by
  have hmem : ∀ β ∈ simplex (Fin (m + 2)), facePoint x β ∈ Realization K := fun β hβ =>
    facePoint_mem_realization hdown hx hβ
  have h := brouwerDegree_eq_sum_cylDeg b (φ := fun β => Φ (facePoint x β))
    (γ := fun β => g (facePoint x β)) (hΦ.comp (continuous_facePoint x).continuousOn hmem)
    (hg.comp (continuous_facePoint x).continuousOn hmem)
    (fun β hβ ⟨i, hi⟩ => hΦ0 _ (hmem β hβ)
      (card_supp_facePoint_le x β (s := {i}) (by simpa using hi)))
    (fun β hβ => hg0 _ (hmem β hβ))
    (fun β hβ i j hij hi hj => hH _ (hmem β hβ) (by
      have := card_supp_facePoint_le x β (s := {i, j}) (by simp [hi, hj])
      rwa [Finset.card_pair hij] at this))
  change _ = brouwerDegree _ _ _
  simp only [chart_eq_facePoint]
  rw [h, cobdry]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : FaceTuple K (x ∘ j.succAbove) :=
    ⟨hx.1.comp Fin.succAbove_right_injective, hx.2.imp fun c hc => ⟨hc.1, fun i => hc.2 _⟩⟩
  simp only [homotopyCochain, ite_eq_left hj, facePoint_insertNth]

/-- Two maps that are close on the boundary of a face have the same obstruction value on it. -/
theorem obs_congr_of_norm_sub_lt {K : Set (Finset U)}
    (hdown : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K) {Φ Φ' : (U → ℝ) → V}
    (hΦ : ContinuousOn Φ (Realization K)) (hΦ' : ContinuousOn Φ' (Realization K))
    (h : ∀ q ∈ Realization K, (supp q).card ≤ m + 1 → ‖Φ' q - Φ q‖ < ‖Φ q‖)
    {x : Fin (m + 2) → U} (hx : FaceTuple K x) : obs b Φ x = obs b Φ' x := by
  have hcl : MapsTo (chart b x) (closure (simplexInt b)) (Realization K) := fun v hv =>
    facePoint_mem_realization hdown hx ⟨closure_simplexInt_subset b hv, sum_bary b v⟩
  have hc : Continuous (chart b x) :=
    (continuous_facePoint x).comp (continuous_pi fun i => continuous_bary b i)
  refine brouwerDegree_eq_of_norm_sub_lt (isOpen_simplexInt b) (isBounded_simplexInt b)
    (hΦ.comp hc.continuousOn hcl) (hΦ'.comp hc.continuousOn hcl) fun v hv => ?_
  obtain ⟨-, i, hi⟩ := frontier_simplexInt_subset b hv
  rw [sub_zero]
  exact h _ (hcl (frontier_subset_closure hv))
    (card_supp_facePoint_le x (bary b v) (s := {i}) (by simpa using hi))

/-! ## The theorem -/

/-- **The obstruction cochain is a coboundary if a map without zeros exists.** A finite group `G`
acts on the finite complex `K` and linearly on `V`, `dim V = m + 1`, and freely on the faces
outside the invariant subcomplex `L`. Let `Φ, g : |K| → V` be equivariant maps, `Φ` without zeros on
the faces with at most `m + 1` vertices and `g` without zeros, such that the segments from
`Φ q` to `g q` avoid `0` for `q ∈ |L|`. Then there is an alternating cochain `e` on ordered faces
with `m + 1` vertices, equivariant for the character `sign det ρ` and zero on the faces of `L`,
whose coboundary is the obstruction cochain of `Φ`.

This is the necessity of the primary obstruction, relative to `L`; compare T. tom Dieck,
*Transformation Groups*, II.3. -/
theorem exists_isEqv_cobdry_eq_obs {G : Type*} [Group G] [Finite G] [MulAction G U]
    {K L : Set (Finset U)} (hK : RelFreeCx G K L) (ρ : G →* (V ≃L[ℝ] V)) {Φ g : (U → ℝ) → V}
    (hΦ : ContinuousOn Φ (Realization K)) (hg : ContinuousOn g (Realization K))
    (hΦe : ∀ h : G, ∀ q ∈ Realization K, Φ (pAct h q) = ρ h (Φ q))
    (hge : ∀ h : G, ∀ q ∈ Realization K, g (pAct h q) = ρ h (g q))
    (hΦ0 : ∀ q ∈ Realization K, (supp q).card ≤ m + 1 → Φ q ≠ 0)
    (hg0 : ∀ q ∈ Realization K, g q ≠ 0)
    (hL : ∀ q ∈ Realization L, (0 : V) ∉ segment ℝ (Φ q) (g q)) :
    ∃ e : (Fin (m + 1) → U) → ℤ, IsEqv ⊤ (chiDet ρ) e ∧ IsAlt e ∧
      (∀ z, FaceTuple L z → e z = 0) ∧ (∀ z, ¬ FaceTuple K z → e z = 0) ∧
      ∀ x : Fin (m + 2) → U, FaceTuple K x → cobdry e x = obs b Φ x := by
  classical
  cases nonempty_fintype G
  have hV : Module.finrank ℝ V = m + 1 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨Φ', g', hΦ'c, hg'c, hΦ'e, hg'e, hclose, hg'0, hL', hH⟩ :=
    exists_generic_homotopy hK ρ hΦ hg hΦe hge (by rwa [hV]) hg0 hL
  rw [hV] at hclose hH
  have hΦ'0 : ∀ q ∈ Realization K, (supp q).card ≤ m + 1 → Φ' q ≠ 0 := by
    intro q hq hcard h0
    have := hclose q hq hcard
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  refine ⟨homotopyCochain b K Φ' g', isEqv_homotopyCochain b ρ hK.inv hΦ'e hg'e,
    isAlt_homotopyCochain b K Φ' g', fun z hz => homotopyCochain_eq_zero b hK.left_down hL' hz,
    fun z hz => ite_eq_right hz, fun x hx => ?_⟩
  rw [obs_congr_of_norm_sub_lt b hK.down hΦ hΦ'c.continuousOn hclose hx]
  exact cobdry_homotopyCochain b hK.down hΦ'c.continuousOn hg'c.continuousOn hΦ'0 hg'0
    (fun q hq hcard => hH q hq (Nat.lt_succ_of_le hcard)) hx

/-- **The absolute form**: on a free complex `K`, if there is an equivariant map `|K| → V ∖ 0`, then
the obstruction cochain of every equivariant map `Φ : |K| → V` without zeros on the faces with at
most `dim V` vertices is the coboundary of an equivariant alternating cochain. -/
theorem exists_isEqv_cobdry_eq_obs_of_freeCx {G : Type*} [Group G] [Finite G] [MulAction G U]
    {K : Set (Finset U)} (hK : AKS.FreeCx G K) (ρ : G →* (V ≃L[ℝ] V)) {Φ g : (U → ℝ) → V}
    (hΦ : ContinuousOn Φ (Realization K)) (hg : ContinuousOn g (Realization K))
    (hΦe : ∀ h : G, ∀ q ∈ Realization K, Φ (pAct h q) = ρ h (Φ q))
    (hge : ∀ h : G, ∀ q ∈ Realization K, g (pAct h q) = ρ h (g q))
    (hΦ0 : ∀ q ∈ Realization K, (supp q).card ≤ m + 1 → Φ q ≠ 0)
    (hg0 : ∀ q ∈ Realization K, g q ≠ 0) :
    ∃ e : (Fin (m + 1) → U) → ℤ, IsEqv ⊤ (chiDet ρ) e ∧ IsAlt e ∧
      ∀ x : Fin (m + 2) → U, FaceTuple K x → cobdry e x = obs b Φ x := by
  obtain ⟨e, he, hea, -, -, hec⟩ := exists_isEqv_cobdry_eq_obs b hK.relFreeCx ρ hΦ hg hΦe hge hΦ0
    hg0 fun q hq => absurd hq.2.2 (Set.notMem_empty _)
  exact ⟨e, he, hea, hec⟩

end TopComb.TopObstruction
