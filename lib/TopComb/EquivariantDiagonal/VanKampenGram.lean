module

public import TopComb.EquivariantDiagonal.AcyclicObstruction

/-!
# The van Kampen obstruction and intersection numbers

Let `K` be a simplicial complex of dimension at most `k`, where `k ≥ 1`, and let `a` be a
homological `ℤ/2`-embedding of `K` in a manifold `M` of dimension `2k`. All coefficients are in
`ℤ/2`. Suppose that the restriction of `a` to the `(k - 1)`-skeleton is chain homotopic to a map
that sends all vertices to the same chain with an odd number of points and all faces of positive
dimension to zero. Then there is a linear map `ψ : C_k(K) → H_k(M)` with `ψ(z) = a_*[z]` for all
cycles `z` such that the cochain `(σ, τ) ↦ Ω_M(ψ(σ), ψ(τ))` on pairs of disjoint faces of dimension
`k` represents the van Kampen obstruction `t^{2k}` in `H^{2k}(K_Δ/G)`, where `Ω_M` is the
intersection form.

* `TopComb.EquivariantDiagonal.vanKampen_eq_gram`: this statement.
* `TopComb.EquivariantDiagonal.exists_homotopy_iff`: the condition holds if and only if `a_*` is
  zero on `H_j(K)` for `0 < j < k` and all vertices have homologous images.
* `TopComb.EquivariantDiagonal.vanKampen_eq_gram_of_homology`: the statement under this condition.
* `TopComb.EquivariantDiagonal.vanKampen_eq_gram_of_connected`: the statement for a connected
  complex `K` with `H_j(K) = 0` for `0 < j < k`.

The manifold need not be compact, and its homology need not be finitely generated.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Set TopComb TopComb.InvolutionDegree

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {M V : Type} [TopologicalSpace M] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  {a : ∀ q, Finset V → Chain M q} {f : ∀ q, Cochain (M × M) q} {k : ℕ}

variable (K) in
/-- The cochain `(s, t) ↦ Ω_M(ψ(s), ψ(t))` on the pairs of disjoint faces of dimension `k`, extended
by zero to all other cells of the deleted product. -/
def gramCochain (k : ℕ) (ψ : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] H M k) : (DeletedCells K →₀ 𝔽₂) →ₗ[𝔽₂] 𝔽₂ :=
  onCells fun p ↦ if p.1.1.card = k + 1 ∧ p.1.2.card = k + 1 then
    intersectionForm M k (ψ (cell K p.1.1)) (ψ (cell K p.1.2)) else 0

/-- The restriction of the chain map `a` to the skeleton of dimension `k - 1` is chain homotopic to
the map that sends every vertex to `z₀` and all faces of positive dimension to zero. The homotopy is
a map `h` of degree one with `∂h + h∂ = a + ε z₀` in degrees less than `k`. -/
def IsNullOnSkeleton (K : PreAbstractSimplicialComplex V) (k : ℕ) (a : ∀ q, Finset V → Chain M q)
    (z₀ : Chain M 0) : Prop :=
  ∃ h : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] Total M,
    (∀ q, ∀ x ∈ (simplicialChains K).gr q, h x ∈ (singularChains M).gr (q + 1)) ∧
      ∀ q < k, ∀ x ∈ (simplicialChains K).gr q, totalBd M (h x) + h ((simplicialChains K).d x) =
        chainMapLin K a x + simplicialAug K x • inc M 0 z₀

theorem chains_eq_zero (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) {q : ℕ} (hq : k < q) :
    ∀ x ∈ (simplicialChains K).gr q, x = 0 := fun x hx ↦
  (Submodule.mem_bot 𝔽₂).1 (degPart_le (f := LinearMap.id) (fun s hs ↦ by
    have := hK s.1 s.2
    omega) x hx)

/-- A chain map that is constant on the skeleton of dimension `k - 1`, up to homotopy. -/
theorem exists_constant_on_skeleton (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) (hk : 1 ≤ k)
    (ha : IsHomologicalEmbedding K k a) {z₀ : Chain M 0} (h : IsNullOnSkeleton K k a z₀) :
    ∃ b : GradedComplex.Hom (simplicialChains K) (singularChains M),
      Nonempty (GradedComplex.Homotopy (chainMapHom ha.bd_eq) b) ∧
      (∀ x, b.toLin x = simplicialAug K x • inc M 0 z₀ +
        b.toLin (gradedPrj (simplicialChains K).internal k x)) ∧
      (∀ x ∈ (simplicialChains K).gr k, totalBd M (b.toLin x) = 0) ∧
      ∀ x ∈ (simplicialChains K).gr k, (simplicialChains K).d x = 0 →
        b.toLin x = chainMapLin K a x := by
  obtain ⟨h, h1, h2⟩ := h
  let C := simplicialChains K
  let α := chainMapHom ha.bd_eq
  let H := C.glue fun q ↦ if q < k then h else 0
  have hH : ∀ q < k, ∀ x ∈ C.gr q, H x = h x := fun q hq x hx ↦ by
    rw [C.glue_of_mem _ hx, ite_eq_left hq]
  have hH0 : ∀ q, k ≤ q → ∀ x ∈ C.gr q, H x = 0 := fun q hq x hx ↦ by
    rw [C.glue_of_mem _ hx, ite_eq_right (by omega)]
    rfl
  have hHm : ∀ q, ∀ x ∈ C.gr q, H x ∈ (singularChains M).gr (q + 1) := fun q x hx ↦ by
    rcases lt_or_ge q k with hq | hq
    · rw [hH q hq x hx]
      exact h1 q x hx
    · rw [hH0 q hq x hx]
      exact Submodule.zero_mem _
  have hdd : ∀ x, totalBd M (totalBd M x) = 0 := (singularChains M).d_d
  let b : GradedComplex.Hom C (singularChains M) :=
    { toLin := α.toLin + (totalBd M ∘ₗ H + H ∘ₗ C.d)
      mem := fun q x hx ↦ by
        refine Submodule.add_mem _ (α.mem q x hx) (Submodule.add_mem _
          ((singularChains M).d_mem q _ (hHm q x hx)) ?_)
        cases q with
        | zero => rw [LinearMap.comp_apply, C.d_zero x hx, map_zero]; exact Submodule.zero_mem _
        | succ q => exact hHm q _ (C.d_mem q x hx)
      comm := fun x ↦ by
        change α.toLin (C.d x) + (totalBd M (H (C.d x)) + H (C.d (C.d x))) =
          totalBd M (α.toLin x + (totalBd M (H x) + H (C.d x)))
        rw [C.d_d, map_zero, add_zero, map_add, map_add, hdd, zero_add, α.comm]
        rfl }
  have hb : ∀ x, b.toLin x = α.toLin x + (totalBd M (H x) + H (C.d x)) := fun _ ↦ rfl
  have hlt : ∀ q < k, ∀ x ∈ C.gr q, b.toLin x = simplicialAug K x • inc M 0 z₀ := by
    intro q hq x hx
    have h3 : H (C.d x) = h (C.d x) := by
      cases q with
      | zero => rw [C.d_zero x hx, map_zero, map_zero]
      | succ q => exact hH q (by omega) _ (C.d_mem q x hx)
    rw [hb, h3, hH q hq x hx, h2 q hq x hx]
    change chainMapLin K a x + _ = _
    rw [← add_assoc, add_self_zero, zero_add]
  refine ⟨b, ⟨⟨H, hHm, fun x ↦ ?_⟩⟩, GradedComplex.hom_ext (C := C) (f := b.toLin)
    (g := (simplicialAug K).smulRight (inc M 0 z₀) + b.toLin ∘ₗ gradedPrj C.internal k)
    fun q x hx ↦ ?_, fun x hx ↦ ?_, fun x hx hd ↦ ?_⟩
  · change totalBd M (H x) + H (C.d x) = α.toLin x + b.toLin x
    rw [hb, ← add_assoc, add_self_zero, zero_add]
  · change _ = simplicialAug K x • inc M 0 z₀ + b.toLin (gradedPrj C.internal k x)
    rcases lt_trichotomy q k with hq | rfl | hq
    · rw [gradedPrj_of_mem_ne _ hq.ne hx, map_zero, add_zero, hlt q hq x hx]
    · rw [gradedPrj_of_mem _ hx, simplicialAug_pos K (by omega) x hx, zero_smul, zero_add]
    · rw [chains_eq_zero hK hq x hx, map_zero, map_zero, map_zero, map_zero, zero_smul, add_zero]
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    refine (b.comm x).symm.trans ?_
    rw [hlt l (Nat.lt_succ_self l) _ (C.d_mem l x hx), simplicialAug_d, zero_smul]
  · rw [hb, hH0 k le_rfl x hx, hd, map_zero, map_zero, add_zero, add_zero]
    rfl

/-- **The van Kampen obstruction and intersection numbers**, in terms of an equivariant diagonal
cocycle of `M`. -/
theorem vanKampen_eq_gram_of_cocycle (hf : IsEquivDiagonal (k + k) f) (hk : 1 ≤ k)
    (hφ : ∃ φ : Cochain (M × M) (k + k), IsDiagonalCocycle φ)
    (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) (ha : IsHomologicalEmbedding K k a) {z₀ : Chain M 0}
    (hz₀ : augm z₀ = 1) (h : IsNullOnSkeleton K k a z₀) :
    ∃ ψ : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] H M k,
      (∀ z ∈ (simplicialChains K).gr k, (simplicialChains K).d z = 0 →
        IsCls (prj M k (chainMapLin K a z)) (ψ z)) ∧
      ∃ hc : gramCochain K k ψ ∈ (deletedProduct K).cocycles ⊥ (k + k),
        (deletedProduct K).cls ⊥ (k + k) ⟨gramCochain K k ψ, hc⟩ =
          InvolutiveComplex.tPow (isAugmentation_deletedAug K) (k + k) := by
  obtain ⟨b, ⟨hab⟩, hdec, hbd, hcyc⟩ := exists_constant_on_skeleton hK hk ha h
  let C := simplicialChains K
  let p := gradedPrj C.internal k
  have hpm : ∀ x, p x ∈ C.gr k := gradedPrj_mem _ k
  let e := inc M 0 z₀
  let u := familyFunctional f (k + k)
  let g : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] Total M := b.toLin ∘ₗ p
  have hg : ∀ x, inc M k (prj M k (g x)) = g x := fun x ↦ by
    obtain ⟨c, hc⟩ := b.mem k _ (hpm x)
    rw [show g x = inc M k c from hc.symm, prj_inc]
  have hgd : ∀ x, totalBd M (g x) = 0 := fun x ↦ hbd _ (hpm x)
  -- The classes of the images of the faces.
  have hcyc' : ∀ x, IsCyc k (prj M k (g x)) := fun x ↦ by
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    change bd M l _ = 0
    rw [← prj_totalBd, hgd, map_zero]
  choose c hc using fun s : K.faces ↦ (hcyc' (Finsupp.single s 1)).exists_isCls
  have hψ : ∀ x, IsCls (prj M k (g x)) (onCells c x) := fun x ↦ by
    induction x using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact isCls_zero
    | add x y hx hy =>
      rw [map_add, map_add, map_add]
      exact hx.add hy
    | single s r =>
      have hr : r = 0 ∨ r = 1 := by revert r; decide
      rcases hr with rfl | rfl
      · rw [Finsupp.single_zero, map_zero, map_zero, map_zero]
        exact isCls_zero
      · rw [onCells_single]
        exact hc s
  refine ⟨onCells c, fun z hz hd ↦ ?_, ?_⟩
  · have h1 := hψ z
    rwa [show g z = chainMapLin K a z from
      (congrArg b.toLin (gradedPrj_of_mem _ hz)).trans (hcyc z hz hd)] at h1
  -- The cochains on the tensor square.
  let β : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := u ∘ₗ totalCross M e ∘ₗ g
  let Λ : SquareSpace K →ₗ[𝔽₂] 𝔽₂ := TensorProduct.lift (((totalCross M).compr₂ u).compl₁₂ g g)
  let v : SquareSpace K →ₗ[𝔽₂] 𝔽₂ :=
    TensorProduct.lift ((LinearMap.mul 𝔽₂ 𝔽₂).compl₁₂ (simplicialAug K) β)
  have hΛ : ∀ x y, Λ (x ⊗ₜ y) = u (totalCross M (g x) (g y)) := fun _ _ ↦ rfl
  have hv : ∀ x y, v (x ⊗ₜ y) = simplicialAug K x * u (totalCross M e (g y)) := fun _ _ ↦ rfl
  have hee : u (totalCross M e e) = 1 := by
    rw [familyFunctional_cross f (n := 0) rfl (Nat.zero_le _), ev_cross_self hf.equiv hf.vertex,
      hz₀]
  have hge : ∀ x, u (totalCross M (g x) e) = u (totalCross M e (g x)) := fun x ↦ by
    have h1 := (InvolutiveComplex.mem_cocycles.1 hf.equiv.absolute_mem).2 (totalCross M (g x) e)
    change u (totalBd (M × M) _) = _ + u (totalPush (swapMap M) _) at h1
    rw [totalCross_d, hgd, totalBd_zero, map_zero, map_zero, LinearMap.zero_apply, add_zero,
      map_zero, totalCross_swap] at h1
    exact add_eq_zero_iff.1 h1.symm
  have hgdy : ∀ y, g (C.d y) = 0 := fun y ↦ by
    change b.toLin (p (C.d y)) = 0
    rw [show p (C.d y) = C.d (gradedPrj C.internal (k + 1) y) from C.gradedPrj_d k y,
      chains_eq_zero hK (Nat.lt_succ_self k) _ (gradedPrj_mem _ _ y), map_zero, map_zero]
  have hsq : ∀ z, u (shuffleLin M (b.square.toLin z)) =
      squareAug K z + C.square.coboundary v z + Λ z := by
    refine LinearMap.congr_fun (f := u ∘ₗ shuffleLin M ∘ₗ b.square.toLin)
      (g := squareAug K + C.square.coboundary v + Λ) (TensorProduct.ext' fun x y ↦ ?_)
    change u (totalCross M (b.toLin x) (b.toLin y)) =
      simplicialAug K x * simplicialAug K y + C.square.coboundary v (x ⊗ₜ y) + Λ (x ⊗ₜ y)
    rw [InvolutiveComplex.coboundary_apply, GradedComplex.square_d_tmul,
      GradedComplex.square_swap_tmul, map_add, hv, hv, hv, hv, hΛ, hgdy, simplicialAug_d,
      hdec x, hdec y]
    change u (totalCross M (simplicialAug K x • e + g x) (simplicialAug K y • e + g y)) = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hge, hee, map_zero,
      smul_eq_mul]
    ring
  have hvm : v ∈ C.square.cochains ⊥ (k + k) := by
    refine ⟨fun x hx ↦ by rw [(Submodule.mem_bot _).1 hx, map_zero], fun q hq x hx ↦
      (Submodule.mem_bot 𝔽₂).1 (GradedComplex.squareGr_le (fun i j hij x hx y hy ↦ ?_) x hx)⟩
    rw [Submodule.mem_bot, hv]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [show g y = 0 from (congrArg b.toLin (gradedPrj_of_mem_ne _ (by omega) hy)).trans
        (map_zero _), map_zero, map_zero, mul_zero]
    · rw [simplicialAug_pos K hi x hx, zero_mul]
  -- Comparison of the two chain maps.
  have h1 := pullback_eq_of_square (shuffleHom M) hab (k + k)
    ((squareComplex M).cls ⊥ (k + k) ⟨u, hf.equiv.absolute_mem⟩)
  rw [InvolutiveComplex.Hom.pullback_cls, InvolutiveComplex.Hom.pullback_cls,
    InvolutiveComplex.cls_eq_cls] at h1
  obtain ⟨w, hw, hd⟩ := h1
  let ι := deletedInclusion K
  let W := (w + v) ∘ₗ ι.toLin
  have hW : W ∈ (deletedProduct K).cochains ⊥ (k + k) :=
    ι.comp_mem_cochains bot_le (Submodule.add_mem _ hw hvm)
  have hgram : ∀ q : DeletedCells K, gramCochain K k (onCells c) (Finsupp.single q 1) =
      Λ (ι.toLin (Finsupp.single q 1)) := fun q ↦ by
    have hz : ∀ s ∈ K.faces, s.card ≠ k + 1 → g (cell K s) = 0 := fun s hs h2 ↦ by
      have h3 := face_card_pos hs
      refine (congrArg b.toLin (gradedPrj_of_mem_ne _ (p := s.card - 1) (by omega)
        (cell_mem_degPart K fun _ ↦ by omega))).trans (map_zero _)
    rw [deletedInclusion_single, hΛ, gramCochain, onCells_single]
    split_ifs with h2
    · rw [intersectionForm_eq hφ (hψ _) (hψ _), ← hg (cell K q.1.1), ← hg (cell K q.1.2),
        familyFunctional_cross f (n := k + k) rfl le_rfl, hf.top_eq, prj_inc, prj_inc]
      rfl
    · rcases not_and_or.1 h2 with h2 | h2
      · rw [hz _ q.2.1 h2, map_zero, LinearMap.zero_apply, map_zero]
      · rw [hz _ q.2.2.1 h2, map_zero, map_zero]
  have hDW : (deletedProduct K).coboundary W = gramCochain K k (onCells c) + deletedAug K := by
    refine LinearMap.ext (cells_ext fun q ↦ ?_)
    have h3 := LinearMap.congr_fun (diagonalFunctional_deleted_of_embedding hf ha hK)
      (Finsupp.single q 1)
    have h4 : u (shuffleLin M ((chainMapHom ha.bd_eq).square.toLin
        (ι.toLin (Finsupp.single q 1)))) = 0 := h3
    rw [ι.coboundary_comp, map_add, hd, LinearMap.add_apply, hgram]
    change u (shuffleLin M ((chainMapHom ha.bd_eq).square.toLin (ι.toLin (Finsupp.single q 1)))) +
      u (shuffleLin M (b.square.toLin (ι.toLin (Finsupp.single q 1)))) +
        C.square.coboundary v (ι.toLin (Finsupp.single q 1)) =
          _ + squareAug K (ι.toLin (Finsupp.single q 1))
    rw [h4, hsq]
    have h5 := add_self_zero (C.square.coboundary v (ι.toLin (Finsupp.single q 1)))
    linear_combination h5
  have hε := (isAugmentation_deletedAug K).mem_cocycles (k + k)
  have hmem : gramCochain K k (onCells c) ∈ (deletedProduct K).cocycles ⊥ (k + k) := by
    have h3 : gramCochain K k (onCells c) = (deletedProduct K).coboundary W + deletedAug K := by
      rw [hDW, add_assoc, add_self_zero, add_zero]
    rw [h3]
    exact Submodule.add_mem _ ((deletedProduct K).coboundaries_le
      (deletedProduct K).stable_bot _ ⟨W, hW, rfl⟩) hε
  exact ⟨hmem, ((deletedProduct K).cls_eq_cls).2 ⟨W, hW, hDW⟩⟩

/-! ### The condition on the skeleton in terms of homology -/

/-- The condition on the skeleton of dimension `k - 1` holds if and only if `a_*` is zero on the
homology of `K` in the degrees `j` with `0 < j < k`, and the image of every vertex is homologous
to `z₀`. -/
theorem exists_homotopy_iff (hk : 1 ≤ k) (ha : IsHomologicalEmbedding K k a) (z₀ : Chain M 0) :
    IsNullOnSkeleton K k a z₀ ↔ (∀ v, {v} ∈ K.faces → ∃ y, bd M 0 y = a 0 {v} + z₀) ∧
      ∀ j, 0 < j → j < k → ∀ z ∈ (simplicialChains K).gr j, (simplicialChains K).d z = 0 →
        ∃ y, bd M j y = prj M j (chainMapLin K a z) := by
  have hv : ∀ v, {v} ∈ K.faces → chainMapLin K a (cell K {v}) + simplicialAug K (cell K {v}) •
      inc M 0 z₀ = inc M 0 (a 0 {v} + z₀) := fun v hv ↦ by
    rw [chainMapLin_cell hv (Finset.card_singleton v), simplicialAug_cell hv,
      ite_eq_left (Finset.card_singleton v), one_smul, map_add]
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun v hv' ↦ ?_, fun j hj hjk z hz hd ↦ ?_⟩
    · have h3 := h2 0 (by omega) _ (cell_vertex_mem (v := v))
      rw [(simplicialChains K).d_zero _ cell_vertex_mem, map_zero, add_zero, hv v hv'] at h3
      refine ⟨prj M 1 (h (cell K {v})), ?_⟩
      rw [← prj_totalBd, h3, prj_inc]
    · have h3 := h2 j hjk z hz
      rw [hd, map_zero, add_zero, simplicialAug_pos K hj z hz, zero_smul, add_zero] at h3
      exact ⟨prj M (j + 1) (h z), by rw [← prj_totalBd, h3]⟩
  · rintro ⟨h0, h1⟩
    let α := chainMapHom ha.bd_eq
    let c := constHom K (E := singularChains M) (inc M 0 z₀) ⟨z₀, rfl⟩
    obtain ⟨h, h2, h3⟩ := GradedComplex.exists_nullHomotopy (C := simplicialChains K)
      (E := singularChains M) (φ := α.toLin + c.toLin)
      (fun q x hx ↦ Submodule.add_mem _ (α.mem q x hx) (c.mem q x hx)) (fun x ↦ by
        rw [LinearMap.add_apply, LinearMap.add_apply, map_add, c.comm, α.comm])
    refine ⟨h, h2, fun q hq x hx ↦ h3 q (fun z hz hd ↦ ?_) x hx⟩
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · refine degPart_le (f := α.toLin + c.toLin) (N := LinearMap.range (totalBd M))
        (fun s hs ↦ ?_) z hz
      have h4 := face_card_pos s.2
      obtain ⟨v, hv'⟩ := Finset.card_eq_one.1 (show s.1.card = 1 by omega)
      obtain ⟨y, hy⟩ := h0 v (hv' ▸ s.2)
      refine ⟨inc M 1 y, ?_⟩
      rw [totalBd_succ, hy, ← hv v (hv' ▸ s.2), ← cell_coe, hv']
      rfl
    · obtain ⟨y, hy⟩ := h1 q hq0 hq z hz hd
      obtain ⟨x', hx'⟩ : chainMapLin K a z ∈ LinearMap.range (inc M q) := α.mem q z hz
      refine ⟨inc M (q + 1) y, ?_⟩
      change totalBd M _ = chainMapLin K a z + simplicialAug K z • inc M 0 z₀
      rw [totalBd_succ, hy, ← hx', prj_inc, simplicialAug_pos K hq0 z hz, zero_smul, add_zero]

/-! ### Manifolds -/

variable [T2Space M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

include E in
/-- **The van Kampen obstruction and intersection numbers.** Let `K` be a simplicial complex of
dimension at most `k`, where `k ≥ 1`, and let `a` be a homological `ℤ/2`-embedding of `K` in a
manifold `M` of dimension `2k` such that the restriction of `a` to the `(k - 1)`-skeleton is chain
homotopic to a map that sends all vertices to the same chain `z₀` with an odd number of points, and
all faces of positive dimension to zero. Then there is a linear map `ψ : C_k(K) → H_k(M)` that maps
every cycle `z` to the class of `a(z)`, such that the cochain `(s, t) ↦ Ω_M(ψ(s), ψ(t))` on pairs of
disjoint faces of dimension `k` represents the van Kampen obstruction `t^{2k}` of `K`. The map `ψ`
is defined on the space of all chains, and only its values on chains of dimension `k` matter. -/
theorem vanKampen_eq_gram (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) (ha : IsHomologicalEmbedding K k a) {z₀ : Chain M 0}
    (hz₀ : augm z₀ = 1) (h : IsNullOnSkeleton K k a z₀) :
    ∃ ψ : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] H M k,
      (∀ z ∈ (simplicialChains K).gr k, (simplicialChains K).d z = 0 →
        IsCls (prj M k (chainMapLin K a z)) (ψ z)) ∧
      ∃ hc : gramCochain K k ψ ∈ (deletedProduct K).cocycles ⊥ (k + k),
        (deletedProduct K).cls ⊥ (k + k) ⟨gramCochain K k ψ, hc⟩ =
          InvolutiveComplex.tPow (isAugmentation_deletedAug K) (k + k) := by
  have hφ := exists_isDiagonalCocycle (M := M) (E := E) (m := k + k) (by omega) (by omega)
  obtain ⟨f, h1, h2, h3⟩ := (isDiagonalCocycle_diagonalCocycle hφ).exists_isEquivCocycle
    (E := E) (by omega) (by omega)
  exact vanKampen_eq_gram_of_cocycle ⟨h1, h2, h3⟩ hk hφ hK ha hz₀ h

include E in
/-- The version in terms of homology: the map `a_*` is zero on `H_j(K; ℤ/2)` for `0 < j < k`, and
the images of any two vertices are homologous. -/
theorem vanKampen_eq_gram_of_homology (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) (hne : K.faces.Nonempty)
    (ha : IsHomologicalEmbedding K k a)
    (h0 : ∀ v v', {v} ∈ K.faces → {v'} ∈ K.faces → ∃ y, bd M 0 y = a 0 {v} + a 0 {v'})
    (h1 : ∀ j, 0 < j → j < k → ∀ z ∈ (simplicialChains K).gr j, (simplicialChains K).d z = 0 →
      ∃ y, bd M j y = prj M j (chainMapLin K a z)) :
    ∃ ψ : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] H M k,
      (∀ z ∈ (simplicialChains K).gr k, (simplicialChains K).d z = 0 →
        IsCls (prj M k (chainMapLin K a z)) (ψ z)) ∧
      ∃ hc : gramCochain K k ψ ∈ (deletedProduct K).cocycles ⊥ (k + k),
        (deletedProduct K).cls ⊥ (k + k) ⟨gramCochain K k ψ, hc⟩ =
          InvolutiveComplex.tPow (isAugmentation_deletedAug K) (k + k) := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨v, hv⟩ := face_nonempty hs
  have hv' : {v} ∈ K.faces :=
    (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  exact vanKampen_eq_gram (E := E) hk hE hK ha (ha.augm_eq v hv')
    ((exists_homotopy_iff hk ha _).2 ⟨fun w hw ↦ h0 w v hw hv', h1⟩)

include E in
/-- The version for a connected complex `K` with `H_j(K; ℤ/2) = 0` for `0 < j < k`. Here `K` is
connected if the sum of any two vertices is a boundary. -/
theorem vanKampen_eq_gram_of_connected (hk : 1 ≤ k) (hE : Module.finrank ℝ E = 2 * k)
    (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) (hne : K.faces.Nonempty)
    (ha : IsHomologicalEmbedding K k a)
    (h0 : ∀ v v', {v} ∈ K.faces → {v'} ∈ K.faces →
      ∃ y, (simplicialChains K).d y = cell K {v} + cell K {v'})
    (h1 : ∀ j, 0 < j → j < k → ∀ z ∈ (simplicialChains K).gr j, (simplicialChains K).d z = 0 →
      ∃ y, (simplicialChains K).d y = z) :
    ∃ ψ : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] H M k,
      (∀ z ∈ (simplicialChains K).gr k, (simplicialChains K).d z = 0 →
        IsCls (prj M k (chainMapLin K a z)) (ψ z)) ∧
      ∃ hc : gramCochain K k ψ ∈ (deletedProduct K).cocycles ⊥ (k + k),
        (deletedProduct K).cls ⊥ (k + k) ⟨gramCochain K k ψ, hc⟩ =
          InvolutiveComplex.tPow (isAugmentation_deletedAug K) (k + k) := by
  have hb : ∀ j y, bd M j (prj M (j + 1) (chainMapLin K a y)) =
      prj M j (chainMapLin K a ((simplicialChains K).d y)) := fun j y ↦ by
    rw [← prj_totalBd]
    exact congrArg (prj M j) ((chainMapHom ha.bd_eq).comm y).symm
  refine vanKampen_eq_gram_of_homology (E := E) hk hE hK hne ha (fun v v' hv hv' ↦ ?_)
    fun j hj hjk z hz hd ↦ ?_
  · obtain ⟨y, hy⟩ := h0 v v' hv hv'
    exact ⟨_, by rw [hb 0 y, hy, map_add, map_add, chainMapLin_cell hv (Finset.card_singleton v),
      chainMapLin_cell hv' (Finset.card_singleton v'), prj_inc, prj_inc]⟩
  · obtain ⟨y, hy⟩ := h1 j hj hjk z hz hd
    exact ⟨_, by rw [hb j y, hy]⟩

end TopComb.EquivariantDiagonal
