module

public import TopComb.EquivariantDiagonal.AlmostEmbedding
public import TopComb.EquivariantDiagonal.ManifoldEquivariantClass
public import TopComb.EquivariantDiagonal.SimplicialSquare

/-!
# The square of a chain map from simplicial to singular chains

All coefficients are in the field with two elements.

* `singularChains M`: the singular chain complex of a space `M`.
* `shuffleHom M`: the shuffle product `C(M) ⊗ C(M) → C(M × M)` as an equivariant chain map, where
  the group with two elements exchanges the factors on both sides.
* `chainMapHom`: the chain map `C(K) → C(M)` that is given by the images of the faces of a
  simplicial complex `K`.
* `diagonalFunctional_deleted`: for a homological almost embedding of `K` in a manifold, an
  equivariant cocycle of the diagonal pulls back to zero on the deleted product of `K`. The same is
  true for a homological embedding of a complex of dimension `k` in a manifold of dimension `2k`
  (`diagonalFunctional_deleted_of_embedding`).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Set TopComb TopComb.InvolutionDegree

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {M : Type} [TopologicalSpace M]

variable (M) in
/-- The singular chain complex of a space modulo two. -/
def singularChains : GradedComplex (Total M) where
  gr q := LinearMap.range (inc M q)
  d := totalBd M
  internal := isInternal_range_inc
  d_mem := (singularComplex (.id M) fun _ ↦ rfl).d_mem
  d_zero := (singularComplex (.id M) fun _ ↦ rfl).d_zero
  d_d := (singularComplex (.id M) fun _ ↦ rfl).d_d

/-! ### The shuffle product -/

variable (M) in
/-- The cross product on the direct sums of the chain groups. -/
def totalCross : Total M →ₗ[𝔽₂] Total M →ₗ[𝔽₂] Total (M × M) :=
  DirectSum.toModule 𝔽₂ ℕ _ fun p ↦ LinearMap.flip (DirectSum.toModule 𝔽₂ ℕ _ fun q ↦
    LinearMap.flip ((cross (rfl : p + q = p + q)).compr₂ (inc (M × M) (p + q))))

theorem totalCross_inc {p q n : ℕ} (h : p + q = n) (c : Chain M p) (c' : Chain M q) :
    totalCross M (inc M p c) (inc M q c') = inc (M × M) n (cross h c c') := by
  subst h
  rw [totalCross, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

variable (M) in
/-- The shuffle product on the tensor square. -/
def shuffleLin : Total M ⊗[𝔽₂] Total M →ₗ[𝔽₂] Total (M × M) := TensorProduct.lift (totalCross M)

theorem shuffleLin_tmul (x y : Total M) : shuffleLin M (x ⊗ₜ y) = totalCross M x y := rfl

/-- Bilinear maps on the direct sums of the chain groups agree if they agree on homogeneous
chains. -/
theorem total_ext₂ {B : Type} [AddCommGroup B] [Module 𝔽₂ B]
    {b b' : Total M →ₗ[𝔽₂] Total M →ₗ[𝔽₂] B}
    (h : ∀ p c q c', b (inc M p c) (inc M q c') = b' (inc M p c) (inc M q c')) (x y : Total M) :
    b x y = b' x y :=
  LinearMap.congr_fun (LinearMap.congr_fun
    (total_ext fun p c ↦ total_ext fun q c' ↦ h p c q c') x) y

theorem totalCross_d (x y : Total M) : totalBd (M × M) (totalCross M x y) =
    totalCross M (totalBd M x) y + totalCross M x (totalBd M y) := by
  refine total_ext₂ (b := (totalCross M).compr₂ (totalBd (M × M)))
    (b' := (totalCross M) ∘ₗ totalBd M + (totalCross M).compl₂ (totalBd M))
    (fun p c q c' ↦ ?_) x y
  change totalBd (M × M) (totalCross M (inc M p c) (inc M q c')) =
    totalCross M (totalBd M (inc M p c)) (inc M q c') +
      totalCross M (inc M p c) (totalBd M (inc M q c'))
  rcases p with _ | p <;> rcases q with _ | q
  · rw [totalCross_inc (n := 0) rfl, totalBd_zero, totalBd_zero, totalBd_zero, map_zero, map_zero,
      LinearMap.zero_apply, add_zero]
  · rw [totalCross_inc (n := q + 1) (by omega), totalBd_succ, totalBd_zero, totalBd_succ, map_zero,
      LinearMap.zero_apply, totalCross_inc (n := q) (by omega), bd_cross_zero_left (by omega)]
    exact (zero_add _).symm
  · rw [totalCross_inc (n := p + 1) (by omega), totalBd_succ, totalBd_zero, totalBd_succ, map_zero,
      totalCross_inc (n := p) (by omega), bd_cross_zero_right (by omega)]
    exact (add_zero _).symm
  · rw [totalCross_inc (n := p + 1 + q + 1) (by omega), totalBd_succ, totalBd_succ, totalBd_succ,
      totalCross_inc (n := p + 1 + q) (by omega), totalCross_inc (n := p + 1 + q) (by omega),
      ← map_add, bd_cross (by omega)]

theorem totalCross_swap (x y : Total M) :
    totalPush (swapMap M) (totalCross M x y) = totalCross M y x := by
  refine total_ext₂ (b := (totalCross M).compr₂ (totalPush (swapMap M)))
    (b' := (totalCross M).flip) (fun p c q c' ↦ ?_) x y
  change totalPush (swapMap M) (totalCross M (inc M p c) (inc M q c')) =
    totalCross M (inc M q c') (inc M p c)
  rw [totalCross_inc rfl, totalPush_inc, swapMap_eq, push_swap_cross rfl (Nat.add_comm q p),
    totalCross_inc (Nat.add_comm q p)]

variable (M) in
/-- The singular chain complex of `M × M` with the exchange of the factors. -/
abbrev squareComplex : InvolutiveComplex (Total (M × M)) :=
  singularComplex (swapMap M) fun z ↦ Prod.swap_swap z

variable (M) in
/-- **The shuffle product** `C(M) ⊗ C(M) → C(M × M)` as an equivariant chain map. -/
def shuffleHom : InvolutiveComplex.Hom (singularChains M).square (squareComplex M) where
  toLin := shuffleLin M
  mem q := GradedComplex.squareGr_le fun i j hij x hx y hy ↦ by
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    rw [shuffleLin_tmul, totalCross_inc hij]
    exact ⟨_, rfl⟩
  comm := LinearMap.congr_fun (f := shuffleLin M ∘ₗ (singularChains M).squareD)
    (g := totalBd (M × M) ∘ₗ shuffleLin M) (TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, GradedComplex.squareD_tmul, map_add,
        shuffleLin_tmul, shuffleLin_tmul, shuffleLin_tmul, totalCross_d]
      rfl)
  equivariant := LinearMap.congr_fun (f := shuffleLin M ∘ₗ (singularChains M).square.swap)
    (g := totalPush (swapMap M) ∘ₗ shuffleLin M) (TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, GradedComplex.square_swap_tmul,
        shuffleLin_tmul, shuffleLin_tmul, totalCross_swap])

/-! ### Chain maps from simplicial chains -/

variable {V : Type} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  {a : ∀ q, Finset V → Chain M q}

variable (K a) in
/-- The linear map from the simplicial to the singular chains with given images of the faces. -/
def chainMapLin : (K.faces →₀ 𝔽₂) →ₗ[𝔽₂] Total M :=
  onCells fun s ↦ inc M (s.1.card - 1) (a (s.1.card - 1) s.1)

omit [DecidableEq V] in
theorem chainMapLin_cell {s : Finset V} (h : s ∈ K.faces) {q : ℕ} (hq : s.card = q + 1) :
    chainMapLin K a (cell K s) = inc M q (a q s) := by
  obtain rfl : q = s.card - 1 := by omega
  rw [cell_coe K ⟨s, h⟩, chainMapLin, onCells_single]

/-- The chain map `C(K) → C(M)` given by the images of the faces of `K`. -/
def chainMapHom (ha : ∀ q, ∀ s ∈ K.faces, s.card = q + 2 →
      bd M q (a (q + 1) s) = ∑ x ∈ s, a q (s.erase x)) :
    GradedComplex.Hom (simplicialChains K) (singularChains M) where
  toLin := chainMapLin K a
  mem q := degPart_le fun s hs ↦ by
    rw [chainMapLin, onCells_single, hs]
    exact ⟨_, rfl⟩
  comm := cells_ext (f := chainMapLin K a ∘ₗ simplicialD K) (g := totalBd M ∘ₗ chainMapLin K a)
    fun s ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← cell_coe, simplicialD_cell (Or.inl s.2),
        map_sum]
      have h1 := face_card_pos s.2
      obtain ⟨q, hq⟩ : ∃ q, s.1.card = q + 1 := ⟨s.1.card - 1, by omega⟩
      rw [chainMapLin_cell s.2 hq]
      cases q with
      | zero =>
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hq
        rw [totalBd_zero, hv, Finset.sum_singleton, Finset.erase_singleton, cell_empty, map_zero]
      | succ q =>
        rw [totalBd_succ, ha q s.1 s.2 hq, map_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h2 : (s.1.erase x).card = q + 1 := by rw [Finset.card_erase_of_mem hx, hq]; rfl
        exact chainMapLin_cell ((K.isRelLowerSet_faces s.2).2 (Finset.erase_subset x s.1)
          (Finset.card_pos.1 (by omega))) h2

/-! ### The pullback of the class of the diagonal -/

variable {f : ∀ q, Cochain (M × M) q} {m k : ℕ}

theorem familyFunctional_cross (f : ∀ q, Cochain (M × M) q) {p q n : ℕ} (h : p + q = n) (hn : n ≤ m)
    (c : Chain M p) (c' : Chain M q) :
    familyFunctional f m (totalCross M (inc M p c) (inc M q c')) = ev (f n) (cross h c c') := by
  rw [totalCross_inc h, ← ev_compo, compo_familyFunctional f hn]

omit [DecidableEq V] in
/-- The functional on the tensor square of the simplicial chains that is given by an equivariant
cocycle on `M × M` and a chain map. -/
theorem familyFunctional_pairCell {s t : Finset V} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    familyFunctional f m (shuffleLin M (chainMapLin K a (cell K s) ⊗ₜ chainMapLin K a (cell K t))) =
      if s.card + t.card ≤ m + 2 then pairValue f a s t else 0 := by
  have h1 := face_card_pos hs
  have h2 := face_card_pos ht
  obtain ⟨p, hp⟩ : ∃ p, s.card = p + 1 := ⟨s.card - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, t.card = q + 1 := ⟨t.card - 1, by omega⟩
  rw [chainMapLin_cell hs hp, chainMapLin_cell ht hq, shuffleLin_tmul]
  split_ifs with h
  · rw [familyFunctional_cross f rfl (by omega), pairValue_eq hp hq rfl]
  · rw [totalCross_inc rfl, ← ev_compo, compo_familyFunctional_of_lt f (by omega), ev_zero]

/-- The equivariant chain map `C(K_Δ) → C(M × M)` that is given by a chain map `C(K) → C(M)`. -/
def deletedSquare (b : GradedComplex.Hom (simplicialChains K) (singularChains M)) :
    InvolutiveComplex.Hom (deletedProduct K) (squareComplex M) :=
  ((shuffleHom M).comp b.square).comp (deletedInclusion K)

theorem deletedSquare_single (b : GradedComplex.Hom (simplicialChains K) (singularChains M))
    (p : DeletedCells K) : (deletedSquare b).toLin (Finsupp.single p 1) =
      shuffleLin M (b.toLin (cell K p.1.1) ⊗ₜ b.toLin (cell K p.1.2)) := by
  change shuffleLin M (b.square.toLin ((deletedInclusion K).toLin _)) = _
  rw [deletedInclusion_single, GradedComplex.Hom.square_tmul]

/-- For a homological almost embedding, an equivariant cocycle of the diagonal pulls back to zero on
the deleted product. -/
theorem diagonalFunctional_deleted (hf : IsEquivCocycle (swapMap M) (offDiag M) m f)
    (ha : IsHomologicalAlmostEmbedding K a) :
    familyFunctional f m ∘ₗ (deletedSquare (chainMapHom ha.bd_eq)).toLin = 0 :=
  LinearMap.ext (cells_ext (g := 0) fun p ↦ by
    rw [LinearMap.comp_apply, deletedSquare_single]
    refine (familyFunctional_pairCell p.2.1 p.2.2.1).trans ?_
    split_ifs with h
    · exact pairValue_disjoint_of_almost hf ha p.2.1 p.2.2.1 p.2.2.2 h
    · rfl)

/-- For a homological embedding of a complex of dimension at most `k` in a manifold of dimension
`2k`, an equivariant cocycle of the diagonal pulls back to zero on the deleted product. -/
theorem diagonalFunctional_deleted_of_embedding (hf : IsEquivDiagonal (k + k) f)
    (ha : IsHomologicalEmbedding K k a) (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) :
    familyFunctional f (k + k) ∘ₗ (deletedSquare (chainMapHom ha.bd_eq)).toLin = 0 :=
  LinearMap.ext (cells_ext (g := 0) fun p ↦ by
    rw [LinearMap.comp_apply, deletedSquare_single]
    refine (familyFunctional_pairCell p.2.1 p.2.2.1).trans ?_
    split_ifs with h
    · exact pairValue_disjoint hf ha hK p.2.1 p.2.2.1 p.2.2.2
    · rfl)

end TopComb.EquivariantDiagonal
