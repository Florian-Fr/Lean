module

public import TopComb.TolerantTverberg.Dimension.CancelPL
public import TopComb.TolerantTverberg.Dimension.Main

/-!
# The lemmas on the maps of the `s`-skeleton

The proof of Theorem B.1 uses the steps in `TopComb.TolerantTverberg.Dimension.Interfaces`. Here
they are combined to the statements on maps of the `s`-skeleton to the half-space, for
`d = r k = e + 1` and `s = (r - 1) k`.

* `exists_isHalfSpaceMap_interNum_eq_add` (Lemma B.3): piecewise linear maps `f_z` with prescribed
  changes of the intersection numbers, for all `r ≥ 2` and `k ≥ 2`.
* `exists_forall_exists_interNum_eq_zero` (Proposition B.5): for `n ≥ ℓ^8` vertices and
  `(r, k) ≠ (2, 2)` there is a `z` such that every candidate center has a balanced extension with
  intersection number `0` under `f_z`.
* `exists_isHalfSpaceMap_iInter_eq_empty` (Lemma B.7): the `r`-fold points on the balanced tuples
  with intersection number `0` can be removed, for `(r, k) ≠ (2, 2)`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r k e : ℕ}

/-- The maps `f_z` with the signs `η = κ · facetSign · ε`, where `κ = ±1` is one sign and
`ε(U) = ±1` depends only on the `r`-tuple `U` of facets. -/
theorem exists_sign_exists_isHalfSpaceMap (hr : 2 ≤ r) (hk : 2 ≤ k) (he : r * k = e + 1)
    (N : ℕ) :
    ∃ (κ : ℤ) (ε : (Fin r → Finset (Fin (N + 1))) → ℤ), (κ = 1 ∨ κ = -1) ∧
      (∀ U, ε U = 1 ∨ ε U = -1) ∧
      ∀ (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ),
        IsConeData r ((r - 1) * k) g a → ∀ z : Finset (Finset (Fin (N + 1))) → ℤ,
        ∃ f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
          IsHalfSpaceMap r ((r - 1) * k) (skelCard N ((r - 1) * k + 1)) f ∧
          IsGP (skelCard N ((r - 1) * k + 1)) (fun _ : Fin r => (r - 1) * k) f ∧
          ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple ((r - 1) * k + 1) A →
            interNum f A = interNum (coneMap ((r - 1) * k) g a) A +
              ∑ w ∈ Fintype.piFinset A,
                κ * facetSign A w * ε (facets A w) * z (univ.image (facets A w)) := by
  have hs : 2 ≤ (r - 1) * k := hk.trans (Nat.le_mul_of_pos_left k (by omega))
  have hrs : r * ((r - 1) * k) = (r - 1) * (e + 1) := by rw [← he]; ring
  set s := (r - 1) * k
  obtain ⟨κ, hκ, hcollar⟩ := collarStmt_of_two_le (by omega) hs hrs
  obtain ⟨ε, hε, hhom⟩ :=
    homotopyStmt_of_le hr (by omega) he (fingerStmt_of_le hr hk he) N
  refine ⟨κ, ε, hκ, hε, fun g a hga z => ?_⟩
  obtain ⟨g', G, hg', hG, hGz⟩ := hhom _ hga.isGP_base z
  obtain ⟨f₁, hf₁, hf₁gp, hf₁c⟩ := hcollar N _ _ g' G
    (isHalfSpaceMap_coneMap (by omega) (by omega) hrs hga) hga.isGPCont
    (fun q hq => coneMap_of_card_le (mem_space_skelCard.1 hq).2) hga.isGP_base hg' hG
  obtain ⟨f₂, hf₂, hf₂gp, hf₂c⟩ := plStmt_of_one_le (by omega) hrs N f₁ hf₁ hf₁gp
  refine ⟨f₂, hf₂, hf₂gp, fun A hA => ?_⟩
  rw [hf₂c A hA, hf₁c A hA, mul_sum]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have hU : IsTuple s (facets A w) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [facets, card_erase_of_mem (Fintype.mem_piFinset.1 hw i), hA.1 i, Nat.add_sub_cancel]
    · exact (hA.2 hij).mono (erase_subset _ _) (erase_subset _ _)
  rw [hGz _ hU]
  ring

/-- **Lemma B.3 of arXiv:2612.30206**, for `r ≥ 2` and `k ≥ 2`. There are signs `η = ±1` such that
for every cone map `f₀ = coneMap s g a` in general position and all integers `z`, indexed by the
unordered `r`-tuples of facets, there is a piecewise linear half-space map `f_z` in general position
on the `s`-skeleton with the intersection numbers (B.5) on balanced tuples: that of `f₀` plus the
sum of the numbers `η z_U` over the choices `U` of one facet of each `A_i`. A choice is given by the
omitted vertices `w_i ∈ A_i`; different choices give different `U` (`image_facets_injOn`). A
half-space map has `f_z⁻¹(H) = L` and no global `r`-fold points on `L`. -/
theorem exists_isHalfSpaceMap_interNum_eq_add (hr : 2 ≤ r) (hk : 2 ≤ k) (he : r * k = e + 1)
    (N : ℕ) :
    ∃ η : (Fin r → Finset (Fin (N + 1))) → (Fin r → Fin (N + 1)) → ℤ,
      (∀ A w, η A w = 1 ∨ η A w = -1) ∧
      ∀ (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ),
        IsConeData r ((r - 1) * k) g a → ∀ z : Finset (Finset (Fin (N + 1))) → ℤ,
        ∃ f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
          IsHalfSpaceMap r ((r - 1) * k) (skelCard N ((r - 1) * k + 1)) f ∧
          IsGP (skelCard N ((r - 1) * k + 1)) (fun _ : Fin r => (r - 1) * k) f ∧
          ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple ((r - 1) * k + 1) A →
            interNum f A = interNum (coneMap ((r - 1) * k) g a) A +
              ∑ w ∈ Fintype.piFinset A, η A w * z (univ.image (facets A w)) := by
  obtain ⟨κ, ε, hκ, hε, h⟩ := exists_sign_exists_isHalfSpaceMap hr hk he N
  refine ⟨fun A w => κ * facetSign A w * ε (facets A w), fun A w => ?_, h⟩
  rcases hκ with h | h <;> rcases facetSign_eq_one_or A w with h' | h' <;>
    rcases hε (facets A w) with h'' | h'' <;> simp [h, h', h'']

/-- **Proposition B.5 of arXiv:2612.30206**, together with Lemma B.3. Let `r, k ≥ 2` with
`(r, k) ≠ (2, 2)`, and let the simplex have `n ≥ ℓ^8` vertices, `ℓ = s (s + 1)^{r - 1}`. There are
maps `f_z` for all integral `z`, with the properties in `exists_isHalfSpaceMap_interNum_eq_add`, and
there is a `z` such that every candidate center `(C₁, …, C_r)` of type (B.3), with the short part
`C_{i₀}`, has an outside vertex `v` for which the balanced tuple with `v` added to `C_{i₀}` has the
intersection number `0` under `f_z`. -/
theorem exists_forall_exists_interNum_eq_zero (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : 3 ≤ k ∨ 3 ≤ r)
    (he : r * k = e + 1) {N : ℕ} (hN : ((r - 1) * k * ((r - 1) * k + 1) ^ (r - 1)) ^ 8 ≤ N + 1) :
    ∃ η : (Fin r → Finset (Fin (N + 1))) → (Fin r → Fin (N + 1)) → ℤ,
      (∀ A w, η A w = 1 ∨ η A w = -1) ∧
      ∀ (g : Fin (N + 1) → Fin e → ℝ) (a : Finset (Fin (N + 1)) → Fin (e + 1) → ℝ),
        IsConeData r ((r - 1) * k) g a →
        ∃ f : (Finset (Finset (Fin (N + 1))) → ℤ) → (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
          (∀ z, IsHalfSpaceMap r ((r - 1) * k) (skelCard N ((r - 1) * k + 1)) (f z) ∧
            IsGP (skelCard N ((r - 1) * k + 1)) (fun _ : Fin r => (r - 1) * k) (f z) ∧
            ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple ((r - 1) * k + 1) A →
              interNum (f z) A = interNum (coneMap ((r - 1) * k) g a) A +
                ∑ w ∈ Fintype.piFinset A, η A w * z (univ.image (facets A w))) ∧
          ∃ z, ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r),
            (Pairwise fun i j => Disjoint (C i) (C j)) → #(C i₀) = (r - 1) * k →
            (∀ i ≠ i₀, #(C i) = (r - 1) * k + 1) →
            ∃ v, (∀ i, v ∉ C i) ∧
              interNum (f z) (Function.update C i₀ (insert v (C i₀))) = 0 := by
  obtain ⟨κ, ε, hκ, hε, h⟩ := exists_sign_exists_isHalfSpaceMap hr hk he N
  refine ⟨fun A w => κ * facetSign A w * ε (facets A w), fun A w => ?_, fun g a hga => ?_⟩
  · rcases hκ with h | h <;> rcases facetSign_eq_one_or A w with h' | h' <;>
      rcases hε (facets A w) with h'' | h'' <;> simp [h, h', h'']
  choose f hf using h g a hga
  have hrs : r * ((r - 1) * k) = (r - 1) * (e + 1) := by rw [← he]; ring
  obtain ⟨z, hz⟩ := signsStmt_pow_eight hr hk hrk N hN (interNum (coneMap ((r - 1) * k) g a))
    (boundStmt_of_one_le (by omega) hrs N g a hga) (fun U => κ * ε U) fun U => by
      rcases hκ with h | h <;> rcases hε U with h' | h' <;> simp [h, h']
  refine ⟨f, hf, z, fun C i₀ hd h₀ hC => ?_⟩
  obtain ⟨v, hv, hv0⟩ := hz C i₀ hd h₀ hC
  refine ⟨v, hv, ?_⟩
  rw [(hf z).2.2 _ (isTuple_update_insert hd h₀ hC hv), ← hv0 _ rfl]
  congr 1
  exact sum_congr rfl fun w _ => by ring

/-- **Lemma B.7 of arXiv:2612.30206**, for `(r, k) ≠ (2, 2)`. Let `f_z` be a piecewise linear
half-space map in general position on the `s`-skeleton. There is a piecewise linear half-space map
`f` with `f = f_z` on `L` such that the images of the faces of every balanced tuple with
intersection number `0` under `f_z` have no common point. -/
theorem exists_isHalfSpaceMap_iInter_eq_empty (hr : 2 ≤ r) (hk : 2 ≤ k) (hrk : 3 ≤ k ∨ 3 ≤ r)
    (he : r * k = e + 1) {N : ℕ}
    {fz : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ}
    (hf : IsHalfSpaceMap r ((r - 1) * k) (skelCard N ((r - 1) * k + 1)) fz)
    (hgp : IsGP (skelCard N ((r - 1) * k + 1)) (fun _ : Fin r => (r - 1) * k) fz) :
    ∃ f : (Fin (N + 1) → ℝ) → Fin (e + 1) → ℝ,
      IsPLOn (skelCard N ((r - 1) * k + 1)) f ∧
      IsHalfSpaceMap r ((r - 1) * k) (skelCard N ((r - 1) * k + 1)) f ∧
      Set.EqOn f fz (skelCard N ((r - 1) * k)).space ∧
      ∀ A : Fin r → Finset (Fin (N + 1)), IsTuple ((r - 1) * k + 1) A → interNum fz A = 0 →
        ⋂ i, f '' TopComb.TolerantTverberg.face (A i : Set (Fin (N + 1))) = ∅ := by
  have hs := three_le_of_range hr hk hrk
  have hrs : r * ((r - 1) * k) = (r - 1) * (e + 1) := by rw [← he]; ring
  have h : (r - 1) * k + k = r * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  obtain ⟨f, h1, h2, h3⟩ := exists_isHalfSpaceMap_eqOn_of_disjunctionIn hr (by omega) hrs
    (disjunctionInStmt_of_le hr hs (by omega) hrs) hf hgp
  obtain ⟨f', h1', h2', h3', h4'⟩ := exists_isPLOn_isHalfSpaceMap_eqOn (isGP_iff.1 hgp).1 hf h1 h2
  refine ⟨f', h1', h2', h3', fun A hA h0 => ?_⟩
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_iInter_image_iff (by omega),
    h4' A hA (h3 A hA h0)]
  exact Set.not_nonempty_empty

end TopComb.TolerantTverberg.Dimension
