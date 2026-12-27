module

public import TopComb.AKS.General
public import TopComb.SegmentDivision.CenteredSpace
public import TopComb.SegmentDivision.PushMapSphere

/-!
# Equivariant self-maps of degree zero of the boundary of the simplex

Let `Δ^{n-1}` be the simplex with vertex set `{1, …, n}`. For odd `n` that is not a prime power the
boundary of `Δ^{n-1}` has a null-homotopic self-map that commutes with all permutations of the
coordinates.

* `exists_binomial_combination`: if `n` is not a prime power and for every `k` with `0 < k < n` one
  of `k`, `n - k` is in a given set, then `1 + ∑ k, c k * C(n, k) = 0` for integers `c k` that are
  zero outside the set;
* `exists_nullhomotopic_sphere_map`: for such integers `c` and suitable subsets `E F` of the faces
  `F` there is a null-homotopic self-map of the unit sphere of `W_n` that commutes with a
  permutation `π` at a point `x` if `E (π F) = π (E F)` for the faces `F` with coordinates of `x`
  larger than the other coordinates;
* `exists_nullhomotopic_equivariant_sphere_map`, `exists_sphereDegree_eq_zero_equivariant`: the
  statement for the sphere of `W_n`;
* `exists_nullhomotopic_equivariant_simplexBoundary_map`: the statement for the boundary of the
  simplex, Theorem 4.2 of S. Avvakumov, R. Karasev, *Envy-free division using mapping degree*,
  arXiv:1907.11183.

The map is a push map (`PushMap.lean`). The points are the centers of the faces `F`, and the
subspaces `U F` consist of the vectors parallel to the face `E F`. If `#F` is even and `E F = F`,
then the dimension `#F - 1` of `U F` is odd, and every multiplicity is possible.
-/

@[expose] public section

noncomputable section

open Finset Metric

namespace TopComb.SegmentDivision

open CenteredSpace

variable {n : ℕ}

/-! ## A combination of binomial coefficients -/

/-- If `n` is not a prime power and for every `k` with `0 < k < n` one of `k` and `n - k` has the
property `p`, then `1 + ∑ k, c k * C(n, k) = 0` for integers `c k` that are zero if `k` does not
have the property `p`, and for `k = 0` and `k ≥ n`. -/
theorem exists_binomial_combination (hn : 2 ≤ n) (hnp : ¬ IsPrimePow n) (p : ℕ → Prop)
    (hp : ∀ k, 0 < k → k < n → p k ∨ p (n - k)) :
    ∃ c : ℕ → ℤ, (∀ k, c k ≠ 0 → p k ∧ 0 < k ∧ k < n) ∧
      1 + ∑ k ∈ range (n + 1), c k * (n.choose k : ℤ) = 0 := by
  classical
  obtain ⟨c, hc⟩ := AKS.exists_binom_comb hn hnp
  let φ : Fin (n - 1) → ℕ := fun j => if p (j + 1) then j + 1 else n - (j + 1)
  have hφ (j : Fin (n - 1)) : p (φ j) ∧ 0 < φ j ∧ φ j < n := by
    have hj := j.2
    simp only [φ]
    split_ifs with h
    · exact ⟨h, by omega, by omega⟩
    · exact ⟨(hp _ (by omega) (by omega)).resolve_left h, by omega, by omega⟩
  have hφc (j : Fin (n - 1)) : n.choose (φ j) = n.choose (j + 1) := by
    simp only [φ]
    split_ifs with h
    · rfl
    · exact Nat.choose_symm (by omega)
  refine ⟨fun k => ∑ j, if φ j = k then c j else 0, fun k hk => ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have : φ j = k := by
      by_contra h
      exact hj (by simp [h])
    exact this ▸ hφ j
  · refine Eq.trans ?_ hc
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hφc j]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by have := (hφ j).2.2; omega))]

/-! ## The push map for the faces -/

/-- The proper faces of the simplex, as sets of vertices. -/
abbrev ProperFace (n : ℕ) := {F : Finset (Fin n) // F.Nonempty ∧ #F < n}

/-- The permutation of the proper faces that is given by a permutation of the vertices. -/
def ProperFace.perm (π : Equiv.Perm (Fin n)) : Equiv.Perm (ProperFace n) :=
  (Equiv.finsetCongr π).subtypeEquiv fun F => by simp

theorem ProperFace.coe_perm (π : Equiv.Perm (Fin n)) (F : ProperFace n) :
    (ProperFace.perm π F : Finset (Fin n)) = F.1.map π.toEmbedding := rfl

/-- The data of the push map: the points are the centers of the faces `F`, the subspaces consist of
the vectors parallel to the faces `E F`, and the multiplicities depend on the dimension. -/
def faceData (c : ℕ → ℤ) (E : Finset (Fin n) → Finset (Fin n)) (L K : ℝ) :
    PushData (CenteredSpace n) (ProperFace n) where
  pt F := facePoint F.1
  space F := supported (E F.1)
  mult F := c #F.1
  speed := L
  steep := K

/-- The sum of the multiplicities. -/
theorem sum_mult_faceData {c : ℕ → ℤ} (hc : ∀ k, c k ≠ 0 → 0 < k ∧ k < n) :
    ∑ F : ProperFace n, c #F.1 = ∑ k ∈ range (n + 1), c k * (n.choose k : ℤ) := by
  classical
  have h₁ : ∑ F : ProperFace n, c #F.1 =
      ∑ F : Finset (Fin n) with F.Nonempty ∧ #F < n, c #F :=
    (Finset.sum_subtype _ (fun F => by simp) fun F => c #F).symm
  rw [h₁, Finset.sum_filter_of_ne fun F _ hF =>
    ⟨card_pos.1 (hc _ hF).1, (hc _ hF).2⟩, ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun k => c k), card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul, mul_comm]

/-- For suitable numbers `L` and `K` the data are admissible, and the cone of a face `F` contains
only vectors whose coordinates in `F` are larger than the other coordinates. -/
theorem exists_isAdmissible_faceData (c : ℕ → ℤ) {E : Finset (Fin n) → Finset (Fin n)}
    (hE : ∀ F, E F ⊆ F) :
    ∃ L K : ℝ, (faceData c E L K).IsAdmissible ∧
      ∀ (F : ProperFace n) (x : CenteredSpace n), 0 < (faceData c E L K).level F x →
        ∀ i ∈ F.1, ∀ j ∉ F.1, x.1 j < x.1 i := by
  obtain ⟨δ₁, hδ₁, -, hsep⟩ := AKS.exists_sep (fun F : ProperFace n => facePoint F.1)
    fun F G h => Subtype.ext (facePoint_inj F.2.1 F.2.2 G.2.1 G.2.2 h)
  obtain ⟨δ₂, hδ₂, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ F : ProperFace n, 2 * δ ≤ ‖faceCenter F.1‖⁻¹ * n := by
    rcases isEmpty_or_nonempty (ProperFace n) with h | h
    · exact ⟨1, one_pos, fun F => h.elim F⟩
    · obtain ⟨F₀, hF₀⟩ := Finite.exists_min fun F : ProperFace n => ‖faceCenter F.1‖⁻¹ * n
      refine ⟨‖faceCenter F₀.1‖⁻¹ * n / 2, half_pos (facePoint_sub_pos F₀.2.1 F₀.2.2),
        fun F => ?_⟩
      have := hF₀ F
      linarith
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set L : ℝ := 2 * ∑ F : ProperFace n, ((c #F.1).natAbs : ℝ) + 1 with hL
  have hsum : 0 ≤ ∑ F : ProperFace n, ((c #F.1).natAbs : ℝ) :=
    Finset.sum_nonneg fun F _ => Nat.cast_nonneg _
  have hLpos : 0 < L := by linarith
  set K : ℝ := 2 * L / δ ^ 2 with hK
  have hKδ : 2 * L ≤ K * δ ^ 2 := by
    rw [hK, div_mul_cancel₀ _ (pow_pos hδ 2).ne']
  refine ⟨L, K, (faceData c E L K).isAdmissible_of_separated
    (fun F => norm_facePoint F.2.1 F.2.2)
    (fun F u hu => inner_facePoint_of_mem_supported (hE F.1) hu) hLpos (fun F => ?_) hδ hKδ
    (fun F G hFG => ?_), fun F x hx i hi j hj => ?_⟩
  · have h₁ := Finset.single_le_sum (f := fun F : ProperFace n => ((c #F.1).natAbs : ℝ))
      (fun F _ => Nat.cast_nonneg _) (mem_univ F)
    change 2 * ((c #F.1).natAbs : ℝ) ≤ L
    linarith
  · have h₁ := hsep F G hFG
    rw [dist_eq_norm] at h₁
    exact (mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₂) zero_le_two).trans h₁
  · have h₁ : ‖x - ‖x‖ • facePoint F.1‖ < δ * ‖x‖ :=
      (faceData c E L K).norm_sub_lt_of_level_pos (norm_facePoint F.2.1 F.2.2) hLpos hδ hKδ hx
    have h₂ (k : Fin n) : |x.1 k - ‖x‖ * (facePoint F.1).1 k| < δ * ‖x‖ :=
      (abs_coord_le (x - ‖x‖ • facePoint F.1) k).trans_lt h₁
    have h₃ := (abs_lt.1 (h₂ i)).1
    have h₄ := (abs_lt.1 (h₂ j)).2
    rw [facePoint_apply] at h₃ h₄
    simp only [hi, hj, ite_true, ite_false] at h₃ h₄
    have h₅ : 2 * δ * ‖x‖ ≤ ‖faceCenter F.1‖⁻¹ * n * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (min_le_right δ₁ δ₂) zero_le_two).trans (hgap F))
        (norm_nonneg _)
    linarith

/-- **A null-homotopic self-map of the sphere with local symmetries.** Let `c k` be integers with
`1 + ∑ k, c k * C(n, k) = 0`, zero for `k = 0` and `k ≥ n`. Let `E F ⊆ F` be subsets of `{1, …, n}`,
with an even positive number of elements if `c (#F) ≠ 0`. Then the unit sphere of `W_n` has a
null-homotopic self-map `φ` such that `φ (π x) = π (φ x)` for all permutations `π` and all `x` with
`E (π F) = π (E F)` for all `F` for which the coordinates of `x` in `F` are larger than the other
coordinates. -/
theorem exists_nullhomotopic_sphere_map (hn : 3 ≤ n) {c : ℕ → ℤ}
    (hc : ∀ k, c k ≠ 0 → 0 < k ∧ k < n)
    (hsum : 1 + ∑ k ∈ range (n + 1), c k * (n.choose k : ℤ) = 0)
    {E : Finset (Fin n) → Finset (Fin n)} (hE : ∀ F, E F ⊆ F)
    (heven : ∀ F, c #F ≠ 0 → (E F).Nonempty ∧ Even #(E F)) :
    ∃ φ : C(sphere (0 : CenteredSpace n) 1, sphere (0 : CenteredSpace n) 1), φ.Nullhomotopic ∧
      ∀ (π : Equiv.Perm (Fin n)) (x y : sphere (0 : CenteredSpace n) 1), y.1 = perm π x.1 →
        (∀ F : Finset (Fin n), F.Nonempty → #F < n → (∀ i ∈ F, ∀ j ∉ F, x.1.1 j < x.1.1 i) →
          E (F.map π.toEmbedding) = (E F).map π.toEmbedding) →
        (φ y).1 = perm π (φ x).1 := by
  obtain ⟨L, K, hD, hcone⟩ := exists_isAdmissible_faceData c hE
  set D := faceData c E L K with hDdef
  have hodd : ∀ F, D.mult F ≠ 0 → Odd (Module.finrank ℝ (D.space F)) := by
    intro F hF
    obtain ⟨h₁, h₂⟩ := heven F.1 hF
    have h₃ : Module.finrank ℝ (D.space F) + 1 = #(E F.1) := finrank_supported h₁
    rw [← h₃] at h₂
    exact (Nat.even_add_one.1 h₂ : ¬ _) |> Nat.not_even_iff_odd.1
  have hrank : 2 ≤ Module.finrank ℝ (CenteredSpace n) := by
    have := finrank_eq (n := n) (by omega)
    omega
  refine ⟨hD.sphereMap, hD.nullhomotopic_sphereMap hrank hodd ?_, fun π x y hxy hF => ?_⟩
  · rw [← hsum, ← sum_mult_faceData hc]
    rfl
  · have key : D.pushMap (perm π ((2 : ℝ) • x.1)) = perm π (D.pushMap ((2 : ℝ) • x.1)) := by
      refine D.pushMap_map (perm π) (ProperFace.perm π) (fun F => facePoint_map F.1 π)
        (fun F => congrArg c (card_map _)) fun F hpos => ?_
      change supported (E (F.1.map π.toEmbedding)) = _
      rw [hF F.1 F.2.1 F.2.2 fun i hi j hj => ?_, supported_map]
      · rfl
      · have h : (2 : ℝ) * x.1.1 j < 2 * x.1.1 i := hcone F _ hpos i hi j hj
        linarith
    rw [PushData.IsAdmissible.coe_sphereMap, PushData.IsAdmissible.coe_sphereMap, hxy,
      normalizedMap, normalizedMap, ← map_smul, key, LinearIsometryEquiv.norm_map, map_smul]

/-! ## Odd `n` -/

/-- For odd `n` that is not a prime power the unit sphere of the space `W_n` of the vectors with sum
zero has a null-homotopic self-map that commutes with all permutations of the coordinates
(Theorem 4.2 of arXiv:1907.11183, on the sphere). -/
theorem exists_nullhomotopic_equivariant_sphere_map (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ φ : C(sphere (0 : CenteredSpace n) 1, sphere (0 : CenteredSpace n) 1), φ.Nullhomotopic ∧
      ∀ (π : Equiv.Perm (Fin n)) (x y : sphere (0 : CenteredSpace n) 1), y.1 = perm π x.1 →
        (φ y).1 = perm π (φ x).1 := by
  have hn₃ : 3 ≤ n := by
    rcases hodd with ⟨m, hm⟩
    omega
  obtain ⟨c, hc, hsum⟩ := exists_binomial_combination hn hnp Even fun k _ hk => by
    rcases Nat.even_or_odd k with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.Odd.sub_odd hodd h)
  obtain ⟨φ, hφ, h⟩ := exists_nullhomotopic_sphere_map hn₃ (fun k hk => (hc k hk).2) hsum
    (E := id) (fun F => Finset.Subset.refl F)
    fun F hF => ⟨card_pos.1 (hc _ hF).2.1, (hc _ hF).1⟩
  exact ⟨φ, hφ, fun π x y hxy => h π x y hxy fun F _ _ _ => rfl⟩

/-- For odd `n` that is not a prime power the unit sphere of `W_n` has a self-map of degree zero
that commutes with all permutations of the coordinates. The space `W_n` is nontrivial by
`CenteredSpace.nontrivial`. -/
theorem exists_sphereDegree_eq_zero_equivariant [Nontrivial (CenteredSpace n)] (hn : 2 ≤ n)
    (hodd : Odd n) (hnp : ¬ IsPrimePow n) :
    ∃ φ : C(sphere (0 : CenteredSpace n) 1, sphere (0 : CenteredSpace n) 1), φ.sphereDegree = 0 ∧
      ∀ (π : Equiv.Perm (Fin n)) (x y : sphere (0 : CenteredSpace n) 1), y.1 = perm π x.1 →
        (φ y).1 = perm π (φ x).1 := by
  obtain ⟨φ, hφ, h⟩ := exists_nullhomotopic_equivariant_sphere_map hn hodd hnp
  refine ⟨φ, (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero ?_).1 hφ, h⟩
  have := finrank_eq (n := n) (by omega)
  rcases hodd with ⟨m, hm⟩
  omega

/-! ## From the sphere to the boundary of the simplex -/

/-- The self-map of the boundary of the simplex that corresponds to a self-map of the sphere. -/
def boundaryMap [NeZero n]
    (φ : C(sphere (0 : CenteredSpace n) 1, sphere (0 : CenteredSpace n) 1)) :
    C(simplexBoundary n, simplexBoundary n) :=
  (sphereToBoundary n).comp (φ.comp (boundaryToSphere n))

theorem nullhomotopic_boundaryMap [NeZero n]
    {φ : C(sphere (0 : CenteredSpace n) 1, sphere (0 : CenteredSpace n) 1)}
    (hφ : φ.Nullhomotopic) : (boundaryMap φ).Nullhomotopic :=
  (hφ.comp_left _).comp_right _

theorem boundaryToSphere_perm (π : Equiv.Perm (Fin n)) {x y : simplexBoundary n}
    (hxy : (y : Fin n → ℝ) = (x : Fin n → ℝ) ∘ π.symm) :
    (boundaryToSphere n y).1 = perm π (boundaryToSphere n x).1 := by
  rw [coe_boundaryToSphere, coe_boundaryToSphere, hxy, centered_comp_symm,
    LinearIsometryEquiv.norm_map, map_smul]

/-- If a self-map of the sphere commutes with `π` at the point that corresponds to `x`, then the
self-map of the boundary of the simplex commutes with `π` at `x`. -/
theorem boundaryMap_perm [NeZero n]
    {φ : C(sphere (0 : CenteredSpace n) 1, sphere (0 : CenteredSpace n) 1)}
    {π : Equiv.Perm (Fin n)} {x y : simplexBoundary n}
    (h : (φ (boundaryToSphere n y)).1 = perm π (φ (boundaryToSphere n x)).1) :
    (boundaryMap φ y : Fin n → ℝ) = (boundaryMap φ x : Fin n → ℝ) ∘ π.symm := by
  change exitPoint (φ (boundaryToSphere n y)).1 = exitPoint (φ (boundaryToSphere n x)).1 ∘ π.symm
  rw [h, exitPoint_perm]

/-- **Equivariant self-maps of degree zero.** If `n ≥ 2` is odd and not a prime power, then the
boundary of the simplex `Δ^{n-1}` has a null-homotopic self-map that commutes with all permutations
of the coordinates. This is Theorem 4.2 of S. Avvakumov, R. Karasev, *Envy-free division using
mapping degree*, arXiv:1907.11183. -/
theorem exists_nullhomotopic_equivariant_simplexBoundary_map (hn : 2 ≤ n) (hodd : Odd n)
    (hnp : ¬ IsPrimePow n) :
    ∃ f : C(simplexBoundary n, simplexBoundary n), f.Nullhomotopic ∧
      ∀ (π : Equiv.Perm (Fin n)) (x : simplexBoundary n)
        (h : (x : Fin n → ℝ) ∘ π.symm ∈ simplexBoundary n),
        (f ⟨(x : Fin n → ℝ) ∘ π.symm, h⟩ : Fin n → ℝ) = (f x : Fin n → ℝ) ∘ π.symm := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨φ, hφ, h⟩ := exists_nullhomotopic_equivariant_sphere_map hn hodd hnp
  exact ⟨boundaryMap φ, nullhomotopic_boundaryMap hφ, fun π x hx =>
    boundaryMap_perm (h π _ _ (boundaryToSphere_perm π rfl))⟩

end TopComb.SegmentDivision
