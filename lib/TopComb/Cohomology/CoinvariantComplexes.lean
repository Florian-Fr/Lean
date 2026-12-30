module

public import TopComb.Cohomology.SpherePeriodComplex
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# The first homology group of the coinvariants beyond the connectivity of a complex

Let `K` be a chain complex of projective representations of a group `G` over `ℤ`, with
`H_i(K) = 0` for `0 < i ≤ n`. In the spectral sequence of the coinvariants
`H_p(G; H_q(K)) ⇒ H_{p+q}(K_G)` only the rows `q = 0` and `q ≥ n + 1` are different from zero, which
gives an exact sequence

`H_{n+2}(K)_G → H_1(G; H_{n+1}(K)) → H_{n+2}(K_G) → H_{n+2}(G; H_0(K)) → H_{n+1}(K)_G`

if `H_{n+2}(K) = 0`. The file proves the two consequences that are used for quotients of spaces by
free actions, by dimension shifting along the boundaries of `K`:

* `Coinvariants.nonempty_iso_boundaries`: `H_{j+n+2}(G; H_0(K)) ≅ H_{j+1}(G; B_n)`, where `B_n` are
  the boundaries of degree `n`.
* `Coinvariants.exists_eq_nsmul`: if `H_{n+2}(K) = 0`, `H_1(G; H_{n+1}(K)) = 0` and `r` annihilates
  `H_1(G; B_n)`, then `r` annihilates `H_{n+2}(K_G)`.
* `Coinvariants.eq_zero_of_boundaries`: if `H_{n+1}(K)_G` has no `r`-torsion, `r` annihilates
  `H_1(G; B_n)` and `H_{n+2}(K_G) = 0`, then `H_1(G; B_n) = 0`.

Here the coinvariants `K_G` are written as the groups `H_0(G; K_i)`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Chapter VII, Sections 5 and 7.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits groupHomology TopComb.SpherePeriod

namespace TopComb.Coinvariants

variable {G : Type} [Group G]

/-- Projective representations have no homology in positive degrees. -/
theorem isZero_groupHomology_of_projective (N : Rep.{0} ℤ G) [Projective N] (j : ℕ) :
    IsZero (groupHomology N (j + 1)) := by
  let h := (Retract.mk _ _ (Projective.factorThru_comp (𝟙 N) (Rep.indBotCounit N))).map
    (functor ℤ G (j + 1))
  have hz := groupHomology.isZero_indBot_succ (k := ℤ) (G := G) N.V j
  exact (IsZero.iff_id_eq_zero _).mpr
    (h.retract.symm.trans (by rw [hz.eq_zero_of_tgt h.i, zero_comp]))

variable (K : ChainComplex (Rep.{0} ℤ G) ℕ) [hK : ∀ i, Projective (K.X i)]

/-- Dimension shifting along one differential of a complex without homology in this degree. -/
theorem nonempty_iso_boundaries_succ (i j : ℕ) (hz : IsZero (K.homology (i + 1))) :
    Nonempty (groupHomology (boundaries K i) (j + 2) ≅
      groupHomology (boundaries K (i + 1)) (j + 1)) := by
  have h := isIso_δ_of_isZero (cycleSequence_exact K (i := i + 1) (j := i) rfl) (j + 1)
    (isZero_groupHomology_of_projective (K.X (i + 1)) (j + 1))
    (isZero_groupHomology_of_projective (K.X (i + 1)) j)
  let e : groupHomology (boundaries K i) (j + 2) ≅ groupHomology (K.cycles (i + 1)) (j + 1) :=
    @asIso _ _ _ _ _ h
  exact ⟨e ≪≫ (functor ℤ G (j + 1)).mapIso (boundaryIso K (i + 1) hz).symm⟩

/-- **Dimension shifting**: `H_{j+n+2}(G; H_0(K)) ≅ H_{j+1}(G; B_n)` if `H_i(K) = 0` for
`0 < i ≤ n`. -/
theorem nonempty_iso_boundaries (n : ℕ) (hz : ∀ i, 0 < i → i ≤ n → IsZero (K.homology i)) :
    ∀ j, Nonempty (groupHomology (K.homology 0) (j + n + 2) ≅
      groupHomology (boundaries K n) (j + 1)) := by
  induction n with
  | zero =>
    intro j
    have : Projective (K.cycles 0) := Projective.of_iso (asIso (K.iCycles 0)).symm (hK 0)
    have h := isIso_δ_of_isZero (homologySequence_exact K 0) (j + 1)
      (isZero_groupHomology_of_projective (K.cycles 0) (j + 1))
      (isZero_groupHomology_of_projective (K.cycles 0) j)
    exact ⟨@asIso _ _ _ _ _ h⟩
  | succ n ih =>
    intro j
    obtain ⟨e⟩ := ih (fun i h h' => hz i h (by omega)) (j + 1)
    obtain ⟨e'⟩ := nonempty_iso_boundaries_succ K n j (hz (n + 1) (by omega) le_rfl)
    rw [show j + (n + 1) + 2 = j + 1 + n + 2 by omega]
    exact ⟨e ≪≫ e'⟩

/-- The differentials of the complex `H_0(G; K)` of coinvariants. -/
abbrev d₀ (i j : ℕ) : groupHomology (K.X i) 0 ⟶ groupHomology (K.X j) 0 :=
  (functor ℤ G 0).map (K.d i j)

/-- The map induced by the corestriction of a differential to the boundaries. -/
abbrev toB (i j : ℕ) : groupHomology (K.X i) 0 ⟶ groupHomology (boundaries K j) 0 :=
  (functor ℤ G 0).map (K.toBoundaries i j)

/-- The map induced by the inclusion of the boundaries into the cycles. -/
abbrev bToZ (i : ℕ) : groupHomology (boundaries K i) 0 ⟶ groupHomology (K.cycles i) 0 :=
  (functor ℤ G 0).map (kernel.ι (K.homologyπ i))

/-- The map induced by the inclusion of the cycles. -/
abbrev zToC (i : ℕ) : groupHomology (K.cycles i) 0 ⟶ groupHomology (K.X i) 0 :=
  (functor ℤ G 0).map (K.iCycles i)

omit hK in
theorem d₀_apply (i j : ℕ) (c : groupHomology (K.X i) 0) :
    d₀ K i j c = zToC K j (bToZ K j (toB K i j c)) := by
  have h : K.d i j = K.toBoundaries i j ≫ kernel.ι (K.homologyπ j) ≫ K.iCycles j := by simp
  have h' : d₀ K i j = toB K i j ≫ bToZ K j ≫ zToC K j := by
    rw [d₀, h, Functor.map_comp, Functor.map_comp]
  exact ConcreteCategory.congr_hom h' c

omit hK in
theorem toB_surjective (i : ℕ) : Function.Surjective (toB K (i + 1) i) := by
  have := K.epi_toBoundaries (i := i + 1) (j := i) rfl
  exact (ModuleCat.epi_iff_surjective _).mp (epi_map_0_of_epi (K.toBoundaries (i + 1) i))

omit hK in
/-- The kernel of `H_0(G; Z_{i+1}) → H_0(G; K_{i+1})` is the image of `H_1(G; B_i)`. -/
theorem exists_δ_eq (i : ℕ) (z : groupHomology (K.cycles (i + 1)) 0) (hz : zToC K (i + 1) z = 0) :
    ∃ x : groupHomology (boundaries K i) 1,
      δ (cycleSequence_exact K (i := i + 1) (j := i) rfl) 1 0 rfl x = z :=
  (ShortComplex.moduleCat_exact_iff _).mp
    (mapShortComplex₁_exact (cycleSequence_exact K (i := i + 1) (j := i) rfl) (i := 1) (j := 0) rfl)
    z hz

theorem δ_injective (i : ℕ) : Function.Injective
    (δ (cycleSequence_exact K (i := i + 1) (j := i) rfl) 1 0 rfl) := by
  have := mono_δ_of_isZero (cycleSequence_exact K (i := i + 1) (j := i) rfl) 0
    (isZero_groupHomology_of_projective (K.X (i + 1)) 0)
  exact (ModuleCat.mono_iff_injective _).mp this

omit hK in
theorem zToC_δ (i : ℕ) (x : groupHomology (boundaries K i) 1) :
    zToC K (i + 1) (δ (cycleSequence_exact K (i := i + 1) (j := i) rfl) 1 0 rfl x) = 0 :=
  ConcreteCategory.congr_hom
    (mapShortComplex₁ (cycleSequence_exact K (i := i + 1) (j := i) rfl) (i := 1) (j := 0)
      rfl).zero x

omit hK in
/-- **An annihilator of the homology of the coinvariants**: let `H_{n+2}(K) = 0` and
`H_1(G; H_{n+1}(K)) = 0`. A number that annihilates `H_1(G; B_n)`, which is `H_{n+2}(G; H_0(K))` if
`H_i(K) = 0` for `0 < i ≤ n`, also annihilates the homology of degree `n + 2` of the coinvariants of
`K`. -/
theorem exists_eq_nsmul {n r : ℕ} (h₁ : IsZero (groupHomology (K.homology (n + 1)) 1))
    (h₂ : IsZero (K.homology (n + 2))) (hr : ∀ x : groupHomology (boundaries K n) 1, r • x = 0)
    (c : groupHomology (K.X (n + 2)) 0) (hc : d₀ K (n + 2) (n + 1) c = 0) :
    ∃ e, d₀ K (n + 3) (n + 2) e = r • c := by
  rw [d₀_apply] at hc
  obtain ⟨x, hx⟩ := exists_δ_eq K n _ hc
  have hinj : Function.Injective (bToZ K (n + 1)) := by
    refine (ModuleCat.mono_iff_injective _).mp ?_
    exact (mapShortComplex₁_exact (homologySequence_exact K (n + 1)) (i := 1) (j := 0) rfl).mono_g
      (h₁.eq_of_src _ _)
  have h3 : toB K (n + 2) (n + 1) (r • c) = 0 := by
    apply hinj
    rw [map_nsmul, map_nsmul, ← hx, ← map_nsmul, hr, map_zero, map_zero]
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (mapShortComplex₂_exact (cycleSequence_exact K (i := n + 2) (j := n + 1) rfl) 0) (r • c) h3
  have h4 : Function.Surjective (bToZ K (n + 2)) := by
    have : IsIso (kernel.ι (K.homologyπ (n + 2))) := inferInstanceAs
      (IsIso (boundaryIso K (n + 2) h₂).hom)
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨b, rfl⟩ := h4 z
  obtain ⟨e, rfl⟩ := toB_surjective K (n + 2) b
  exact ⟨e, (d₀_apply K _ _ e).trans hz⟩

/-- **Vanishing group homology from the coinvariants**: if `H_0(G; H_{n+1}(K))` has no `r`-torsion,
`r` annihilates `H_1(G; B_n)` and the coinvariants of `K` have no homology in degree `n + 2`, then
`H_1(G; B_n) = 0`. If `H_i(K) = 0` for `0 < i ≤ n`, this group is `H_{n+2}(G; H_0(K))`. -/
theorem eq_zero_of_boundaries {n r : ℕ}
    (h₁ : ∀ y : groupHomology (K.homology (n + 1)) 0, r • y = 0 → y = 0)
    (hr : ∀ x : groupHomology (boundaries K n) 1, r • x = 0)
    (h₂ : ∀ c, d₀ K (n + 2) (n + 1) c = 0 → ∃ e, d₀ K (n + 3) (n + 2) e = c)
    (x : groupHomology (boundaries K n) 1) : x = 0 := by
  apply δ_injective K n
  rw [map_zero]
  set z := δ (cycleSequence_exact K (i := n + 1) (j := n) rfl) 1 0 rfl x with hz
  have h3 : (functor ℤ G 0).map (K.homologyπ (n + 1)) z = 0 := by
    apply h₁
    rw [← map_nsmul, hz, ← map_nsmul, hr, map_zero, map_zero]
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (mapShortComplex₂_exact (homologySequence_exact K (n + 1)) 0) z h3
  obtain ⟨c, rfl⟩ := toB_surjective K (n + 1) b
  change bToZ K (n + 1) (toB K (n + 2) (n + 1) c) = z at hb
  obtain ⟨e, rfl⟩ := h₂ c (by rw [d₀_apply, hb, hz, zToC_δ])
  rw [← hb]
  have h4 : toB K (n + 2) (n + 1) (d₀ K (n + 3) (n + 2) e) = 0 := by
    have h5 : d₀ K (n + 3) (n + 2) ≫ toB K (n + 2) (n + 1) = 0 := by
      rw [d₀, toB, ← Functor.map_comp, K.d_toBoundaries, Functor.map_zero]
    exact ConcreteCategory.congr_hom h5 e
  rw [h4, map_zero]

end TopComb.Coinvariants
