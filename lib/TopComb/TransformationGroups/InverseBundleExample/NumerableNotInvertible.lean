module

public import TopComb.TransformationGroups.InverseBundleExample.BorsukUlamSpace
public import TopComb.TransformationGroups.TwistedBundleNumerable
public import TopComb.Cech.Acyclic

/-!
# A line bundle which is numerable and of finite type, but has no inverse bundle

Let `Y` be the space with a free action of the group `C` of order two from
`TopComb.TransformationGroups.InverseBundleExample.BorsukUlamSpace`, and let `L = Y ×_C ℝ` be the
real line bundle over `X = Y / C`.

* The coordinate functions of the spheres give a locally finite partition of unity on `X` and
  trivializations of `L`: the bundle is numerable.
* `Y` is the union of the two open sets where the first, respectively the second coordinate in the
  one-point compactifications is not `∞`; over these sets `Y` has an equivariant map to `C`, so that
  `L` is trivial over the two open subsets of `X`: the bundle is of finite type.
* `L` has no inverse bundle, because there is no odd map `Y → ℝⁿ ∖ {0}`.

T. tom Dieck, *Transformation Groups* (de Gruyter 1987), Proposition I.(9.7), p. 69, says that a
bundle has an inverse if and only if it is "numerable of finite type". The example shows that these
words have to be read as a condition on one covering
(`TopComb.EquivariantVectorBundle.IsNumerableFiniteType`).

* `TopComb.DoubleCover.exists_numerable_finiteType_not_invertible`: the example, for every compact
  group `G`, with a trivial action of `G` on the base space.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction
open SignCharacter

namespace TopComb.DoubleCover

/-! ### Coordinates on the spheres -/

/-- The coordinates on the sum of the spheres: `x ↦ x_j` on `Sⁿ⁻¹`, and zero on the other
spheres. -/
def coordinate (j : Σ n : ℕ, Fin n) (s : Spheres) : ℝ :=
  if h : j.1 = s.1 then s.2.1 (Fin.cast h j.2) else 0

theorem coordinate_self (n : ℕ) (j : Fin n) (x : AntipodalSphere n) :
    coordinate ⟨n, j⟩ ⟨n, x⟩ = x.1 j := by
  simp [coordinate]

theorem coordinate_of_ne {j : Σ n : ℕ, Fin n} {s : Spheres} (h : j.1 ≠ s.1) :
    coordinate j s = 0 := dite_eq_right h

theorem continuous_coordinate (j : Σ n : ℕ, Fin n) : Continuous (coordinate j) := by
  refine continuous_sigma fun n ↦ ?_
  by_cases h : j.1 = n
  · obtain ⟨m, j⟩ := j
    obtain rfl : m = n := h
    refine Continuous.congr (f := fun x : AntipodalSphere m ↦ x.1 j) ?_ fun x ↦
      (coordinate_self m j x).symm
    exact (EuclideanSpace.proj j).continuous.comp AntipodalSphere.continuous_val
  · exact continuous_const.congr fun x ↦ (coordinate_of_ne (s := ⟨n, x⟩) h).symm

theorem coordinate_smul (g : C₂) (j : Σ n : ℕ, Fin n) (s : Spheres) :
    coordinate j (g • s) = zmod2Sign g * coordinate j s := by
  obtain ⟨n, x⟩ := s
  by_cases h : j.1 = n
  · obtain ⟨m, j⟩ := j
    obtain rfl : m = n := h
    refine (coordinate_self m j (g • x)).trans ?_
    rw [coordinate_self, AntipodalSphere.val_smul]
    rfl
  · rw [coordinate_of_ne (s := ⟨n, x⟩) h, mul_zero]
    exact coordinate_of_ne (s := ⟨n, g • x⟩) h

theorem locallyFinite_coordinate : LocallyFinite fun j ↦ Function.support (coordinate j) := by
  rintro ⟨n, x⟩
  refine ⟨range (Sigma.mk n), isOpen_range_sigmaMk.mem_nhds ⟨x, rfl⟩,
    (finite_range (Sigma.mk (β := Fin) n)).subset ?_⟩
  rintro ⟨m, j⟩ ⟨-, hj, y, rfl⟩
  obtain rfl : m = n := by_contra fun h ↦ hj (coordinate_of_ne (s := ⟨n, y⟩) h)
  exact ⟨j, rfl⟩

theorem finsum_coordinate_sq (s : Spheres) : ∑ᶠ j, coordinate j s ^ 2 = 1 := by
  obtain ⟨n, x⟩ := s
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map (.sigmaMk (β := Fin) n)) _ ?_]
  · rw [Finset.sum_map]
    have h := EuclideanSpace.norm_sq_eq x.1
    rw [AntipodalSphere.norm_val, one_pow] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h.symm
    change coordinate ⟨n, j⟩ ⟨n, x⟩ ^ 2 = _
    rw [coordinate_self, Real.norm_eq_abs, sq_abs]
  · rintro ⟨m, j⟩ hj
    obtain rfl : m = n := by_contra fun h ↦ hj (by
      change coordinate ⟨m, j⟩ ⟨n, x⟩ ^ 2 = 0
      rw [coordinate_of_ne h, sq, zero_mul])
    simp

/-! ### Coordinates in the one-point compactifications -/

/-- The sign of a point of `A(I)`, with the value `0` at `∞`. -/
def fortSign {I : Type} (a : Fort I) : ℝ :=
  OnePoint.elim a 0 fun p ↦ zmod2Sign p.2

theorem fortSign_smul {I : Type} (g : C₂) (a : Fort I) :
    fortSign (g • a) = zmod2Sign g * fortSign a := by
  induction a using OnePoint.rec with
  | infty => exact (mul_zero _).symm
  | coe p => exact zmod2Sign_mul g p.2

theorem fortSign_ne_zero_iff {I : Type} (a : Fort I) : fortSign a ≠ 0 ↔ a ≠ OnePoint.infty := by
  induction a using OnePoint.rec with
  | infty => exact iff_of_false (fun h ↦ h rfl) fun h ↦ h rfl
  | coe p => exact iff_of_true (zmod2Sign_ne_zero p.2) (OnePoint.coe_ne_infty p)

/-! ### Odd functions and line bundles -/

section General

variable {Y : Type} [TopologicalSpace Y] [MulAction C₂ Y] [ContinuousSMul C₂ Y]

/-- If `Y` is covered by the sets `φ ≠ 0` for continuous functions `φ : Y → ℝ` with
`φ(g y) = sign(g) φ(y)`, then `Y → Y / C` is a principal bundle. -/
theorem hasEquivariantCharts_of_odd (hY : ∀ y : Y, ∃ φ : Y → ℝ, Continuous φ ∧
    (∀ (g : C₂) z, φ (g • z) = zmod2Sign g * φ z) ∧ φ y ≠ 0) :
    HasEquivariantCharts C₂ (Quotient.mk (orbitRel C₂ Y)) := by
  refine hasEquivariantCharts_of_local_maps C₂ fun y ↦ ?_
  obtain ⟨φ, hφ, hodd, hy⟩ := hY y
  refine ⟨{z | φ z ≠ 0}, isOpen_ne_fun hφ continuous_const, hy, fun g z hz ↦ ?_,
    ⟨fun z ↦ realSignToZMod2 (φ z), continuous_iff_continuousAt.2 fun z ↦ ?_⟩, fun g z hz ↦ ?_⟩
  · change φ (g • z) ≠ 0
    rw [hodd]
    exact mul_ne_zero (zmod2Sign_ne_zero g) hz
  · exact ContinuousAt.comp (g := realSignToZMod2) (f := fun z : {z | φ z ≠ 0} ↦ φ z)
      (continuousAt_realSignToZMod2 z.2) (hφ.comp continuous_subtype_val).continuousAt
  · exact (congrArg realSignToZMod2 (hodd g z)).trans (realSignToZMod2_zmod2Sign_mul g z.2)

variable (h : HasEquivariantCharts C₂ (Quotient.mk (orbitRel C₂ Y))) {G : Type} [Group G]
  [TopologicalSpace G] [MulAction G (orbitRel.Quotient C₂ Y)]
  [ContinuousSMul G (orbitRel.Quotient C₂ Y)]
  (hG : ∀ (g : G) (b : orbitRel.Quotient C₂ Y), g • b = b)

/-- The square of an odd function, as a function on the orbit space. -/
def orbitSq (φ : Y → ℝ) (hφ : Continuous φ) (hodd : ∀ (g : C₂) y, φ (g • y) = zmod2Sign g * φ y) :
    C(orbitRel.Quotient C₂ Y, ℝ) where
  toFun := Quotient.lift (fun y ↦ φ y ^ 2) (by
    rintro _ y ⟨g, rfl⟩
    change φ (g • y) ^ 2 = φ y ^ 2
    rw [hodd, mul_pow, zmod2Sign_sq, one_mul])
  continuous_toFun := (hφ.pow 2).quotient_lift _

/-- **Numerable line bundles**: a locally finite family of continuous odd functions on `Y` for which
the sum of the squares is one makes the line bundle numerable. -/
theorem isNumerable_of_odd {J : Type} (φ : J → Y → ℝ) (hφ : ∀ j, Continuous (φ j))
    (hodd : ∀ j (g : C₂) y, φ j (g • y) = zmod2Sign g * φ j y)
    (hfin : LocallyFinite fun j ↦ Function.support (φ j)) (hsum : ∀ y, ∑ᶠ j, φ j y ^ 2 = 1) :
    (gLineBundle h hG).IsNumerable := by
  let t (j : J) : C(orbitRel.Quotient C₂ Y, ℝ) := orbitSq (φ j) (hφ j) (hodd j)
  have ht (j : J) (y : Y) : t j (Quotient.mk _ y) = φ j y ^ 2 := rfl
  have hsum' (b : orbitRel.Quotient C₂ Y) : ∑ᶠ j, t j b = 1 := Quotient.inductionOn b hsum
  let U (j : J) : SubMulAction G (orbitRel.Quotient C₂ Y) :=
    { carrier := Function.support (t j)
      smul_mem' := fun g b hb ↦ by rwa [hG] }
  have hU (j : J) : IsOpen (U j : Set (orbitRel.Quotient C₂ Y)) :=
    isOpen_ne_fun (t j).continuous continuous_const
  refine ⟨J, U, ⟨t, fun b ↦ ?_, fun j b ↦ ?_, fun b _ ↦ hsum' b, fun b ↦ (hsum' b).le⟩, hU,
    fun _ ↦ subset_rfl, fun j g b ↦ by rw [hG], fun j ↦ isTrivialOver h (hodd j) hG (U j) (hU j)
      (hφ j).continuousOn fun y hy h0 ↦ hy ((ht j y).trans (by rw [h0, sq, zero_mul]))⟩
  · induction b using Quotient.inductionOn with | _ y
    obtain ⟨V, hV, hVf⟩ := hfin y
    refine ⟨Quotient.mk _ '' V,
      (isOpenQuotientMap_quotientMk (Γ := C₂)).isOpenMap.image_mem_nhds hV, hVf.subset ?_⟩
    rintro j ⟨_, hj, z, hz, rfl⟩
    exact ⟨z, fun h0 ↦ hj ((ht j z).trans (by rw [h0, sq, zero_mul])), hz⟩
  · induction b using Quotient.inductionOn with | _ y
    exact sq_nonneg (φ j y)

/-- **Line bundles of finite type**: if `φ₀, …, φₙ₋₁` are odd functions on `Y`, not necessarily
continuous, such that `φ_j` is continuous on the open set `φ_j ≠ 0` and these sets cover `Y`, then
the line bundle is of finite type. -/
theorem isFiniteType_of_odd {n : ℕ} (φ : Fin n → Y → ℝ)
    (hodd : ∀ j (g : C₂) y, φ j (g • y) = zmod2Sign g * φ j y)
    (hopen : ∀ j, IsOpen (Function.support (φ j)))
    (hφ : ∀ j, ContinuousOn (φ j) (Function.support (φ j))) (hcov : ∀ y, ∃ j, φ j y ≠ 0) :
    (gLineBundle h hG).IsFiniteType := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel C₂ Y)) := isOpenQuotientMap_quotientMk
  let U (j : Fin n) : SubMulAction G (orbitRel.Quotient C₂ Y) :=
    { carrier := Quotient.mk _ '' Function.support (φ j)
      smul_mem' := fun g b hb ↦ by rwa [hG] }
  have hU (j : Fin n) (y : Y) (hy : (Quotient.mk _ y : orbitRel.Quotient C₂ Y) ∈ U j) :
      φ j y ≠ 0 := by
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨g, rfl⟩ := Quotient.exact hzy
    intro h0
    exact hz ((hodd j g y).trans (by rw [h0, mul_zero]))
  refine ⟨n, U, fun j ↦ hq.isOpenMap _ (hopen j), eq_univ_of_forall fun b ↦ ?_, fun j ↦
    isTrivialOver h (hodd j) hG (U j) (hq.isOpenMap _ (hopen j)) ((hφ j).mono (hU j)) (hU j)⟩
  induction b using Quotient.inductionOn with | _ y
  obtain ⟨j, hj⟩ := hcov y
  exact mem_iUnion.2 ⟨j, y, hj, rfl⟩

end General

/-! ### The example -/

/-- The group of the example acts trivially. -/
abbrev trivialAction (G X : Type) [Group G] : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The coordinate functions of the spheres on the space `Y`. -/
def totalCoordinate (I : Type) (j : Σ n : ℕ, Fin n) (y : Total I) : ℝ := coordinate j y.1.2

theorem hasEquivariantCharts_total (I : Type) :
    HasEquivariantCharts C₂ (Quotient.mk (orbitRel C₂ (Total I))) :=
  hasEquivariantCharts_of_odd fun y ↦ by
    obtain ⟨j, hj⟩ : ∃ j, coordinate j y.1.2 ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := finsum_coordinate_sq y.1.2
      simp [h] at h1
    exact ⟨totalCoordinate I j, (continuous_coordinate j).comp (by fun_prop),
      fun g z ↦ coordinate_smul g j z.1.2, hj⟩

/-- **Numerable and of finite type do not suffice** (tom Dieck, *Transformation Groups*, (9.7),
p. 69): for every compact group `G` there are a Hausdorff space `X` with a trivial action of `G` and
a real `G`-line bundle over `X` which is numerable and which is of finite type, but which has no
inverse bundle. -/
theorem exists_numerable_finiteType_not_invertible (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction G X) (_ : ContinuousSMul G X)
      (E : EquivariantVectorBundle.{0, 0, 0, 0} ℝ G X), T2Space X ∧
        (∀ (g : G) (x : X), g • x = x) ∧ E.IsNumerable ∧ E.IsFiniteType ∧ ¬ ∃ F, E.IsInverse F := by
  let Y := Total (Set ℕ)
  let X := orbitRel.Quotient C₂ Y
  let _ : MulAction G X := trivialAction G X
  have : ContinuousSMul G X := ⟨continuous_snd⟩
  have hG (g : G) (x : X) : g • x = x := rfl
  have h : HasEquivariantCharts C₂ (Quotient.mk (orbitRel C₂ Y)) := hasEquivariantCharts_total _
  refine ⟨X, inferInstance, inferInstance, inferInstance, gLineBundle h hG,
    Cech.t2Space_orbitRel_quotient_of_finite, hG, ?_, ?_, fun hE ↦ ?_⟩
  · have hc : Continuous fun y : Y ↦ y.1.2 := by fun_prop
    exact isNumerable_of_odd h hG (totalCoordinate _) (fun j ↦ (continuous_coordinate j).comp hc)
      (fun j g y ↦ coordinate_smul g j y.1.2) (locallyFinite_coordinate.preimage_continuous hc)
      fun y ↦ finsum_coordinate_sq y.1.2
  · let φ : Fin 2 → Y → ℝ := ![fun y ↦ fortSign y.1.1.1, fun y ↦ fortSign y.1.1.2]
    have h1 : Continuous fun y : Y ↦ y.1.1.1 := by fun_prop
    have h2 : Continuous fun y : Y ↦ y.1.1.2 := by fun_prop
    have hs (I : Type) : Function.support (fortSign (I := I)) = {a | a ≠ OnePoint.infty} :=
      Set.ext fortSign_ne_zero_iff
    have ho (I : Type) : IsOpen (Function.support (fortSign (I := I))) := by
      rw [hs]
      exact isOpen_compl_singleton
    have hc (I : Type) : ContinuousOn (fortSign (I := I)) (Function.support fortSign) := by
      rw [hs]
      exact continuousOn_compl_infty _
    refine isFiniteType_of_odd h hG φ (Fin.forall_fin_two.2 ⟨fun g y ↦ fortSign_smul g _,
      fun g y ↦ fortSign_smul g _⟩) (Fin.forall_fin_two.2 ⟨(ho _).preimage h1, (ho _).preimage h2⟩)
      (Fin.forall_fin_two.2 ⟨(hc _).comp h1.continuousOn fun _ hy ↦ hy,
        (hc _).comp h2.continuousOn fun _ hy ↦ hy⟩) fun y ↦ ?_
    by_cases hy : y.1.1.1 = OnePoint.infty
    · exact ⟨1, (fortSign_ne_zero_iff _).2 fun h3 ↦ y.2 ⟨hy, h3⟩⟩
    · exact ⟨0, (fortSign_ne_zero_iff _).2 hy⟩
  · have : Uncountable (Set ℕ) := (Cardinal.mk_le_aleph0_iff.not.1 (by
      rw [Cardinal.mk_set, Cardinal.mk_nat, not_le]
      exact Cardinal.cantor _)) |> not_countable_iff.1
    obtain ⟨n, f, h0, hodd⟩ := exists_odd_of_isInverse h hG hE
    exact no_odd_map f f.continuous h0 hodd

end TopComb.DoubleCover
