module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.ConePair
public import TopComb.EquivariantHomotopy.LocalizationFamilies.FamilyExcision
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.CellAttachmentHomotopy
public import TopComb.GCW.RelSubcomplex

/-!
# Equivariant cell complexes are numerable

Let `(X, A)` be a relative `G`-complex and `𝔉` a set of subgroups such that the isotropy group of
each cell is contained in a group of `𝔉`. Then the complement `X ∖ A` is an `𝔉`-numerable `G`-space
(`TopComb.RelGCWComplex.isFamilyNumerable_compl`); in particular each `G`-complex is numerable for
each set of subgroups which contains its isotropy groups. The dimension is not restricted. Compare
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.6, p. 47.

For each `n` there is an invariant function `φ_n ≥ 0` on `X` which is positive on the open
`n`-cells, together with a `G`-map from `{φ_n > 0}` to the disjoint union of the orbits `G/H_j` of
the `n`-cells (`TopComb.RelGCWComplex.exists_function_openCells`). On `X_n` this is the function `1
- |x|` of the cells; it is extended to `X`, together with the map to the orbits, by the homotopy
extension property, since a cone is contractible. Hence the subcomplex `X^𝔉` is excisive for `𝔉`
(`TopComb.RelGCWComplex.isFamilyExcisive_base`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

universe u v

namespace TopComb

namespace RelGCWComplex

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A : Set X}
  (K : RelGCWComplex G (univ : Set X) A)

omit [IsTopologicalGroup G] in
/-- The pair of `X` and a skeleton is a relative `G`-complex. -/
theorem nonempty_relGCWComplex_skeletonLT (n : ℕ) :
    Nonempty (RelGCWComplex G (univ : Set X) (K.skeletonLT n)) :=
  ⟨K.relOfCells (K.skeletonLT n) (K.isClosed_skeletonLT n) (fun g _ hx ↦ K.smul_mem_skeletonLT g hx)
    (K.base_subset_skeletonLT n) (subset_univ _) fun m j ⟨_, hx, hx'⟩ ↦
      (K.closedCell_subset_skeletonLT m j).trans
        (K.skeletonLT_mono ((K.mem_skeletonLT_of_mem_openCell hx).1 hx'))⟩

/-- **Functions which are positive on the open `n`-cells.** There are an invariant continuous
function `φ : X → [0, 1]` which is positive on the open `n`-cells, and a `G`-map from `{φ > 0}` to
the disjoint union of the orbits of the `n`-cells. -/
theorem exists_function_openCells (n : ℕ) : ∃ (φ : C(X, ℝ)) (hφ : ∀ (g : G) x, φ (g • x) = φ x),
    (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ (∀ x ∈ K.skeletonLT (n + 1), x ∉ K.skeletonLT n → 0 < φ x) ∧
      Nonempty (EquivariantMap G (posSet φ hφ) (Σ j : K.cell n, G ⧸ K.isotropy n j)) := by
  let L : Type u := Σ j : K.cell n, G ⧸ K.isotropy n j
  let Y : Type u := (conePair (G := G) L).carrier
  let c := K.cells n
  -- the map on `X_n`
  let k : c.ι → C(Unit × CubeDisk n, Y) := fun j ↦
    ⟨fun p ↦ conePair.mk ‖(p.2 : Fin n → ℝ)‖ (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2)
      fun _ ↦ ⟨j, ((1 : G) : G ⧸ K.isotropy n j)⟩,
      conePair.continuous_mk (continuous_subtype_val.comp continuous_snd).norm continuous_const⟩
  obtain ⟨F, hF, hFG, hFA, hFc⟩ := c.exists_extend_prod (W := Unit) (Y := Y)
    (K.isClosed_skeletonLT n) (fun _ ↦ conePair.apex L) continuousOn_const
    (fun g _ _ _ ↦ (conePair.smul_apex L g).symm) k
    (fun j g hg p ↦ conePair.ext rfl fun _ _ ↦ Sigma.ext rfl (heq_of_eq (by
      change ((g * 1 : G) : G ⧸ K.isotropy n j) = _
      rw [mul_one]
      exact QuotientGroup.eq.2 (by simpa using hg))))
    (fun j _ x hx ↦ conePair.ext (hx.trans conePair.height_apex.symm) fun h _ ↦
      absurd h (by
        change ¬ 0 < 1 - ‖(x : Fin n → ℝ)‖
        rw [hx, sub_self]
        exact lt_irrefl _))
  -- the extension to `X`
  obtain ⟨κ, hκ0, hκ1, hκG⟩ := conePair.exists_contraction (G := G) (E := L)
  obtain ⟨K'⟩ := K.nonempty_relGCWComplex_skeletonLT (n + 1)
  have hFc' : ContinuousOn (fun p : I × X ↦ F ((), p.2)) (univ ×ˢ K.skeletonLT (n + 1)) :=
    hF.comp (by fun_prop) fun p hp ↦ ⟨trivial, hp.2⟩
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := K'.isGCofibration.2.2 Y (.const X (conePair.apex L))
    (fun p ↦ κ (p.1, F ((), p.2))) (fun g _ ↦ (conePair.smul_apex L g).symm)
    (κ.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk hFc'))
    (fun g t a ha ↦ by rw [hFG g () a ha, hκG]) fun a _ ↦ hκ0 _
  let φ : C(X, ℝ) := ⟨fun x ↦ 1 - conePair.height (Φ (1, x)),
    continuous_const.sub (conePair.continuous_height.comp (by fun_prop))⟩
  have hφ : ∀ (g : G) x, φ (g • x) = φ x := fun g x ↦ by
    change 1 - conePair.height (Φ (1, g • x)) = _
    rw [hΦG, conePair.height_smul]
    rfl
  refine ⟨φ, hφ, fun x ↦ sub_nonneg.2 (conePair.height_le_one _),
    fun x ↦ sub_le_self _ (conePair.height_nonneg _), fun x hx hx' ↦ ?_,
    ⟨⟨⟨fun x ↦ conePair.base (Φ (1, x.1)) x.2, conePair.continuous_base_comp
      (Φ.continuous.comp (by fun_prop)) fun x ↦ x.2⟩, fun g x ↦ ?_⟩⟩⟩
  · change 0 < 1 - conePair.height (Φ (1, x))
    obtain ⟨j, g, y, hy, rfl⟩ := c.exists_eq x hx hx'
    rw [hΦA 1 _ hx, hκ1, hFc, conePair.height_smul]
    exact sub_pos.2 hy
  · have h1 : ∀ (z z' : (conePair (G := G) L).carrier) (h : 0 < 1 - conePair.height z)
        (h' : 0 < 1 - conePair.height z'), z' = g • z →
          conePair.base z' h' = g • conePair.base z h := by
      rintro z _ h h' rfl
      rfl
    exact h1 _ _ x.2 (g • x).2 (hΦG g 1 x.1)

omit [IsTopologicalGroup G] in
/-- For subgroups `L ≤ H` the projection `G/L → G/H` as a `G`-map. -/
def quotientProj {L H : Subgroup G} (h : L ≤ H) : EquivariantMap G (G ⧸ L) (G ⧸ H) :=
  ⟨⟨Subgroup.quotientMapOfLE h, continuous_quot_lift _ continuous_quot_mk⟩, fun g x ↦ by
    induction x using QuotientGroup.induction_on with
    | H a => rfl⟩

/-- **The complement of the base of a relative `G`-complex is numerable** for each set `𝔉` of
subgroups such that the isotropy group of each cell is contained in a group of `𝔉`. -/
theorem isFamilyNumerable_compl {𝔉 : Set (Subgroup G)}
    (h : ∀ n j, ∃ H ∈ 𝔉, K.isotropy n j ≤ H)
    (U : SubMulAction G X) (hU : ∀ x, x ∈ U ↔ x ∉ A) : IsFamilyNumerable 𝔉 U := by
  choose φ hφ h0 h1 hpos f using fun n ↦ K.exists_function_openCells n
  refine isFamilyNumerable_of_countable_cover
    (fun n ↦ (φ n).comp ⟨Subtype.val, continuous_subtype_val⟩) (fun n x ↦ h0 n x) (fun n x ↦ h1 n x)
    (fun n g x ↦ hφ n g x) (fun x ↦ ?_) fun n ↦ ?_
  · rcases K.mem_iff.1 (mem_univ (x : X)) with hx | ⟨n, j, hx⟩
    · exact absurd hx ((hU x).1 x.2)
    · exact ⟨n, hpos n x (K.openCell_subset_skeletonLT n j hx)
        (disjoint_left.1 (K.disjoint_openCell_skeletonLT le_rfl j) hx)⟩
  · have h2 : IsFamilyNumerable 𝔉 (Σ j : K.cell n, G ⧸ K.isotropy n j) :=
      isFamilyNumerable_sigma fun j ↦
        let ⟨_, hH, hle⟩ := h n j
        (isFamilyNumerable_quotient hH).comap (quotientProj hle)
    exact h2.comap ((f n).some.comp ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ _ ↦ rfl⟩)

/-- **The base of a relative `G`-complex is excisive** for each set `𝔉` of subgroups such that the
isotropy group of each cell is contained in a group of `𝔉`. -/
theorem isFamilyExcisive_base {𝔉 : Set (Subgroup G)} (h : ∀ n j, ∃ H ∈ 𝔉, K.isotropy n j ≤ H)
    (B : SubMulAction G X) (hB : (B : Set X) = A) : IsFamilyExcisive 𝔉 B := by
  subst hB
  let U : SubMulAction G X :=
    { carrier := {x | x ∉ B}
      smul_mem' := fun g x hx h ↦ hx (by simpa using B.smul_mem g⁻¹ h) }
  exact K.isGCofibration.isFamilyExcisive_of_compl (U := U) (fun _ hx ↦ hx)
    (K.isFamilyNumerable_compl h U fun _ ↦ .rfl)

end RelGCWComplex

end TopComb
