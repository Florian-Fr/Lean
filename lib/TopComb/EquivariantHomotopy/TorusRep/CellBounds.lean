module

public import TopComb.EquivariantHomotopy.TorusRep.PolydiscExtension
public import TopComb.EquivariantHomotopy.HomotopyRepresentation
public import TopComb.GCW.FixedPoints
public import TopComb.EquivariantHomotopy.HomotopyRep.CellDimension

/-!
# The dimension of the cells of a homotopy representation of a torus

Let `X` be a `T`-complex for a torus `T` such that the fixed set of a closed subgroup `H` has
covering dimension `n(H)`. A cell `T/K × D^k` lies in the fixed set of `K`, therefore `k ≤ n(K)`.
If `K` is not equal to `T`, the orbit `T/K` contains an arc and `k + 1 ≤ n(K)`. The second
inequality is the reason why the obstruction groups of T. tom Dieck, *Transformation Groups*,
II.4, vanish for the torus.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace
open scoped unitInterval

namespace TopComb.TorusRep

section Disks

/-- A homotopy sphere of dimension `N - 1` has the extension property for the disks of dimension
less than `N`. -/
theorem diskExtension_of_hasIndex {Z : Type*} [TopologicalSpace Z] {N p : ℕ}
    (h : HomotopySphere.HasIndex Z N) (hp : p < N) : DiskExtension Z p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hp
  have hc (q : ℕ) (hq : q < p + n) (z : Z) : Subsingleton (HomotopyGroup.Pi q Z z) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hq)
    obtain ⟨e⟩ := h
    have h1 : p + n + 1 = m + 2 := by omega
    have h2 : IsNConnected m (HomotopySphere.Model (p + n + 1)) := h1 ▸ isNConnected_sphere m
    have h3 : IsNConnected m Z := e.isNConnected_space_iff.mpr h2
    rw [isNConnected_def] at h3
    exact h3.2 q (by omega) z
  have hne : Nonempty Z := by
    obtain ⟨e⟩ := h
    obtain ⟨x⟩ := HomotopySphere.nonempty_model (p + n)
    exact ⟨e.symm x⟩
  let c : C(Z, Unit) := ⟨fun _ => (), continuous_const⟩
  have hf : c.IsNConnected p :=
    { exists_joined := fun y => ⟨hne.some, ⟨Path.refl _⟩⟩
      injective := fun q hq z => by
        have := hc q (by omega) z
        exact Function.injective_of_subsingleton _
      surjective := fun q hq z => by
        have : Subsingleton (HomotopyGroup.Pi q Unit ()) := by
          refine ⟨fun a b => ?_⟩
          induction a using Quotient.inductionOn
          induction b using Quotient.inductionOn
          exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => rfl))
        exact Function.surjective_to_subsingleton _ }
  intro a
  obtain ⟨a', ha', -⟩ := hf.hasDiskLifting le_rfl a ⟨fun _ => (), continuous_const⟩ fun _ => rfl
  exact ⟨a', ha'⟩

end Disks

section Paths

variable {T : Type*} [CommGroup T] [TopologicalSpace T] {k : ℕ}

/-- **Arcs in homogeneous spaces of a torus.** For a proper closed subgroup `K` there is a path in
`T` which gives an injective map to `T/K`. -/
theorem exists_arc (e : T ≃ₜ* (Fin k → Circle)) {K : Subgroup T} (hK : IsClosed (K : Set T))
    (hne : K ≠ ⊤) : ∃ γ : C(ℝ, T), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (γ s)⁻¹ * γ t ∈ K → s = t := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    by_contra! h
    exact hne (eq_top_iff.mpr fun x _ => h x)
  let θ : Fin k → ℝ := fun i => Complex.arg (e x i)
  let γ : ℝ → T := fun t => e.symm fun i => Circle.exp (t * θ i)
  have hγ : Continuous γ := e.symm.continuous.comp (by fun_prop)
  have hadd (s t : ℝ) : γ (s + t) = γ s * γ t := by
    change e.symm _ = e.symm _ * e.symm _
    rw [← map_mul]
    exact congrArg e.symm (funext fun i => by rw [add_mul, Circle.exp_add]; rfl)
  have h0 : γ 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  have hneg (s : ℝ) : γ (-s) = (γ s)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← hadd, neg_add_cancel, h0]
  have h1 : γ 1 = x := by
    refine e.injective ?_
    change e (e.symm _) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact funext fun i => by rw [one_mul]; exact Circle.exp_arg _
  let A : AddSubgroup ℝ :=
    { carrier := γ ⁻¹' K
      zero_mem' := by change γ 0 ∈ K; rw [h0]; exact K.one_mem
      add_mem' := fun {s t} hs ht => by
        change γ (s + t) ∈ K; rw [hadd]; exact K.mul_mem hs ht
      neg_mem' := fun {s} hs => by change γ (-s) ∈ K; rw [hneg]; exact K.inv_mem hs }
  have hA : IsClosed (A : Set ℝ) := hK.preimage hγ
  have hA1 : (1 : ℝ) ∉ A := fun h => hx (h1 ▸ h)
  obtain ⟨ε, hε, hεA⟩ : ∃ ε > 0, ∀ s ∈ A, |s| ≤ ε → s = 0 := by
    rcases AddSubgroup.dense_or_isCyclic A with h | ⟨⟨a, ha'⟩, ha⟩
    · have h2 : (1 : ℝ) ∈ closure (A : Set ℝ) := h 1
      rw [hA.closure_eq] at h2
      exact (hA1 h2).elim
    · by_cases h0 : a = 0
      · refine ⟨1, one_pos, fun s hs _ => ?_⟩
        obtain ⟨n, hn⟩ := ha ⟨s, hs⟩
        have h2 : n • a = s := congrArg Subtype.val hn
        rw [← h2, h0, smul_zero]
      · have h2 : 0 < |a| := abs_pos.mpr h0
        refine ⟨|a| / 2, by positivity, fun s hs hle => ?_⟩
        obtain ⟨n, hn⟩ := ha ⟨s, hs⟩
        obtain rfl : n • a = s := congrArg Subtype.val hn
        rw [zsmul_eq_mul, abs_mul] at hle
        have h3 : |(n : ℝ)| < 1 := by nlinarith
        have h4 : n = 0 := by
          rw [← Int.cast_abs] at h3
          have : |n| < 1 := by exact_mod_cast h3
          exact Int.abs_lt_one_iff.mp this
        rw [h4, zero_smul]
  refine ⟨⟨fun t => γ (ε * t), hγ.comp (by fun_prop)⟩, fun s hs t ht h => ?_⟩
  have h2 : ε * t - ε * s ∈ A := by
    change γ _ ∈ K
    rw [sub_eq_neg_add, hadd, hneg]
    exact h
  have h3 := hεA _ h2 (by
    rw [← mul_sub, abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (abs_le.mpr ⟨by linarith [hs.2, ht.1], by
      linarith [hs.1, ht.2]⟩))
  rw [← mul_sub] at h3
  linarith [(mul_eq_zero.mp h3).resolve_left hε.ne']

end Paths

section Cells

universe u v

variable {T : Type v} {X : Type u} [CommGroup T] [TopologicalSpace T] [TopologicalSpace X]
  [MulAction T X] [ContinuousSMul T X] [T2Space X] {D : Set X}
  (K : RelGCWComplex T (univ : Set X) D)

/-- The point `z / 2` of the interior of the disc. -/
def halfPoint {n : ℕ} (z : Icc (0 : Fin n → ℝ) 1) : CubeDisk n :=
  ⟨(1 / 2 : ℝ) • z.1, by
    have hz : ‖z.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (z.2.1 i)]
      exact z.2.2 i
    rw [mem_closedBall_zero_iff, norm_smul]
    norm_num
    linarith⟩

theorem norm_halfPoint {n : ℕ} (z : Icc (0 : Fin n → ℝ) 1) : ‖(halfPoint z).1‖ < 1 := by
  have hz : ‖z.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (z.2.1 i)]
    exact z.2.2 i
  change ‖(1 / 2 : ℝ) • z.1‖ < 1
  rw [norm_smul]
  norm_num
  linarith

theorem continuous_halfPoint {n : ℕ} : Continuous (halfPoint (n := n)) :=
  Continuous.subtype_mk (by fun_prop) _

theorem halfPoint_injective {n : ℕ} : Function.Injective (halfPoint (n := n)) := fun z w h =>
  Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h))

omit [ContinuousSMul T X] in
/-- The fixed set of the isotropy group of a cell of dimension `n` has dimension at least `n`. -/
theorem not_hasCoveringDimLT_isotropy (n : ℕ) (j : K.cell n) :
    ¬ HasCoveringDimLT (fixedPoints (K.isotropy n j) X) n := fun hd => by
  let f : Icc (0 : Fin n → ℝ) 1 → fixedPoints (K.isotropy n j) X := fun z =>
    ⟨K.charMap n j (halfPoint z), fun g => (K.cells n).smul_charMap j g g.2 _⟩
  have hf : Continuous f :=
    ((K.charMap n j).continuous.comp continuous_halfPoint).subtype_mk _
  have hi : Function.Injective f := fun z w h => by
    have h1 : (1 : T) • K.charMap n j (halfPoint z) = (1 : T) • K.charMap n j (halfPoint w) := by
      rw [one_smul, one_smul]
      exact congrArg Subtype.val h
    exact halfPoint_injective ((K.cells n).injective (norm_halfPoint z) (norm_halfPoint w) h1).2.1
  exact not_hasCoveringDimLT_unitCube_pi n ((hf.isClosedEmbedding hi).hasCoveringDimLT hd)

/-- If the isotropy group of a cell of dimension `n` is not equal to the torus `T`, its fixed set
has dimension at least `n + 1`. -/
theorem not_hasCoveringDimLT_isotropy_succ {k : ℕ} (e : T ≃ₜ* (Fin k → Circle)) (n : ℕ)
    (j : K.cell n) (hj : K.isotropy n j ≠ ⊤) :
    ¬ HasCoveringDimLT (fixedPoints (K.isotropy n j) X) (n + 1) := fun hd => by
  obtain ⟨γ, hγ⟩ := exists_arc e ((K.cells n).isClosed_isotropy j) hj
  let tl : Icc (0 : Fin (n + 1) → ℝ) 1 → Icc (0 : Fin n → ℝ) 1 := fun z =>
    ⟨fun i => z.1 i.succ, fun i => z.2.1 i.succ, fun i => z.2.2 i.succ⟩
  have htl : Continuous tl := Continuous.subtype_mk
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val) _
  let f : Icc (0 : Fin (n + 1) → ℝ) 1 → fixedPoints (K.isotropy n j) X := fun z =>
    ⟨γ (z.1 0) • K.charMap n j (halfPoint (tl z)), fun g => by
      change (g : T) • γ (z.1 0) • K.charMap n j (halfPoint (tl z)) = _
      rw [smul_comm, (K.cells n).smul_charMap j g g.2 _]⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.smul (γ.continuous.comp ?_)
      ((K.charMap n j).continuous.comp (continuous_halfPoint.comp htl))) _
    exact (continuous_apply 0).comp continuous_subtype_val
  have hi : Function.Injective f := fun z w h => by
    obtain ⟨-, h1, h2⟩ := (K.cells n).injective (norm_halfPoint (tl z)) (norm_halfPoint (tl w))
      (congrArg Subtype.val h)
    have h3 := congrArg Subtype.val (halfPoint_injective h1)
    have h4 := hγ _ ⟨z.2.1 0, z.2.2 0⟩ _ ⟨w.2.1 0, w.2.2 0⟩ h2
    exact Subtype.ext (funext fun i => Fin.cases h4 (fun i => congrFun h3 i) i)
  exact not_hasCoveringDimLT_unitCube_pi (n + 1) ((hf.isClosedEmbedding hi).hasCoveringDimLT hd)

variable {d : Subgroup T → ℕ}

/-- The fixed set of a larger subgroup has a smaller dimension. -/
theorem dimension_antitone (hd : ∀ H : Subgroup T, IsClosed (H : Set T) →
    HomotopySphere.HasExpectedDimension (fixedPoints H X) (d H)) {H L : Subgroup T}
    (hH : IsClosed (H : Set T)) (hL : IsClosed (L : Set T)) (h : L ≤ H) : d H ≤ d L := by
  have h1 := (HomotopySphere.hasExpectedDimension_iff.mp (hd L hL)).1
  have h2 := (HomotopySphere.hasExpectedDimension_iff.mp (hd H hH)).2
  by_contra! h3
  refine h2 _ h3 ?_
  let i : fixedPoints H X → fixedPoints L X := fun x => ⟨x.1, fun g => x.2 ⟨g, h g.2⟩⟩
  have hc : IsClosed (fixedPoints H X) := isClosed_fixedPoints_of_subgroup H
  have hi : IsClosedEmbedding i := by
    refine IsClosedEmbedding.of_comp_iff (g := Subtype.val)
      (isClosed_fixedPoints_of_subgroup L).isClosedEmbedding_subtypeVal |>.mp ?_
    exact hc.isClosedEmbedding_subtypeVal
  exact hi.hasCoveringDimLT h1

omit [ContinuousSMul T X] in
/-- The dimension of a cell is at most the dimension `d(K) - 1` of the fixed set of its isotropy
group `K`. -/
theorem cell_lt (hd : ∀ H : Subgroup T, IsClosed (H : Set T) →
    HomotopySphere.HasExpectedDimension (fixedPoints H X) (d H)) (n : ℕ) (j : K.cell n) :
    n < d (K.isotropy n j) := by
  by_contra! h
  exact not_hasCoveringDimLT_isotropy K n j ((HomotopySphere.hasExpectedDimension_iff.mp
    (hd _ ((K.cells n).isClosed_isotropy j))).1.mono h)

/-- The dimension of a cell with isotropy group `K ≠ T` is less than `d(K) - 1`. -/
theorem cell_succ_lt {k : ℕ} (e : T ≃ₜ* (Fin k → Circle))
    (hd : ∀ H : Subgroup T, IsClosed (H : Set T) →
      HomotopySphere.HasExpectedDimension (fixedPoints H X) (d H)) (n : ℕ) (j : K.cell n)
    (hj : K.isotropy n j ≠ ⊤) : n + 1 < d (K.isotropy n j) := by
  by_contra! h
  exact not_hasCoveringDimLT_isotropy_succ K e n j hj ((HomotopySphere.hasExpectedDimension_iff.mp
    (hd _ ((K.cells n).isClosed_isotropy j))).1.mono h)

end Cells

end TopComb.TorusRep
