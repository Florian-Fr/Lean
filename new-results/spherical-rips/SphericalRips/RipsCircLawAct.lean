import SphericalRips.RipsAttachPad
import SphericalRips.RipsS2TypesPair
import SphericalRips.RipsModelHomCircle

/-!
# The rotation action on the non-merging balanced law spaces

The rotation group `SO(m)` acts on the labeled balanced tuples by rotating all points, and this
action descends to the non-merging law spaces `B'^C_N` (package notation) whenever the condition
`C` on point sets is invariant under rotations. On the circle they are written `C'_N`, to avoid a
clash with the manuscript's `B'_N`, which denotes a different space of laws on `S²`. On the circle
(`m = 2`) the rotations about the north pole of `S²`, the stabilizer `K ≅ S¹` of the pole in
`SO(3)`, act through the angle `K → S¹ → SO(2)`; these are the actions used to form the bundles
`SO(3) ×_{SO(2)} C_N(t)` of the manuscript (Section `sec:marked`).

* `isPosBasis_image_iff`, `pairCovering_image_iff`, `noPairCov_image_iff`: positive bases and
  pair-covering sets are invariant under linear isometries (no band hypothesis);
* `RotInv`: rotation-invariant conditions (`True`, `NoPairCov k`);
* the action `rotB` of `SOg m` on `BLaw m N α C`, jointly continuous (`continuous_rotB_apply`);
* equivariance of the level inclusions, the padding maps and the forgetful maps
  (`mono_rotB`, `pad_rotB`, `forgetC_rotB`);
* `circRot : Circle →* SOg 2`, `kRot : K →* SOg 2` and the action of `K` on the circle law spaces.
-/

noncomputable section

open Finset Topology
open scoped RealInnerProductSpace

namespace SphericalRips.CircLaw

open SphericalRips.Law SphericalRips.Attach

/-! ## Invariance of positive bases under linear isometries -/

section Invariance

variable {m : ℕ}

theorem sum_image_iso {M : Type*} [AddCommMonoid M] (L : Eu m ≃ₗᵢ[ℝ] Eu m) (B : Finset (Eu m))
    (f : Eu m → M) : ∑ v ∈ B.image L, f v = ∑ v ∈ B, f (L v) :=
  sum_image fun _ _ _ _ h => L.injective h

/-- A positive basis (of points, labeled by themselves) is carried to a positive basis by a linear
isometry. -/
theorem isPosBasis_image (L : Eu m ≃ₗᵢ[ℝ] Eu m) {B : Finset (Eu m)}
    (h : IsPosBasis (id : Eu m → Eu m) B) : IsPosBasis (id : Eu m → Eu m) (B.image L) := by
  obtain ⟨hcard, hdep, p, ⟨hp0, hpS, hp1, hpx⟩, hpos⟩ := h
  refine ⟨by rw [card_image_of_injective _ L.injective, hcard], ?_, fun v => p (L.symm v),
    ⟨fun v => hp0 _, fun v hv => hpS _ fun hv' => hv ?_, ?_, ?_⟩, fun v hv => ?_⟩
  · rw [Submodule.eq_bot_iff]
    rintro δ ⟨h0, h1, h2⟩
    have hmem : (fun v => δ (L v)) ∈ depSub (id : Eu m → Eu m) B := by
      refine ⟨fun v hv => h0 _ fun hv' => hv ?_, ?_, ?_⟩
      · obtain ⟨w, hw, hwv⟩ := mem_image.1 hv'
        rw [← L.injective hwv]; exact hw
      · rw [← h1, sum_image_iso]
      · have : ∑ v ∈ B, δ (L v) • (id v : Eu m) =
            L.symm (∑ v ∈ B.image L, δ v • (id v : Eu m)) := by
          rw [sum_image_iso, map_sum]
          simp
        rw [this, h2, map_zero]
    rw [hdep] at hmem
    have h0' := (Submodule.mem_bot ℝ).1 hmem
    funext v
    have := congrFun h0' (L.symm v)
    simpa using this
  · rw [← L.apply_symm_apply v]; exact mem_image_of_mem _ hv'
  · rw [sum_image_iso]; simpa using hp1
  · have : ∑ v ∈ B.image L, p (L.symm v) • (id v : Eu m) = L (∑ v ∈ B, p v • (id v : Eu m)) := by
      rw [sum_image_iso, map_sum]; simp
    rw [this, hpx, map_zero]
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    simpa using hpos w hw

theorem image_image_symm (L : Eu m ≃ₗᵢ[ℝ] Eu m) (B : Finset (Eu m)) :
    (B.image L).image L.symm = B := by
  rw [image_image]
  have : (L.symm ∘ L : Eu m → Eu m) = id := funext fun v => L.symm_apply_apply v
  rw [this, image_id]

theorem isPosBasis_image_iff (L : Eu m ≃ₗᵢ[ℝ] Eu m) {B : Finset (Eu m)} :
    IsPosBasis (id : Eu m → Eu m) (B.image L) ↔ IsPosBasis (id : Eu m → Eu m) B :=
  ⟨fun h => by simpa [image_image_symm] using isPosBasis_image L.symm h, isPosBasis_image L⟩

/-- Pair-covering sets are carried to pair-covering sets by linear isometries. -/
theorem pairCovering_image (L : Eu m ≃ₗᵢ[ℝ] Eu m) {X : Finset (Eu m)} (h : PairCovering X) :
    PairCovering (X.image L) := by
  intro u hu v hv huv
  obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
  obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
  obtain ⟨B, hB, hpb, huB, hvB⟩ := h u' hu' v' hv' fun h' => huv (by rw [h'])
  exact ⟨B.image L, image_subset_image hB, isPosBasis_image L hpb, mem_image_of_mem _ huB,
    mem_image_of_mem _ hvB⟩

theorem pairCovering_image_iff (L : Eu m ≃ₗᵢ[ℝ] Eu m) {X : Finset (Eu m)} :
    PairCovering (X.image L) ↔ PairCovering X :=
  ⟨fun h => by simpa [image_image_symm] using pairCovering_image L.symm h, pairCovering_image L⟩

/-- The absence of pair-covering subsets of `k` points is invariant under linear isometries. -/
theorem noPairCov_image (L : Eu m ≃ₗᵢ[ℝ] Eu m) {k : ℕ} {P : Finset (Eu m)}
    (h : NoPairCov k P) : NoPairCov k (P.image L) := by
  intro T hT hcard hpc
  refine h (T.image L.symm) (fun v hv => ?_) ?_ (pairCovering_image L.symm hpc)
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (hT hw)
    simpa using hu
  · rw [card_image_of_injective _ L.symm.injective, hcard]

theorem noPairCov_image_iff (L : Eu m ≃ₗᵢ[ℝ] Eu m) {k : ℕ} {P : Finset (Eu m)} :
    NoPairCov k (P.image L) ↔ NoPairCov k P :=
  ⟨fun h => by simpa [image_image_symm] using noPairCov_image L.symm h, noPairCov_image L⟩

end Invariance

/-! ## Rotation-invariant conditions -/

/-- A condition on finite point sets that is invariant under rotations. -/
class RotInv (m : ℕ) (C : Finset (Eu m) → Prop) : Prop where
  inv : ∀ (g : SOg m) (P : Finset (Eu m)), C P → C (P.image (rot m g))

instance rotInv_true (m : ℕ) : RotInv m fun _ => True := ⟨fun _ _ _ => trivial⟩

instance rotInv_noPairCov (m k : ℕ) : RotInv m (NoPairCov k) :=
  ⟨fun g _ h => noPairCov_image (rot m g) h⟩

/-! ## The action on labeled tuples and on laws -/

section Action

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} [RotInv m C]

theorem image_rot (g : SOg m) (x : Fin N → Eu m) :
    univ.image (fun i => rot m g (x i)) = (univ.image x).image (rot m g) := by
  rw [image_image]; rfl

theorem rot_mem_balLabC (g : SOg m) (z : BalLab m N α C) :
    ((fun i => rot m g (z.1.1 i)), z.1.2) ∈ balLab m N α C := by
  obtain ⟨⟨hu, hb⟩, hC, hp⟩ := z.2
  refine ⟨⟨fun i => by rw [norm_rot]; exact hu i, fun i j hij => ?_⟩, ?_,
    ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩⟩
  · simp only [inner_rot]; exact hb i j hij
  · change C (univ.image fun i => rot m g (z.1.1 i))
    rw [image_rot]; exact RotInv.inv g _ hC
  · have h2 : ∑ i ∈ univ, z.1.2 i • z.1.1 i = 0 := hp.2.2.2
    change ∑ i ∈ univ, z.1.2 i • rot m g (z.1.1 i) = 0
    have h3 : ∑ i ∈ univ, z.1.2 i • rot m g (z.1.1 i) =
        rot m g (∑ i ∈ univ, z.1.2 i • z.1.1 i) := by
      rw [map_sum]; simp only [map_smul]
    rw [h3, h2, map_zero]

/-- The rotation of a labeled balanced tuple. -/
def rotLabC (g : SOg m) (z : BalLab m N α C) : BalLab m N α C := ⟨_, rot_mem_balLabC g z⟩

@[simp] theorem rotLabC_fst (g : SOg m) (z : BalLab m N α C) (i : Fin N) :
    (rotLabC g z).1.1 i = rot m g (z.1.1 i) := rfl

@[simp] theorem rotLabC_snd (g : SOg m) (z : BalLab m N α C) :
    (rotLabC g z).1.2 = z.1.2 := rfl

theorem continuous_rotLabC :
    Continuous fun q : SOg m × BalLab m N α C => rotLabC q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun q : SOg m × BalLab m N α C => (q.1, q.2.1.1) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have h2 : Continuous fun q : SOg m × BalLab m N α C => fun i => rot m q.1 (q.2.1.1 i) :=
    (continuous_rot_apply_pi (m := m) (ι := Fin N)).comp
      (f := fun q : SOg m × BalLab m N α C => (q.1, q.2.1.1)) h1
  exact h2.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

theorem lawKey_rotLabC (g : SOg m) (z : BalLab m N α C) :
    lawKey (rotLabC g z).1 = (lawKey z.1).map fun a => (rot m g a.1, a.2) :=
  lawKey_rot g z.1.1 z.1.2

theorem rotB_key (g : SOg m) (z z' : BalLab m N α C) (h : lawKey z.1 = lawKey z'.1) :
    BLaw.mk (rotLabC g z) = BLaw.mk (rotLabC g z') :=
  BLaw.mk_eq_mk_iff.mpr (by rw [lawKey_rotLabC, lawKey_rotLabC, h])

theorem continuous_rotLabC_left (g : SOg m) :
    Continuous fun z : BalLab m N α C => rotLabC g z := by
  refine Continuous.subtype_mk ?_ _
  refine (continuous_pi fun i => ?_).prodMk (continuous_snd.comp continuous_subtype_val)
  exact (rot m g).continuous.comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))

theorem continuous_mk_rotLabC (g : SOg m) :
    Continuous fun z : BalLab m N α C => BLaw.mk (rotLabC g z) :=
  BLaw.continuous_mk.comp (continuous_rotLabC_left g)

/-- The rotation of laws, as a continuous map. -/
def rotB (g : SOg m) : C(BLaw m N α C, BLaw m N α C) :=
  BLaw.lift ⟨fun z => BLaw.mk (rotLabC g z), continuous_mk_rotLabC g⟩ (rotB_key g)

@[simp] theorem rotB_mk (g : SOg m) (z : BalLab m N α C) :
    rotB g (BLaw.mk z) = BLaw.mk (rotLabC g z) := rfl

theorem rotB_one (q : BLaw m N α C) : rotB 1 q = q := by
  induction q using BLaw.ind with
  | h z =>
    rw [rotB_mk]
    congr 1
    refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
    change rot m 1 (z.1.1 i) = z.1.1 i
    rw [map_one]; rfl

theorem rotB_mul (g h : SOg m) (q : BLaw m N α C) : rotB (g * h) q = rotB g (rotB h q) := by
  induction q using BLaw.ind with
  | h z =>
    rw [rotB_mk, rotB_mk, rotB_mk]
    congr 1
    refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
    change rot m (g * h) (z.1.1 i) = rot m g (rot m h (z.1.1 i))
    rw [map_mul]; rfl

/-- **The rotation action on laws is jointly continuous.** -/
theorem continuous_rotB_apply : Continuous fun p : SOg m × BLaw m N α C => rotB p.1 p.2 := by
  refine BLaw.isQuotientMap_mk.continuous_lift_prod_right
    (g := fun p : SOg m × BLaw m N α C => rotB p.1 p.2) ?_
  exact BLaw.continuous_mk.comp continuous_rotLabC

/-- **The level inclusions are equivariant.** -/
theorem mono_rotB {α' : ℝ} (h : α ≤ α') (g : SOg m) (q : BLaw m N α C) :
    BLaw.mono h (rotB g q) = rotB g (BLaw.mono h q) := by
  induction q using BLaw.ind with
  | h z => rw [rotB_mk, BLaw.mono_mk, BLaw.mono_mk, rotB_mk]; rfl

theorem padTup_rot (g : SOg m) (z : (Fin N → Eu m) × (Fin N → ℝ)) :
    padTup ((fun i => rot m g (z.1 i)), z.2) =
      ((fun i => rot m g ((padTup z).1 i)), (padTup z).2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  induction i using Fin.lastCases with
  | last =>
    simp only [padTup, Fin.snoc_last, padPt]
    split_ifs
    · rfl
    · exact (map_zero (rot m g)).symm
  | cast i => simp [padTup]

/-- **The padding maps are equivariant.** -/
theorem pad_rotB (hα : BandParam m α) (g : SOg m) (q : BLaw m N α C) :
    BLaw.pad hα (rotB g q) = rotB g (BLaw.pad hα q) := by
  induction q using BLaw.ind with
  | h z =>
    rw [rotB_mk, BLaw.pad_mk, BLaw.pad_mk, rotB_mk]
    congr 1
    exact Subtype.ext (padTup_rot g z.1)

omit [RotInv m C] in
/-- **Forgetting the condition is equivariant.** -/
theorem forgetC_rotB [RotInv m C] (g : SOg m) (q : BLaw m N α C) :
    forgetC (rotB g q) = rotB g (forgetC q) := by
  induction q using BLaw.ind with
  | h z => rw [rotB_mk, forgetC_mk, forgetC_mk, rotB_mk]; rfl

end Action

/-! ## The rotations of the circle and the stabilizer of the pole -/

section Circle

open SphericalRips.ModelHom (K angle re_sq_add_im_sq continuous_angle)

/-- The matrix of the rotation of the plane by the angle of `z ∈ S¹`. -/
def circMat (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]

theorem circMat_mem (z : Circle) : circMat z ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have h := re_sq_add_im_sq z
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith
  · simp [circMat, Matrix.det_fin_two]; nlinarith

/-- **The rotation of the plane by the angle of `z`**, as a homomorphism `S¹ → SO(2)`. -/
def circRot : Circle →* SOg 2 where
  toFun z := ⟨circMat z, circMat_mem z⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [circMat]
  map_mul' z w := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circMat, Complex.mul_re, Complex.mul_im] <;> ring

theorem coe_circRot (z : Circle) : ((circRot z : SOg 2) : Matrix (Fin 2) (Fin 2) ℝ) = circMat z :=
  rfl

theorem continuous_circRot : Continuous (circRot : Circle → SOg 2) := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [circMat] <;> fun_prop

/-- The rotation `circRot z` in coordinates. -/
theorem rot_circRot_apply (z : Circle) (v : Eu 2) :
    rot 2 (circRot z) v =
      !₂[(z : ℂ).re * v 0 - (z : ℂ).im * v 1, (z : ℂ).im * v 0 + (z : ℂ).re * v 1] := by
  rw [rot_apply]
  ext i
  fin_cases i
  · simp [coe_circRot, circMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [coe_circRot, circMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **The rotations about the pole act on the plane** through their angle: `K → S¹ → SO(2)`.
Under the identification of the plane with the orthogonal complement of the pole (the last two
coordinates of `ℝ³`), this is the restriction of the action of `K ⊆ SO(3)`. -/
def kRot : K →* SOg 2 := circRot.comp angle

theorem continuous_kRot : Continuous (kRot : K → SOg 2) :=
  continuous_circRot.comp continuous_angle

variable {N : ℕ} {α : ℝ} {C : Finset (Eu 2) → Prop} [RotInv 2 C]

/-- **The action of the stabilizer `K` of the pole on the circle law spaces** `C_N(t) = C'_N(t)`
(`m = 2`): `k` rotates every point by `kRot k`. -/
instance : MulAction K (BLaw 2 N α C) where
  smul k q := rotB (kRot k) q
  one_smul q := by
    change rotB (kRot 1) q = q
    rw [map_one, rotB_one]
  mul_smul k l q := by
    change rotB (kRot (k * l)) q = rotB (kRot k) (rotB (kRot l) q)
    rw [map_mul, rotB_mul]

theorem kSmul_def (k : K) (q : BLaw 2 N α C) : k • q = rotB (kRot k) q := rfl

theorem kSmul_mk (k : K) (z : BalLab 2 N α C) : k • BLaw.mk z = BLaw.mk (rotLabC (kRot k) z) :=
  rfl

omit [RotInv 2 C] in
theorem continuous_kRot_prod : Continuous fun p : K × BLaw 2 N α C => (kRot p.1, p.2) :=
  (continuous_kRot.comp continuous_fst).prodMk continuous_snd

theorem continuous_kSmul : Continuous fun p : K × BLaw 2 N α C => rotB (kRot p.1) p.2 :=
  (continuous_rotB_apply (m := 2) (N := N) (α := α) (C := C)).comp
    (f := fun p : K × BLaw 2 N α C => (kRot p.1, p.2)) continuous_kRot_prod

instance : ContinuousSMul K (BLaw 2 N α C) := ⟨continuous_kSmul⟩

theorem mono_kSmul {α' : ℝ} (h : α ≤ α') (k : K) (q : BLaw 2 N α C) :
    BLaw.mono h (k • q) = k • BLaw.mono h q :=
  mono_rotB h (kRot k) q

theorem pad_kSmul (hα : BandParam 2 α) (k : K) (q : BLaw 2 N α C) :
    BLaw.pad hα (k • q) = k • BLaw.pad hα q :=
  pad_rotB hα (kRot k) q

omit [RotInv 2 C] in
theorem forgetC_kSmul [RotInv 2 C] (k : K) (q : BLaw 2 N α C) :
    forgetC (k • q) = k • forgetC q :=
  forgetC_rotB (kRot k) q

end Circle

end SphericalRips.CircLaw
