import SphericalRips.RipsMarkLiftBun
import SphericalRips.RipsS2TypesCover

/-!
# Point sets of marked lifts

Manuscript, Section `sec:marked` (the proof of Theorem `thm:marked`). The marked lift of a set
`S ⊆ S¹` with parameter `0 < a < 1` is the point set `liftSet a S = {e₀} ∪ {-a e₀ + √(1-a²) y}`
on `S²` (the apex `e₀` and the ring over `S`). This module collects its geometry:

* `image_liftTup`: the points of a lifted tuple form the lifted point set;
* `apexPt_mem_of_isPosBasis`: every positive basis inside a lifted set contains the apex (the ring
  lies in the open half-space `x₀ < 0`), and `isPosBasis_ring`: its ring points lie over a positive
  basis of `ℝ²`; hence `pairCovering_ring` and **`noPairCov_liftSet`**: if `S` has no pair-covering
  set of `k` points, the lift has none of `k + 1` points (manuscript: "positive bases of a lift
  contain the apex");
* `eq_apexPt_of_tight`: if every ring point has a non-obtuse partner, the apex is the only point
  of the lift tight (inner product `-a`) to all the others;
* `rR`: the rotation `(x, y, z) ↦ (-z, x, -y)` of determinant one carrying the apex `-e₂` of the
  lifts of `SphericalRips.lift` to the pole `e₀` and the ring at height `h` to the ring
  of the marked lift over the reflected polygon (`rot_rR_lift_none`, `rot_rR_lift_some`);
* `mem_K_iff`: a rotation lies in the stabilizer `K` of the pole exactly when it fixes `e₀`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips.MarkRel

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw SphericalRips.MarkLift
open SphericalRips.ModelHom (K SO3)

/-! ## Coordinates -/

theorem sum_smul_apply {m : ℕ} {κ : Type*} (s : Finset κ) (f : κ → ℝ) (v : κ → Eu m)
    (k : Fin m) : (∑ i ∈ s, f i • v i) k = ∑ i ∈ s, f i * v i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, PiLp.add_apply, ih]; simp

theorem eu2_ext' {u v : Eu 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

/-! ## Lifted point sets -/

/-- **The point set of a marked lift**: the apex `e₀` and the ring points over `S`. -/
def liftSet (a : ℝ) (S : Finset (Eu 2)) : Finset (Eu 3) := insert apexPt (S.image (ringPt a))

variable {a : ℝ} {S : Finset (Eu 2)}

theorem mem_liftSet {v : Eu 3} : v ∈ liftSet a S ↔ v = apexPt ∨ ∃ y ∈ S, ringPt a y = v := by
  simp [liftSet]

theorem apexPt_mem_liftSet : apexPt ∈ liftSet a S := mem_insert_self _ _

theorem ringPt_mem_liftSet {y : Eu 2} (hy : y ∈ S) : ringPt a y ∈ liftSet a S :=
  mem_insert_of_mem (mem_image_of_mem _ hy)

theorem apexPt_not_mem_image (ha : 0 ≤ a) : apexPt ∉ S.image (ringPt a) := by
  intro h
  obtain ⟨y, -, hy⟩ := mem_image.mp h
  exact ringPt_ne_apexPt y ha hy

theorem card_liftSet (ha0 : 0 ≤ a) (ha1 : a < 1) : (liftSet a S).card = S.card + 1 := by
  have hsq : a ^ 2 < 1 := by nlinarith
  rw [liftSet, card_insert_of_notMem (apexPt_not_mem_image ha0),
    card_image_of_injective _ (ringPt_injective hsq)]

theorem liftSet_mono {S' : Finset (Eu 2)} (h : S ⊆ S') : liftSet a S ⊆ liftSet a S' :=
  insert_subset_insert _ (image_subset_image h)

theorem image_liftTup {N : ℕ} (x : Fin N → Eu 2) :
    univ.image (liftTup a x) = liftSet a (univ.image x) := by
  ext v
  simp only [mem_image, mem_univ, true_and, liftSet, mem_insert, Fin.exists_fin_succ,
    liftTup_zero, liftTup_succ, exists_exists_eq_and]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h

/-- A lifted set splits as the apex and the ring points over a subset. -/
theorem eq_insert_filter {B : Finset (Eu 3)} (hB : B ⊆ liftSet a S) (hapex : apexPt ∈ B) :
    B = insert apexPt ((S.filter fun y => ringPt a y ∈ B).image (ringPt a)) := by
  ext v
  simp only [mem_insert, mem_image, mem_filter]
  constructor
  · intro hv
    rcases mem_liftSet.mp (hB hv) with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, ⟨hy, hv⟩, rfl⟩
  · rintro (rfl | ⟨y, ⟨-, hy⟩, rfl⟩)
    · exact hapex
    · exact hy

/-- The points of a lift of unit vectors are unit vectors. -/
theorem norm_of_mem_liftSet (ha0 : 0 ≤ a) (ha1 : a < 1) (hS : ∀ y ∈ S, ‖y‖ = 1) :
    ∀ v ∈ liftSet a S, ‖v‖ = 1 := by
  have hsq : a ^ 2 ≤ 1 := by nlinarith
  intro v hv
  rcases mem_liftSet.mp hv with rfl | ⟨y, hy, rfl⟩
  · exact norm_apexPt
  · exact norm_ringPt hsq (hS y hy)

/-- **Pair bound of a lift**: a base with pair bound `-c` lifts to pair bound `-a` when
`c (1 - a) ≤ a`. -/
theorem pair_liftSet {c : ℝ} (hring : c * (1 - a) ≤ a) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hS : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → -c ≤ ⟪y, y'⟫) :
    ∀ v ∈ liftSet a S, ∀ u ∈ liftSet a S, v ≠ u → -a ≤ ⟪v, u⟫ := by
  have hsq : a ^ 2 < 1 := by nlinarith
  intro v hv u hu hvu
  rcases mem_liftSet.mp hv with rfl | ⟨y, hy, rfl⟩ <;>
    rcases mem_liftSet.mp hu with rfl | ⟨y', hy', rfl⟩
  · exact absurd rfl hvu
  · rw [inner_apexPt_ringPt]
  · rw [inner_ringPt_apexPt]
  · rw [inner_ringPt hsq.le]
    have hne : y ≠ y' := fun e => hvu (by rw [e])
    have h2 : 0 ≤ 1 - a ^ 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_left (hS y hy y' hy' hne) h2
    nlinarith

/-! ## Positive bases of lifted sets -/

/-- **Positive bases of a lift contain the apex** (the ring lies in the half-space
`x₀ = -a < 0`). -/
theorem apexPt_mem_of_isPosBasis (ha : 0 < a) {B : Finset (Eu 3)} (hB : B ⊆ liftSet a S)
    (hb : IsPosBasis (id : Eu 3 → Eu 3) B) : apexPt ∈ B := by
  by_contra hne
  obtain ⟨-, -, q, ⟨-, -, hq1, hqz⟩, -⟩ := hb
  have h0 : ∀ v ∈ B, v 0 = -a := fun v hv => by
    rcases mem_liftSet.1 (hB hv) with rfl | ⟨y, -, rfl⟩
    · exact absurd hv hne
    · rfl
  have hc := congrArg (fun w : Eu 3 => w 0) hqz
  simp only [id, sum_smul_apply, PiLp.zero_apply] at hc
  rw [sum_congr rfl fun v hv => by rw [h0 v hv], ← sum_mul, hq1] at hc
  linarith

/-- **The ring of a positive basis of a lift lies over a positive basis of the plane.** -/
theorem isPosBasis_ring (ha0 : 0 < a) (ha1 : a < 1) (hS : NoSmall (id : Eu 2 → Eu 2) S)
    {B : Finset (Eu 3)} (hB : B ⊆ liftSet a S) (hb : IsPosBasis (id : Eu 3 → Eu 3) B) :
    IsPosBasis (id : Eu 2 → Eu 2) (S.filter fun y => ringPt a y ∈ B) := by
  have hsq : a ^ 2 < 1 := by nlinarith
  have hapex := apexPt_mem_of_isPosBasis ha0 hB hb
  have hBeq := eq_insert_filter hB hapex
  set F := S.filter fun y => ringPt a y ∈ B
  have hnot : apexPt ∉ F.image (ringPt a) := apexPt_not_mem_image ha0.le
  obtain ⟨hcard, -, q, ⟨-, -, -, hqz⟩, hpos⟩ := hb
  have hcF : F.card = 2 + 1 := by
    have := hcard
    rw [hBeq, card_insert_of_notMem hnot, card_image_of_injective _ (ringPt_injective hsq)] at this
    omega
  have hs : √(1 - a ^ 2) ≠ 0 := by rw [Real.sqrt_ne_zero']; linarith
  have hsum := hqz
  rw [hBeq, sum_insert hnot, sum_image fun y _ y' _ h => ringPt_injective hsq h] at hsum
  refine isPosBasis_of_pos_dep hS (filter_subset _ _) hcF (fun y => q (ringPt a y))
    (fun y hy => hpos _ (mem_filter.mp hy).2) ?_
  have hk : ∀ k : Fin 2, ∑ y ∈ F, q (ringPt a y) * y k = 0 := by
    intro k
    have hc := congrArg (fun w : Eu 3 => w k.succ) hsum
    simp only [id, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_smul_apply,
      PiLp.zero_apply] at hc
    fin_cases k
    · simp only [Fin.zero_eta, Fin.succ_zero_eq_one, apexPt_one, mul_zero, ringPt_one,
        zero_add] at hc ⊢
      have : √(1 - a ^ 2) * ∑ y ∈ F, q (ringPt a y) * y 0 = 0 := by
        rw [mul_sum, ← hc]; exact sum_congr rfl fun y _ => by ring
      exact (mul_eq_zero.mp this).resolve_left hs
    · simp only [Fin.mk_one, Fin.succ_one_eq_two, apexPt_two, mul_zero, ringPt_two,
        zero_add] at hc ⊢
      have : √(1 - a ^ 2) * ∑ y ∈ F, q (ringPt a y) * y 1 = 0 := by
        rw [mul_sum, ← hc]; exact sum_congr rfl fun y _ => by ring
      exact (mul_eq_zero.mp this).resolve_left hs
  refine eu2_ext' ?_ ?_
  · rw [sum_smul_apply]; simpa using hk 0
  · rw [sum_smul_apply]; simpa using hk 1

/-- **Pair-covering subsets of a lift** contain the apex and lie over pair-covering subsets of the
base with one point less. -/
theorem pairCovering_ring (ha0 : 0 < a) (ha1 : a < 1) (hS : NoSmall (id : Eu 2 → Eu 2) S)
    {T : Finset (Eu 3)} (hT : T ⊆ liftSet a S) (h2 : 2 ≤ T.card) (hpc : PairCovering T) :
    apexPt ∈ T ∧ (S.filter fun y => ringPt a y ∈ T).card + 1 = T.card ∧
      PairCovering (S.filter fun y => ringPt a y ∈ T) := by
  have hsq : a ^ 2 < 1 := by nlinarith
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < T.card)
  obtain ⟨B, hBT, hB, -, -⟩ := hpc u hu v hv huv
  have hapex : apexPt ∈ T := hBT (apexPt_mem_of_isPosBasis ha0 (hBT.trans hT) hB)
  refine ⟨hapex, ?_, ?_⟩
  · conv_rhs => rw [eq_insert_filter hT hapex]
    rw [card_insert_of_notMem (apexPt_not_mem_image ha0.le),
      card_image_of_injective _ (ringPt_injective hsq)]
  · intro y hy y' hy' hyy'
    have hy1 := mem_filter.mp hy
    have hy1' := mem_filter.mp hy'
    have hne : ringPt a y ≠ ringPt a y' := fun h => hyy' (ringPt_injective hsq h)
    obtain ⟨B, hBT, hB, hyB, hyB'⟩ := hpc _ hy1.2 _ hy1'.2 hne
    refine ⟨S.filter fun z => ringPt a z ∈ B, fun z hz => ?_,
      isPosBasis_ring ha0 ha1 hS (hBT.trans hT) hB, mem_filter.mpr ⟨hy1.1, hyB⟩,
      mem_filter.mpr ⟨hy1'.1, hyB'⟩⟩
    obtain ⟨hzS, hzB⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzS, hBT hzB⟩

/-- **No pair-covering sets in lifts**: if the base has no pair-covering set of `k` points, the
lift has none of `k + 1` points. -/
theorem noPairCov_liftSet (ha0 : 0 < a) (ha1 : a < 1) (hS : NoSmall (id : Eu 2 → Eu 2) S)
    {k : ℕ} (hk : 1 ≤ k) (h : NoPairCov k S) : NoPairCov (k + 1) (liftSet a S) := by
  intro T hT hcard hpc
  obtain ⟨-, hc, hpc'⟩ := pairCovering_ring ha0 ha1 hS hT (by omega) hpc
  exact h _ (filter_subset _ _) (by omega) hpc'

/-! ## The apex is the only point tight to all others -/

/-- If every point of `S` has a non-obtuse partner in `S`, the apex is the only point of the lift
whose inner products with all other points are `-a`. -/
theorem eq_apexPt_of_tight (ha0 : 0 < a) (ha1 : a < 1)
    (hS : ∀ y ∈ S, ∃ y' ∈ S, y' ≠ y ∧ 0 ≤ ⟪y, y'⟫) {v : Eu 3} (hv : v ∈ liftSet a S)
    (ht : ∀ w ∈ liftSet a S, w ≠ v → ⟪v, w⟫ = -a) : v = apexPt := by
  have hsq : a ^ 2 < 1 := by nlinarith
  rcases mem_liftSet.mp hv with rfl | ⟨y, hy, rfl⟩
  · rfl
  · obtain ⟨y', hy', hne, hin⟩ := hS y hy
    have h := ht (ringPt a y') (ringPt_mem_liftSet hy') fun e => hne (ringPt_injective hsq e)
    rw [inner_ringPt hsq.le] at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a ^ 2) hin]

/-! ## The rotation from the lifts of `SphericalRips.lift` to marked lifts -/

/-- The reflection of the plane in the first axis. -/
def conj2 (y : Eu 2) : Eu 2 := !₂[y 0, -y 1]

@[simp] theorem conj2_zero (y : Eu 2) : conj2 y 0 = y 0 := rfl
@[simp] theorem conj2_one (y : Eu 2) : conj2 y 1 = -y 1 := rfl

theorem inner_conj2 (y y' : Eu 2) : ⟪conj2 y, conj2 y'⟫ = ⟪y, y'⟫ := by
  rw [inner_eu2, inner_eu2]; simp

theorem norm_conj2 (y : Eu 2) : ‖conj2 y‖ = ‖y‖ := by
  have h : ‖conj2 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_conj2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem conj2_polyZ (p : ℕ) (k : ℤ) : conj2 (polyZ p k) = polyZ p (-k) := by
  refine eu2_ext' ?_ ?_
  · simp [polyZ, conj2, neg_div, cos_neg]
  · simp [polyZ, conj2, neg_div, sin_neg]

theorem conj2_polyM {p : ℕ} [NeZero p] (b : ZMod p) : conj2 (polyM p b) = polyM p (-b) := by
  obtain ⟨k, rfl⟩ := exists_intCast_eq b
  rw [polyM_intCast, conj2_polyZ, ← polyM_intCast]; push_cast; rfl

/-- The matrix of `(x, y, z) ↦ (-z, x, -y)`. -/
def rRMat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, -1; 1, 0, 0; 0, -1, 0]

theorem rRMat_mem : rRMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rRMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [rRMat, Matrix.det_fin_three]

/-- **The rotation `R`** with `R(-e₂) = e₀`, of determinant one (the ring is reflected). -/
def rR : SOg 3 := ⟨rRMat, rRMat_mem⟩

theorem rot_rR (v : Eu 3) : rot 3 rR v = !₂[-v 2, v 0, -v 1] := by
  rw [rot_apply]
  ext i
  fin_cases i <;> simp [rR, rRMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem rot_rR_lift_none {ι : Type*} (h : ℝ) (y : ι → Eu 2) :
    rot 3 rR (lift h y none) = apexPt := by
  rw [rot_rR, lift_none]
  ext i
  fin_cases i <;> simp [app, apexPt, Fin.snoc]

theorem rot_rR_lift_some {ι : Type*} (h : ℝ) (y : ι → Eu 2) (i : ι) :
    rot 3 rR (lift h y (some i)) = ringPt h (conj2 (y i)) := by
  rw [rot_rR, lift_some]
  ext k
  fin_cases k <;> simp [app, ringPt, Fin.snoc, conj2]

/-! ## The stabilizer of the pole -/

theorem coe_pole : ((ModelHom.pole : ModelHom.S2) : EuclideanSpace ℝ (Fin (1 + 2))) = apexPt := by
  rw [ModelHom.pole, TauCeti.coe_specialOrthogonalSphereMap]
  ext i; fin_cases i <;> rfl

theorem coe_smul_pole (g : SO3) :
    ((g • ModelHom.pole : ModelHom.S2) : EuclideanSpace ℝ (Fin (1 + 2))) =
      rot 3 (soCast g) apexPt := by
  rw [ModelHom.smul_def, ModelHom.coe_rot, coe_pole, rot_apply]
  rfl

/-- A rotation of `SO(3)` fixes the pole `e₀` exactly when it lies in `K`. -/
theorem mem_K_iff (g : SO3) : g ∈ K ↔ rot 3 (soCast g) apexPt = apexPt := by
  rw [MulAction.mem_stabilizer_iff, ← coe_smul_pole, ← coe_pole]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end SphericalRips.MarkRel
