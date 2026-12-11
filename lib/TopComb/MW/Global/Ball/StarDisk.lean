module

public import TopComb.MW.Global.Ball.Face
public import TopComb.RegNbhd.Ball
public import TopComb.RegNbhd.StarBody

@[expose] public section

/-!
# Disks in a face (Ball package)

`TopComb.MW.IsFaceDisk σ D D°`: `D` is a PL `dim σ`-ball in the open face `σ`, with relative interior
`D°`, given by an injective PL parametrization of the sup-norm cube `[-1, 1]^{dim σ}` (the cube
model of the globalization) carrying the open cube onto `D°`, hence the boundary sphere onto
`D \ D°`.

* `TopComb.MW.isFaceDisk_star`: a star body `{x ∈ face σ | γ (x − p) ≤ 1}` about a point `p` of the
  open face (`γ` a homogeneous PL gauge, positive off `0`) is a face disk, if it lies in the open
  face. It is read through the chart of the face (`TopComb.MW.faceChart`) and
  `RegNbhd.isPLBall_gauge`.
* `TopComb.MW.IsFaceDisk.image`: face disks are carried to face disks by maps PL and injective on the
  closed face.
-/

noncomputable section

open Set Finset Metric TopComb TopComb.RegNbhd

namespace TopComb.MW

variable {N : ℕ}

/-- `D` is a PL disk in the open face `σ`, with relative interior `D°`: the image of the sup-norm
cube `[-1, 1]^{dim σ}` under a map PL and injective on it, carrying the open cube onto `D°`. -/
def IsFaceDisk (σ : Finset (Fin (N + 1))) (D D' : Set (Fin (N + 1) → ℝ)) : Prop :=
  D ⊆ openFace σ ∧ ∃ g : (Fin (#σ - 1) → ℝ) → Fin (N + 1) → ℝ,
    TauCeti.IsPiecewiseAffineOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
    g '' closedBall 0 1 = D ∧ g '' ball 0 1 = D'

/-- The cube `[-1, 1]^m` is carried onto `[0, 1]^m` by `x ↦ x/2 + 1/2`. -/
theorem image_closedBall_scaleShift (m : ℕ) :
    scaleShift (1 / 2 : ℝ) (by norm_num) (fun _ : Fin m => (1 / 2 : ℝ)) '' closedBall 0 1 =
      unitCube m := by
  ext y
  simp only [mem_image, mem_closedBall_zero_iff, scaleShift_apply, unitCube, Set.mem_Icc,
    Pi.le_def, Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one] at hx
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have := abs_le.1 ((Real.norm_eq_abs _).symm ▸ hx i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [this.1, this.2]
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => 2 * y i - 1, ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      have := h0 i
      have := h1 i
      constructor <;> linarith
    · funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

variable {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) {p : Fin (N + 1) → ℝ}

include hσ in
/-- A star body about a point of the open face, whose part in the closed face lies in the open
face, lies entirely in the closed face (rays leave the face through its boundary). -/
theorem mem_face_of_star (hp : p ∈ openFace σ) {γ : (Fin (N + 1) → ℝ) → ℝ}
    (hhom : ∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x)
    (hS : {x | x ∈ face σ ∧ γ (x - p) ≤ 1} ⊆ openFace σ) {x : Fin (N + 1) → ℝ} (hx : InAff σ x)
    (hγ : γ (x - p) ≤ 1) : x ∈ face σ := by
  have hpA := inAff_of_mem_face (openFace_subset_face σ hp)
  rw [mem_face_iff_faceGauge hσ hp hx]
  by_contra hm
  push Not at hm
  set m := faceGauge σ hσ p (x - p)
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  set y := p + m⁻¹ • (x - p)
  have hyA : InAff σ y := hpA.add_smul_sub hx _
  have hyp : y - p = m⁻¹ • (x - p) := by simp [y]
  have hgy : faceGauge σ hσ p (y - p) = 1 := by
    rw [hyp, faceGauge_smul hσ (inv_nonneg.2 hm0.le), inv_mul_cancel₀ hm0.ne']
  have hyface : y ∈ face σ := (mem_face_iff_faceGauge hσ hp hyA).2 hgy.le
  have hγy : γ (y - p) ≤ 1 := by
    rw [hyp, hhom _ _ (inv_nonneg.2 hm0.le)]
    calc m⁻¹ * γ (x - p) ≤ m⁻¹ * 1 := by
          exact mul_le_mul_of_nonneg_left hγ (inv_nonneg.2 hm0.le)
      _ ≤ 1 := by rw [mul_one]; exact inv_le_one_of_one_le₀ hm.le
  have := (mem_openFace_iff_faceGauge hσ hp hyA).1 (hS ⟨hyface, hγy⟩)
  rw [hgy] at this
  exact lt_irrefl _ this

include hσ in
/-- **Star bodies in a face are face disks.** -/
theorem isFaceDisk_star (hp : p ∈ openFace σ) {γ : (Fin (N + 1) → ℝ) → ℝ}
    (hγ : TauCeti.IsPiecewiseAffineOn γ univ) (hhom : ∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x)
    (hpos : ∀ x, x ≠ 0 → 0 < γ x) (hS : {x | x ∈ face σ ∧ γ (x - p) ≤ 1} ⊆ openFace σ) :
    IsFaceDisk σ {x | x ∈ face σ ∧ γ (x - p) ≤ 1} {x | x ∈ face σ ∧ γ (x - p) < 1} := by
  refine ⟨hS, ?_⟩
  set n := #σ - 1
  have hσn : #σ = n + 1 := by have := hσ.card_pos; omega
  have hpA := inAff_of_mem_face (openFace_subset_face σ hp)
  set yp : Fin n → ℝ := fun j => p (faceVert σ hσn j.succ)
  have hφp : (faceChart σ hσn) yp = p := faceChart_coords hσn hpA
  have hφsub : ∀ z, (faceChart σ hσn) (yp + z) - p = (faceChartLin σ hσn) z := fun z => by
    have h := (faceChart σ hσn).map_vadd yp z
    rw [vadd_eq_add, vadd_eq_add, faceChart_linear hσn] at h
    rw [← hφp, add_comm yp z, h, add_sub_cancel_right]
  -- the gauge read in the chart
  set γ' : (Fin n → ℝ) → ℝ := fun z => γ ((faceChartLin σ hσn) z)
  have hγ' : TauCeti.IsPiecewiseAffineOn γ' univ :=
    hγ.comp (isPiecewiseAffineOn_affineMap (faceChartLin σ hσn).toAffineMap univ) (mapsTo_univ _ _)
  have hhom' : ∀ (t : ℝ) z, 0 ≤ t → γ' (t • z) = t * γ' z := fun t z ht => by
    simp only [γ', map_smul, hhom _ _ ht]
  have hpos' : ∀ z, z ≠ 0 → 0 < γ' z := fun z hz =>
    hpos _ fun h => hz (faceChartLin_injective hσn (by rw [h, map_zero]))
  obtain ⟨⟨φb, hφb, hinj, him, hint⟩, hint'⟩ := isPLBall_gauge hγ' hhom' hpos'
  -- the parametrization
  set A := scaleShift (1 / 2 : ℝ) (by norm_num) (fun _ : Fin n => (1 / 2 : ℝ))
  set g : (Fin n → ℝ) → Fin (N + 1) → ℝ := fun z => (faceChart σ hσn) (yp + φb (A z))
  have hA : A '' closedBall 0 1 = unitCube n := image_closedBall_scaleShift n
  have hAint : A '' ball 0 1 = interior (unitCube n) := by
    rw [← hA, ← interior_closedBall (0 : Fin n → ℝ) one_ne_zero]
    exact A.toHomeomorph.image_interior _
  have hAmaps : MapsTo A (closedBall 0 1) (unitCube n) := fun z hz => hA ▸ mem_image_of_mem A hz
  -- the image of a sublevel set of `γ'`
  have hset : ∀ (P : ℝ → Prop), (∀ c, P c → c ≤ 1) →
      (fun z => (faceChart σ hσn) (yp + z)) '' {z | P (γ' z)} = {x | x ∈ face σ ∧ P (γ (x - p))} := by
    intro P hP
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hx : InAff σ ((faceChart σ hσn) (yp + z)) := inAff_faceChart hσn _
      have hγx : γ ((faceChart σ hσn) (yp + z) - p) = γ' z := by rw [hφsub]
      refine ⟨mem_face_of_star hσ hp hhom hS hx (hγx ▸ hP _ hz), hγx ▸ hz⟩
    · rintro ⟨hxf, hx⟩
      have hxA := inAff_of_mem_face hxf
      set c : Fin n → ℝ := fun j => x (faceVert σ hσn j.succ)
      have hc : (faceChart σ hσn) c = x := faceChart_coords hσn hxA
      refine ⟨c - yp, ?_, by simp only [add_sub_cancel, hc]⟩
      have : γ' (c - yp) = γ (x - p) := by
        simp only [γ']
        rw [← hφsub, add_sub_cancel, hc]
      simp only [mem_ofPred_eq, this]
      exact hx
  have hset_le := hset (· ≤ 1) fun _ h => h
  have hset_lt := hset (· < 1) fun _ h => h.le
  have hγ'set : {z | γ' z ≤ 1} = φb '' unitCube n := him.symm
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · -- PL
    have h1 : TauCeti.IsPiecewiseAffineOn (fun z => (faceChart σ hσn) (yp + z)) univ :=
      isPiecewiseAffineOn_affineMap ((faceChart σ hσn).comp (AffineMap.const ℝ (Fin n → ℝ) yp +
        AffineMap.id ℝ (Fin n → ℝ))) univ |>.congr fun z _ => by simp [add_comm]
    have h2 := h1.comp hφb (mapsTo_univ _ _)
    exact h2.comp (isPiecewiseAffineOn_affineMap A.toContinuousAffineMap.toAffineMap _) hAmaps
  · -- injective
    intro z hz z' hz' h
    have h1 : yp + φb (A z) = yp + φb (A z') := faceChart_injective hσn h
    exact A.injective (hinj (hAmaps hz) (hAmaps hz') (add_left_cancel h1))
  · -- the closed cube
    have : g '' closedBall 0 1 = (fun z => (faceChart σ hσn) (yp + z)) '' (φb '' unitCube n) := by
      rw [← hA, image_image, image_image]
    rw [this, ← hγ'set]
    exact hset_le
  · -- the open cube
    have : g '' ball 0 1 = (fun z => (faceChart σ hσn) (yp + z)) '' (φb '' interior (unitCube n)) := by
      rw [← hAint, image_image, image_image]
    rw [this, hint, hint']
    exact hset_lt

/-- **Transport of face disks** by a map PL and injective on the closed face. -/
theorem IsFaceDisk.image {D D' E E' : Set (Fin (N + 1) → ℝ)} (hD : IsFaceDisk σ D D')
    (hDf : D ⊆ face σ) {Ψ : (Fin (N + 1) → ℝ) → Fin (N + 1) → ℝ}
    (hΨ : TauCeti.IsPiecewiseAffineOn Ψ (face σ)) (hinj : InjOn Ψ (face σ))
    (hE : Ψ '' D = E) (hE' : Ψ '' D' = E') (hEo : E ⊆ openFace σ) : IsFaceDisk σ E E' := by
  obtain ⟨-, g, hg, hginj, hgim, hgint⟩ := hD
  have hmaps : MapsTo g (closedBall 0 1) (face σ) := fun z hz =>
    hDf (hgim ▸ mem_image_of_mem g hz)
  refine ⟨hEo, Ψ ∘ g, hΨ.comp hg hmaps, hinj.comp hginj hmaps, ?_, ?_⟩
  · rw [image_comp, hgim, hE]
  · rw [image_comp, hgint, hE']

end TopComb.MW
