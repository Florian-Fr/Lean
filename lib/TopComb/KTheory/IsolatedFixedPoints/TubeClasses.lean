module

public import TopComb.KTheory.IsolatedFixedPoints.EulerClass
public import TopComb.KTheory.IsolatedFixedPoints.SpinTraces
public import TopComb.KTheory.IsolatedFixedPoints.TubeFamily

/-!
# The class of an equivariant tube

Let `G` be a finite group which acts on `ℂ × ℂᴬ` trivially on the first factor and by a character
`χ` on the second one. We consider an invariant tube `U` in `ℂ × ℂᴬ` with a normal vector `b(u)` and
a grading `Ω(u)` at each point, such that the intersection of the tube with `ℂ × 0` is a finite
union of disjoint disks with the centres `zᵢ`, on which `b(z, 0) = (z - zᵢ, 0)` and `Ω = ωᵢ ⊗ σ₃`
(`TopComb.TubeDatum`). The projections of the tube give a class of `K_G(S² × S^V)` for `V = ℂᴬ`.
Its restriction to `S² × 0` is divisible by the Euler class of `V`, and we obtain
`∑ᵢ tr (D(g) ωᵢ) = (1 - χ(g))ᴬ r(g)` for an element `r` of the representation ring
(`TopComb.TubeDatum.exists_sum_trace_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Matrix Complex
open scoped ComplexConjugate Kronecker Classical

universe u

namespace TopComb

open BurnsideRing PointedGSpace EquivariantThom IdemRep Clifford
open KTheory (Sphere2)

/-- The extension of a function on an open subspace by a constant is continuous, if the function has
the constant value outside a compact set. -/
theorem continuous_extend_of_isCompact {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] {φ : W → X} (hφ : IsOpenEmbedding φ) {f : W → Y}
    (hf : Continuous f) {c : Y} {K : Set W} (hK : IsCompact K) (h : ∀ w ∉ K, f w = c) :
    Continuous (Function.extend φ f fun _ ↦ c) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ Set.range φ
  · obtain ⟨w, rfl⟩ := hx
    refine (hφ.continuousAt_iff (g := Function.extend φ f fun _ ↦ c)).1 ?_
    rw [Function.extend_comp hφ.injective]
    exact hf.continuousAt
  · have h1 : (φ '' K)ᶜ ∈ 𝓝 x := by
      refine (hK.image hφ.continuous).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨w, -, hw⟩
      exact hx ⟨w, hw⟩
    refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [h1] with y hy
    by_cases h2 : y ∈ Set.range φ
    · obtain ⟨w, rfl⟩ := h2
      rw [hφ.injective.extend_apply, h w fun hw ↦ hy ⟨w, hw, rfl⟩]
    · rw [Function.extend_apply' _ _ _ h2]

variable {G : Type u} [Group G]

/-- The action of `G` on `ℂᴬ` by a character. -/
@[reducible] def scalarAction (χ : G →* ℂ) (A : ℕ) :
    DistribMulAction G (EuclideanSpace ℂ (Fin A)) where
  smul g v := χ g • v
  one_smul v := (congrArg (· • v) (map_one χ)).trans (one_smul ℂ v)
  mul_smul g h v := (congrArg (· • v) (map_mul χ g h)).trans (mul_smul _ _ v)
  smul_zero g := smul_zero (χ g)
  smul_add g := smul_add (χ g)

/-- The complex representation `ℂᴬ` on which `G` acts by a character. -/
def scalarRep (χ : G →* ℂ) (A : ℕ) : ComplexRep G :=
  let _ := scalarAction χ A
  { carrier := EuclideanSpace ℂ (Fin A)
    smulCommClass := ⟨fun g z v ↦ smul_comm (χ g) z v⟩ }

/-- The Euler class of `ℂᴬ` has the character `(1 - χ)ᴬ`. -/
theorem character_lambda_scalarRep (χ : G →* ℂ) (A : ℕ) (g : G) :
    repRingCharacter ℂ G (ExteriorCharacters.lambda
      (FDRep.of (Representation.ofDistribMulAction ℂ G (scalarRep χ A)))) g = (1 - χ g) ^ A := by
  rw [ExteriorCharacters.character_lambda]
  have h : LinearMap.det (LinearMap.id - χ g • LinearMap.id :
      EuclideanSpace ℂ (Fin A) →ₗ[ℂ] EuclideanSpace ℂ (Fin A)) = (1 - χ g) ^ A := by
    have h1 : (LinearMap.id - χ g • LinearMap.id :
        EuclideanSpace ℂ (Fin A) →ₗ[ℂ] EuclideanSpace ℂ (Fin A)) = (1 - χ g) • LinearMap.id := by
      rw [sub_smul, one_smul]
    rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin]
  exact h

/-- The vector `(z, v)` of `ℂ × ℂᴬ`. -/
def consVec {A : ℕ} (z : ℂ) (v : EuclideanSpace ℂ (Fin A)) : EuclideanSpace ℂ (Fin (A + 1)) :=
  WithLp.toLp 2 (Fin.cons z v)

theorem continuous_consVec {A : ℕ} :
    Continuous fun p : ℂ × EuclideanSpace ℂ (Fin A) ↦ consVec p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.cases continuous_fst (fun i ↦ ?_) i
  exact (PiLp.continuous_apply 2 _ i).comp continuous_snd

theorem cl_consVec_zero {A : ℕ} (z : ℂ) : cl (consVec z (0 : EuclideanSpace ℂ (Fin A))) =
    ((1 : Matrix (Index A) (Index A) ℂ) ⊗ₖ off z :
      Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ) := by
  refine (pre_succ _).trans ?_
  have h : pre A (Fin.tail (Fin.cons z (0 : EuclideanSpace ℂ (Fin A)) : Fin (A + 1) → ℂ)) = 0 :=
    cl_zero
  exact (congrArg (fun M ↦ M ⊗ₖ sigma + 1 ⊗ₖ off z) h).trans
    ((congrArg (· + _) (zero_kronecker _)).trans (zero_add _))

theorem norm_consVec_zero {A : ℕ} (z : ℂ) :
    ‖consVec z (0 : EuclideanSpace ℂ (Fin A))‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ, consVec]
  simp

/-- The characters `1, χ, …, χ`. -/
def oneCons (χ : G →* ℂ) (A : ℕ) : Fin (A + 1) → G →* ℂ := Fin.cons 1 fun _ ↦ χ

/-- The action on `ℂ × ℂᴬ` by the characters `1, χ, …, χ`. -/
def wtVec (χ : G →* ℂ) {A : ℕ} (g : G) (u : EuclideanSpace ℂ (Fin (A + 1))) :
    EuclideanSpace ℂ (Fin (A + 1)) := WithLp.toLp 2 fun i ↦ oneCons χ A i g * u i

theorem wtVec_consVec (χ : G →* ℂ) {A : ℕ} (g : G) (z : ℂ) (v : EuclideanSpace ℂ (Fin A)) :
    wtVec χ g (consVec z v) = consVec z (χ g • v) := by
  refine PiLp.ext fun i ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact one_mul z
  · rfl

theorem norm_wtVec {χ : G →* ℂ} (hχ : ∀ g, ‖χ g‖ = 1) {A : ℕ} (g : G)
    (u : EuclideanSpace ℂ (Fin (A + 1))) : ‖wtVec χ g u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [wtVec, oneCons, hχ]

/-- The action on the Clifford module of `ℂ × ℂᴬ`. -/
def tubeRep (χ : G →* ℂ) (A : ℕ) : G →* Matrix (Index (A + 1)) (Index (A + 1)) ℂ :=
  spinRep (A + 1) (oneCons χ A)

theorem tubeRep_apply (χ : G →* ℂ) (A : ℕ) (g : G) : tubeRep χ A g =
    kronRep (spinRep A fun _ ↦ χ) (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g := by
  change (spinRep A (fun _ ↦ χ) g ⊗ₖ diagOne 1 : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ) =
    spinRep A (fun _ ↦ χ) g ⊗ₖ 1
  rw [diagOne, ← Matrix.one_fin_two]

theorem tubeRep_mul_cl {χ : G →* ℂ} (hχ : ∀ g, ‖χ g‖ = 1) {A : ℕ} (g : G)
    (u : EuclideanSpace ℂ (Fin (A + 1))) :
    tubeRep χ A g * cl u = cl (wtVec χ g u) * tubeRep χ A g := by
  refine spinRep_mul_cl _ g (fun i ↦ ?_) fun i ↦ rfl
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [oneCons, hχ]

/-- **An equivariant tube** in `ℂ × ℂᴬ` with normal vectors and gradings, whose intersection with
`ℂ × 0` consists of disks around finitely many points. -/
structure TubeDatum (χ : G →* ℂ) (A : ℕ) (F : Type) where
  /-- The tube. -/
  U : Set (EuclideanSpace ℂ (Fin (A + 1)))
  /-- The normal vector. -/
  b : EuclideanSpace ℂ (Fin (A + 1)) → EuclideanSpace ℂ (Fin (A + 1))
  /-- The grading. -/
  Ω : EuclideanSpace ℂ (Fin (A + 1)) → Matrix (Index (A + 1)) (Index (A + 1)) ℂ
  /-- The radius of the tube. -/
  δ : ℝ
  /-- The radius of a smaller tube. -/
  δ' : ℝ
  /-- The points of the plane. -/
  z : F → ℂ
  /-- The gradings at the points of the plane. -/
  ω : F → Matrix (Index A) (Index A) ℂ
  norm_char : ∀ g, ‖χ g‖ = 1
  isOpen : IsOpen U
  continuousOn_b : ContinuousOn b U
  continuousOn_Ω : ContinuousOn Ω U
  pos : 0 < δ'
  lt : δ' < δ
  isCompact : IsCompact {u | u ∈ U ∧ ‖b u‖ ≤ δ'}
  smul_mem : ∀ g, ∀ u ∈ U, wtVec χ g u ∈ U
  b_smul : ∀ g, ∀ u ∈ U, b (wtVec χ g u) = wtVec χ g (b u)
  Ω_smul : ∀ g, ∀ u ∈ U, tubeRep χ A g * Ω u = Ω (wtVec χ g u) * tubeRep χ A g
  Ω_mul_self : ∀ u ∈ U, Ω u * Ω u = 1
  Ω_mul_cl : ∀ u ∈ U, Ω u * cl (b u) = -(cl (b u) * Ω u)
  injective : Function.Injective z
  ball : ∀ i w, ‖w - z i‖ < δ → consVec w 0 ∈ U ∧ b (consVec w 0) = consVec (w - z i) 0 ∧
    Ω (consVec w 0) = (ω i ⊗ₖ sigma : Matrix (Index A × Fin 2) (Index A × Fin 2) ℂ)
  exists_ball : ∀ w, consVec w 0 ∈ U → ∃ i, ‖w - z i‖ < δ
  ω_mul_self : ∀ i, ω i * ω i = 1
  ω_smul : ∀ i g, spinRep A (fun _ ↦ χ) g * ω i = ω i * spinRep A (fun _ ↦ χ) g

namespace TubeDatum

variable {χ : G →* ℂ} {A : ℕ} {F : Type} (T : TubeDatum χ A F)

/-- The projections of the tube, as a function on `ℂ × ℂᴬ`. -/
def fam (u : EuclideanSpace ℂ (Fin (A + 1))) :
    Matrix (Index (A + 1) × Fin 2) (Index (A + 1) × Fin 2) ℂ :=
  if u ∈ T.U then tubeAt T.δ' ‖T.b u‖ (cl (T.b u)) (T.Ω u) else 1 ⊗ₖ Matrix.single 0 0 1

theorem fam_of_notMem {u : EuclideanSpace ℂ (Fin (A + 1))}
    (h : u ∉ {u | u ∈ T.U ∧ ‖T.b u‖ ≤ T.δ'}) : T.fam u = 1 ⊗ₖ Matrix.single 0 0 1 := by
  rw [fam]
  split_ifs with h1
  · exact tubeAt_of_le (not_le.1 fun h2 ↦ h ⟨h1, h2⟩).le _ _
  · rfl

theorem continuous_fam : Continuous T.fam := by
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  by_cases hu : u ∈ T.U
  · have h1 := (continuousOn_tubeAt T.pos T.continuousOn_b.norm
      (continuous_cl.comp_continuousOn T.continuousOn_b) T.continuousOn_Ω).continuousAt
        (T.isOpen.mem_nhds hu)
    refine h1.congr ?_
    filter_upwards [T.isOpen.mem_nhds hu] with v hv
    exact (ite_eq_left hv).symm
  · refine (continuousAt_const (y := 1 ⊗ₖ Matrix.single 0 0 1)).congr ?_
    filter_upwards [T.isCompact.isClosed.isOpen_compl.mem_nhds fun h ↦ hu h.1] with v hv
    exact (T.fam_of_notMem hv).symm

theorem fam_mul_self (u : EuclideanSpace ℂ (Fin (A + 1))) : T.fam u * T.fam u = T.fam u := by
  rw [fam]
  split_ifs with h
  · exact tubeAt_mul_self T.pos (cl_mul_self _) (T.Ω_mul_self u h) (T.Ω_mul_cl u h)
  · rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.single_mul_single_same, mul_one]

theorem wtVec_wtVec (g h : G) (u : EuclideanSpace ℂ (Fin (A + 1))) :
    wtVec χ g (wtVec χ h u) = wtVec χ (g * h) u := by
  refine PiLp.ext fun i ↦ ?_
  change _ * (_ * _) = _ * _
  rw [← mul_assoc, ← map_mul]

theorem wtVec_one (u : EuclideanSpace ℂ (Fin (A + 1))) : wtVec χ 1 u = u := by
  refine PiLp.ext fun i ↦ ?_
  change _ * _ = _
  rw [map_one, one_mul]

theorem smul_mem_iff (g : G) (u : EuclideanSpace ℂ (Fin (A + 1))) :
    wtVec χ g u ∈ T.U ↔ u ∈ T.U := by
  refine ⟨fun h ↦ ?_, T.smul_mem g u⟩
  have h1 := T.smul_mem g⁻¹ _ h
  rwa [wtVec_wtVec, inv_mul_cancel, wtVec_one] at h1

theorem fam_smul (g : G) (u : EuclideanSpace ℂ (Fin (A + 1))) :
    kronRep (tubeRep χ A) (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g * T.fam u =
      T.fam (wtVec χ g u) * kronRep (tubeRep χ A) (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g := by
  change (tubeRep χ A g ⊗ₖ 1) * _ = _ * (tubeRep χ A g ⊗ₖ 1)
  rw [fam, fam]
  by_cases h : u ∈ T.U
  · rw [ite_eq_left h, ite_eq_left (T.smul_mem g u h), T.b_smul g u h, norm_wtVec T.norm_char]
    exact conj_tubeIdem (tubeRep_mul_cl T.norm_char g _) (T.Ω_smul g u h) _ _
  · rw [ite_eq_right h, ite_eq_right fun h1 ↦ h ((T.smul_mem_iff g u).1 h1), ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

/-! ### The class on the product of the spheres -/

variable (χ A) in
/-- The identity of `ℂᴬ`. -/
def toRep (v : EuclideanSpace ℂ (Fin A)) : (scalarRep χ A).carrier := v

variable (χ A) in
/-- The open subspace `ℂ × ℂᴬ` of `S² × S^V`. -/
def chart (p : ℂ × EuclideanSpace ℂ (Fin A)) :
    SphereProd G (OnePt G) × OnePoint (scalarRep χ A) :=
  ((PUnit.unit, planeChart p.1), (toRep χ A p.2 : OnePoint (scalarRep χ A)))

variable (χ A) in
theorem isOpenEmbedding_chart : IsOpenEmbedding (chart χ A) := by
  have h1 : IsOpenEmbedding fun z : ℂ ↦ ((PUnit.unit, planeChart z) : SphereProd G (OnePt G)) :=
    (Homeomorph.punitProd Sphere2).symm.isOpenEmbedding.comp isOpenEmbedding_planeChart
  have h2 : IsOpenEmbedding fun v : EuclideanSpace ℂ (Fin A) ↦
      (toRep χ A v : OnePoint (scalarRep χ A)) :=
    OnePoint.isOpenEmbedding_coe (X := (scalarRep χ A).carrier)
  exact h1.prodMap h2

variable (χ A) in
/-- The representation in which the projections of the tube are equivariant. -/
def doubleRep : G →* Matrix ((Index A × Fin 2) × Fin 2) ((Index A × Fin 2) × Fin 2) ℂ :=
  kronRep (kronRep (spinRep A fun _ ↦ χ) (1 : G →* Matrix (Fin 2) (Fin 2) ℂ))
    (1 : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- The family of projections on `S² × S^V`. -/
def extFam : SphereProd G (OnePt G) × OnePoint (scalarRep χ A) →
    Matrix ((Index A × Fin 2) × Fin 2) ((Index A × Fin 2) × Fin 2) ℂ :=
  Function.extend (chart χ A) (fun p ↦ T.fam (consVec p.1 p.2))
    fun _ ↦ 1 ⊗ₖ Matrix.single 0 0 1

theorem extFam_chart (p : ℂ × EuclideanSpace ℂ (Fin A)) :
    T.extFam (chart χ A p) = T.fam (consVec p.1 p.2) :=
  (isOpenEmbedding_chart χ A).injective.extend_apply _ _ p

theorem extFam_of_notMem {x : SphereProd G (OnePt G) × OnePoint (scalarRep χ A)}
    (h : x ∉ Set.range (chart χ A)) : T.extFam x = 1 ⊗ₖ Matrix.single 0 0 1 :=
  Function.extend_apply' _ _ _ h

/-- The coordinates of a vector of `ℂ × ℂᴬ`. -/
def unconsVec (u : EuclideanSpace ℂ (Fin (A + 1))) : ℂ × EuclideanSpace ℂ (Fin A) :=
  (u 0, WithLp.toLp 2 fun i ↦ u i.succ)

theorem continuous_extFam : Continuous T.extFam := by
  have h1 : Continuous (unconsVec (A := A)) :=
    (PiLp.continuous_apply 2 _ 0).prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.succ))
  refine continuous_extend_of_isCompact (isOpenEmbedding_chart χ A)
    (T.continuous_fam.comp continuous_consVec) (T.isCompact.image h1) fun p hp ↦ ?_
  exact T.fam_of_notMem fun h ↦ hp ⟨_, h, rfl⟩

theorem smul_chart (g : G) (p : ℂ × EuclideanSpace ℂ (Fin A)) :
    g • chart χ A p = chart χ A (p.1, χ g • p.2) := rfl

variable (χ A) in
/-- The constant family of projections on the first summand of the double. -/
def base (X : Type*) [TopologicalSpace X] [MulAction G X] : IdemRep (doubleRep χ A) X :=
  (one (kronRep (spinRep A fun _ ↦ χ) (1 : G →* Matrix (Fin 2) (Fin 2) ℂ)) X).kron (corner 0)

theorem base_apply (X : Type*) [TopologicalSpace X] [MulAction G X] (x : X) :
    base χ A X x = 1 ⊗ₖ Matrix.single 0 0 1 := rfl

/-- The family of projections on `S² × S^V` as an equivariant family of idempotents. -/
def extIdem : IdemRep (doubleRep χ A) (SphereProd G (OnePt G) × OnePoint (scalarRep χ A)) where
  toFun := T.extFam
  continuous_toFun := T.continuous_extFam
  mul_self x := by
    by_cases h : x ∈ Set.range (chart χ A)
    · obtain ⟨p, rfl⟩ := h
      rw [extFam_chart]
      exact T.fam_mul_self _
    · rw [T.extFam_of_notMem h]
      exact (base χ A _).mul_self x
  equivariant g x := by
    by_cases h : x ∈ Set.range (chart χ A)
    · obtain ⟨p, rfl⟩ := h
      rw [smul_chart, extFam_chart, extFam_chart, ← wtVec_consVec]
      have h1 : doubleRep χ A g = (tubeRep χ A g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) :) := by
        rw [tubeRep_apply]
        rfl
      rw [h1]
      exact T.fam_smul g _
    · have h1 : g • x ∉ Set.range (chart χ A) := by
        rintro ⟨p, hp⟩
        refine h ⟨(p.1, χ g⁻¹ • p.2), ?_⟩
        rw [← smul_chart, hp, inv_smul_smul]
      rw [T.extFam_of_notMem h, T.extFam_of_notMem h1]
      exact (base χ A _).equivariant g x

/-! ### The restriction to `S² × 0` -/

/-- A function which separates the disk around `zᵢ` from the other disks. -/
def bump (i : F) (w : ℂ) : ℝ :=
  Real.pi / 2 * min 1 (max 0 ((T.δ - ‖w - T.z i‖) / (T.δ - T.δ')))

theorem bump_eq (i : F) {w : ℂ} (h : ‖w - T.z i‖ < T.δ') : T.bump i w = Real.pi / 2 := by
  have h1 : 1 ≤ (T.δ - ‖w - T.z i‖) / (T.δ - T.δ') := by
    rw [one_le_div (sub_pos.2 T.lt)]
    linarith
  rw [bump, max_eq_right (zero_le_one.trans h1), min_eq_left h1, mul_one]

theorem bump_eq_zero (i : F) {w : ℂ} (h : T.δ ≤ ‖w - T.z i‖) : T.bump i w = 0 := by
  have h1 : (T.δ - ‖w - T.z i‖) / (T.δ - T.δ') ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 T.lt).le
  rw [bump, max_eq_left h1, min_eq_right zero_le_one, mul_zero]

/-- The function `bump` on the 2-sphere. -/
def sphereBump (i : F) (p : SphereProd G (OnePt G)) : ℝ :=
  Function.extend planeChart (T.bump i) (fun _ ↦ 0) p.2

theorem continuous_sphereBump (i : F) : Continuous (T.sphereBump i) := by
  have h : Continuous (T.bump i) := by
    unfold bump
    fun_prop
  refine (continuous_extend_of_isCompact isOpenEmbedding_planeChart h
    (isCompact_closedBall (T.z i) T.δ) fun w hw ↦ ?_).comp continuous_snd
  refine T.bump_eq_zero i ?_
  rw [mem_closedBall_iff_norm, not_le] at hw
  exact hw.le

theorem sphereBump_apply (i : F) {p : SphereProd G (OnePt G)} (hp : p.2 ≠ northPole) :
    T.sphereBump i p = T.bump i (planeOfSphere p.2) := by
  conv_lhs => rw [sphereBump, ← planeChart_planeOfSphere hp]
  exact isOpenEmbedding_planeChart.injective.extend_apply _ _ _

/-- Different disks are disjoint. -/
theorem eq_of_mem_ball {i j : F} {w : ℂ} (hi : ‖w - T.z i‖ < T.δ) (hj : ‖w - T.z j‖ < T.δ) :
    i = j := by
  have h1 := (T.ball i w hi).2.1.symm.trans (T.ball j w hj).2.1
  have h2 : w - T.z i = w - T.z j := congrArg (fun u ↦ u 0) h1
  exact T.injective (sub_right_injective h2)

/-- The family of the disk around `zᵢ`, with its class. -/
theorem exists_disk (i : F) :
    ∃ (e : IdemRep (doubleRep χ A) (SphereProd G (OnePt G))) (r : repRing ℂ G),
      (∀ p, p.2 ≠ northPole → e p = tubeAt T.δ' ‖planeOfSphere p.2 - T.z i‖
        ((1 : Matrix (Index A) (Index A) ℂ) ⊗ₖ off (planeOfSphere p.2 - T.z i))
          (T.ω i ⊗ₖ sigma)) ∧
      (∀ p, p.2 = northPole → e p = base χ A (SphereProd G (OnePt G)) p) ∧
      (∀ g, repRingCharacter ℂ G r g = (spinRep A (fun _ ↦ χ) g * T.ω i).trace) ∧
      e.toK = (one (kronRep (spinRep A fun _ ↦ χ) (1 : G →* Matrix (Fin 2) (Fin 2) ℂ))
        (SphereProd G (OnePt G))).toK + productBundleK G _ r * bottClass G (OnePt G) :=
  exists_localTube (X := OnePt G) (T.ω_mul_self i) (T.ω_smul i) (T.z i) T.pos

omit T in
theorem pull_toK_sub {κ : Type} [Fintype κ] [DecidableEq κ] {D : G →* Matrix κ κ ℂ}
    {X Z : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Z] [MulAction G Z]
    (e e' : IdemRep D X) (f : Z →[G] X) (hf : Continuous f) :
    pullContinuousK f hf (e.toK - e'.toK) = (e.pull f hf).toK - (e'.pull f hf).toK := by
  rw [map_sub, pull_toK, pull_toK]

/-- **The traces of the gradings at the points of the plane.** The sum of the traces of `D(g) ωᵢ` is
divisible by the character of the Euler class. -/
theorem exists_sum_trace_eq [Finite G] [Fintype F] : ∃ r : repRing ℂ G, ∀ g,
    ∑ i, (spinRep A (fun _ ↦ χ) g * T.ω i).trace =
      (1 - χ g) ^ A * repRingCharacter ℂ G r g := by
  let S := SphereProd G (OnePt G)
  let u : ContinuousK G (S × OnePoint (scalarRep χ A)) := T.extIdem.toK - (base χ A _).toK
  have h1 : pullContinuousK (inftyIncl (scalarRep χ A) S)
      (continuous_inftyIncl (scalarRep χ A) S) u = 0 := by
    refine (pull_toK_sub _ _ _ _).trans (sub_eq_zero.2 (congrArg toK (ext fun x ↦ ?_)))
    refine T.extFam_of_notMem ?_
    rintro ⟨p, hp⟩
    exact OnePoint.coe_ne_infty _ (congrArg Prod.snd hp)
  have h2 : pullContinuousK (prodMap (OnePoint (scalarRep χ A)) (baseMap (pointedSphere G)))
      (continuous_prodMap (baseMap (pointedSphere G)) continuous_const) u = 0 := by
    refine (pull_toK_sub _ _ _ _).trans (sub_eq_zero.2 (congrArg toK (ext fun x ↦ ?_)))
    refine T.extFam_of_notMem ?_
    rintro ⟨p, hp⟩
    exact planeChart_ne p.1 (congrArg (fun q ↦ q.1.2) hp)
  obtain ⟨r, hr⟩ := exists_pull_sphereZeroIncl_eq (scalarRep χ A) u h1 h2
  choose e s he he' hs hk using fun i ↦ T.exists_disk i
  let H := T.extIdem.pull (sphereZeroIncl (scalarRep χ A)) (continuous_id.prodMk continuous_const)
  have hne (i p) (h : e i p ≠ base χ A S p) :
      p.2 ≠ northPole ∧ ‖planeOfSphere p.2 - T.z i‖ < T.δ' := by
    have hp : p.2 ≠ northPole := fun hp ↦ h (he' i p hp)
    refine ⟨hp, lt_of_not_ge fun h3 ↦ h ?_⟩
    rw [he i p hp, tubeAt_of_le h3]
    rfl
  have h3 : H.toK - (base χ A S).toK = ∑ i, ((e i).toK - (base χ A S).toK) := by
    refine toK_sub_const_eq_sum (θ := T.sphereBump) T.continuous_sphereBump (fun i g x ↦ rfl)
      (fun i p h ↦ ?_) (fun i j p hij h ↦ ?_) _ H fun p ↦ ?_
    · obtain ⟨hp, h4⟩ := hne i p h
      rw [sphereBump_apply _ _ hp, T.bump_eq i h4]
    · obtain ⟨hp, h4⟩ := hne j p h
      rw [sphereBump_apply _ _ hp]
      exact T.bump_eq_zero i (not_lt.1 fun h5 ↦ hij (T.eq_of_mem_ball h5 (h4.trans T.lt)))
    · by_cases hp : p.2 = northPole
      · rw [Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.2 (he' i p hp), add_zero]
        refine T.extFam_of_notMem ?_
        rintro ⟨q, hq⟩
        exact planeChart_ne q.1 ((congrArg (fun q ↦ q.1.2) hq).trans hp)
      · have h4 : H p = T.fam (consVec (planeOfSphere p.2) 0) := by
          refine Eq.trans ?_ (T.extFam_chart (planeOfSphere p.2, 0))
          refine congrArg T.extFam (Prod.ext (Prod.ext rfl ?_) rfl)
          exact (planeChart_planeOfSphere hp).symm
        by_cases h5 : consVec (planeOfSphere p.2) 0 ∈ T.U
        · obtain ⟨i, hi⟩ := T.exists_ball _ h5
          obtain ⟨-, h6, h7⟩ := T.ball i _ hi
          rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun h ↦ absurd (Finset.mem_univ i) h,
            add_sub_cancel, h4, fam, ite_eq_left h5, h6, h7, he i p hp, norm_consVec_zero,
            cl_consVec_zero]
          · rfl
          · refine sub_eq_zero.2 (not_not.1 fun h8 ↦ hj ?_)
            exact T.eq_of_mem_ball ((hne j p h8).2.trans T.lt) hi
        · rw [Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.2 (not_not.1 fun h8 ↦
            h5 (T.ball i _ ((hne i p h8).2.trans T.lt)).1), add_zero, h4, fam, ite_eq_right h5]
          rfl
  have h4 : (base χ A S).toK = (one (kronRep (spinRep A fun _ ↦ χ)
      (1 : G →* Matrix (Fin 2) (Fin 2) ℂ)) S).toK := toK_kron_corner _ 0
  have h5 : pullContinuousK (sphereZeroIncl (scalarRep χ A))
      (continuous_id.prodMk continuous_const) u = H.toK - (base χ A S).toK :=
    pull_toK_sub _ _ _ _
  rw [h5, h3] at hr
  have h6 : ∑ i, s i = ExteriorCharacters.lambda
      (FDRep.of (Representation.ofDistribMulAction ℂ G (scalarRep χ A))) * r := by
    have h7 (a : repRing ℂ G) : bottProd G (OnePt G) (productBundleK G _ a) =
        productBundleK G S a * bottClass G (OnePt G) :=
      (bottProd_apply _).trans (congrArg (· * _) (pullContinuousK_productBundleK _ _ a))
    refine productBundleK_injective_of_fixed (X := OnePt G) PUnit.unit (fun _ ↦ rfl)
      (bottProd_injective ?_)
    rw [h7, h7, ← hr, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hk i, h4, add_sub_cancel_left]
  refine ⟨r, fun g ↦ ?_⟩
  have h7 := congrArg (fun a ↦ repRingCharacter ℂ G a g) h6
  simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, character_lambda_scalarRep] at h7
  rw [← h7]
  exact Finset.sum_congr rfl fun i _ ↦ (hs i g).symm

end TubeDatum

end TopComb
