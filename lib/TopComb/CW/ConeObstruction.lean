module

public import TopComb.CW.ConeChains
public import TopComb.Obstruction.LocalIndex
public import TopComb.TopObstruction.Primary

@[expose] public section

/-!
# The obstruction cochain of a map on a complex of cones

Let `C` be a cone partition of `E`, `T = {ν = 1}` its radial sphere (`ConeCell.IsRadial`), and
`f : E → V` a map to a real vector space `V` of dimension `m` with a fixed basis `bV`. For a cell
`c` of level `m` (a member of dimension `m + 1`) with an orientation `o` of `span c`, the value of
the **obstruction cochain** of `f` on `(c, o)` is the Brouwer degree at `0` of the map
`x ↦ (ν x − 1, f (x / ν x))` on the open cone `c`, in coordinates of a basis of `span c` with the
orientation `o` (`obsVal`). Its zeros are the zeros of `f` on the open cell `c ∩ T`; the radial
coordinate comes first, as in the orientation of the cells (`TopComb.CW.ConeChains`).

* `obsVal` does not depend on the basis with orientation `o` (`obsValF_eq_of_orientation_eq`),
  changes sign with `o` (`obsVal_neg`), and vanishes if `f` has no zeros on the open cell
  (`obsVal_eq_zero`).
* With finitely many zeros it is the sum of the local indices at the zeros
  (`obsValF_eq_sum_localIndex`), and it is odd if these are `±1` and odd in number
  (`odd_obsValF`).
* If a group acts linearly on `E` and `V` (through `ρ` and `τ`), preserving `ν`, and `f` is
  equivariant, then `obsVal` is equivariant with coefficients twisted by `g ↦ sign det τ(g)`
  (`obsVal_map`). The cochain `obsCochain` on `C_m(X, A)` is then `χ`-twisted
  (`isTwisted_obsCochain`).

This is the obstruction cocycle of Section 2.6 of arXiv:1509.02959, evaluated by the degree of
the map on the cells (the paper's formula `𝔬(e) = ∑ deg(ν ∘ β|S_i)`).
-/

noncomputable section

open Set Module Submodule TauCeti

namespace TopComb.CW.ConeChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

/-! ### Degrees under linear changes of coordinates -/

/-- `deg(F ∘ A, A⁻¹ Ω, 0) = sign det A · deg(F, Ω, 0)` for a linear automorphism `A`. -/
theorem brouwerDegree_comp_linearEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : X ≃L[ℝ] X) (F : X → X) (Ω : Set X) :
    brouwerDegree (F ∘ A) (A ⁻¹' Ω) 0 =
      SignType.sign (A : X →L[ℝ] X).det * brouwerDegree F Ω 0 := by
  have h := brouwerDegree_conj_continuousLinearEquiv A (F ∘ A) (A ⁻¹' Ω) 0
  rw [map_zero, Set.image_preimage_eq _ A.surjective] at h
  rw [← h, ← brouwerDegree_linear_comp]
  refine brouwerDegree_congr_on fun x _ => ?_
  simp

/-! ### The map on a cone in coordinates -/

/-- The point `∑ uᵢ vᵢ` of a frame `v`. -/
def frameMap (v : Fin (m + 1) → E) (u : Fin (m + 1) → ℝ) : E := ∑ i, u i • v i

/-- The map `x ↦ (ν x − 1, f (x / ν x))` in the coordinates of a frame `v` of `span c` and of the
basis `bV` of `V`. -/
def coneMap (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) (v : Fin (m + 1) → E)
    (u : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (ν (frameMap v u) - 1) (bV.equivFun (f (ConeCell.nrm ν (frameMap v u))))

/-- The degree of `coneMap` on the open cone `c`. -/
def obsValF (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    (v : Fin (m + 1) → E) : ℤ :=
  brouwerDegree (coneMap ν f bV v) {u | frameMap v u ∈ c} 0

theorem frameMap_basis {W : Submodule ℝ E} (b : Basis (Fin (m + 1)) ℝ W) (u : Fin (m + 1) → ℝ) :
    frameMap (fun i => (b i : E)) u = (b.equivFun.symm u : E) := by
  simp [frameMap, Basis.equivFun_symm_apply]

/-- **Change of basis**: for two bases `b₁`, `b₂` of `W`,
`obsValF (b₂) = sign det(b₁ → b₂) · obsValF (b₁)`. -/
theorem obsValF_basis (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    {W : Submodule ℝ E} (b₁ b₂ : Basis (Fin (m + 1)) ℝ W) :
    obsValF ν f bV c (fun i => (b₂ i : E)) =
      SignType.sign (b₁.det b₂) * obsValF ν f bV c (fun i => (b₁ i : E)) := by
  let A : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    (b₂.equivFun.symm.trans b₁.equivFun).toContinuousLinearEquiv
  have hA : ∀ u, b₁.equivFun.symm (A u) = b₂.equivFun.symm u := fun u => by
    simp [A]
  have hfr : ∀ u, frameMap (fun i => (b₂ i : E)) u = frameMap (fun i => (b₁ i : E)) (A u) :=
    fun u => by rw [frameMap_basis, frameMap_basis, hA]
  have hdet : (A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det = b₁.det b₂ := by
    rw [ContinuousLinearMap.det, Basis.det_apply, ← LinearMap.det_toMatrix']
    congr 1
    ext i j
    simp [A, LinearMap.toMatrix'_apply, Basis.toMatrix_apply, Basis.equivFun_symm_apply,
      Pi.single_apply]
  unfold obsValF
  rw [← hdet, ← brouwerDegree_comp_linearEquiv]
  congr 1
  · funext u
    simp only [coneMap, Function.comp_apply, hfr]
  · ext u
    simp only [mem_ofPred_eq, mem_preimage, hfr]

theorem obsValF_eq_of_orientation_eq (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V)
    (c : Set E) {W : Submodule ℝ E} {b₁ b₂ : Basis (Fin (m + 1)) ℝ W}
    (h : b₁.orientation = b₂.orientation) :
    obsValF ν f bV c (fun i => (b₂ i : E)) = obsValF ν f bV c (fun i => (b₁ i : E)) := by
  rw [obsValF_basis ν f bV c b₁ b₂, (Basis.orientation_eq_iff_det_pos b₁ b₂).1 h |> sign_pos,
    SignType.coe_one, one_mul]

theorem obsValF_eq_neg_of_orientation_eq_neg (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V)
    (c : Set E) {W : Submodule ℝ E} {b₁ b₂ : Basis (Fin (m + 1)) ℝ W}
    (h : b₂.orientation = -b₁.orientation) :
    obsValF ν f bV c (fun i => (b₂ i : E)) = -obsValF ν f bV c (fun i => (b₁ i : E)) := by
  have hne : b₁.orientation ≠ b₂.orientation := by
    rw [h]; exact Module.Ray.ne_neg_self _
  have hdet : b₁.det b₂ < 0 := by
    rcases (b₁.isUnit_det b₂).ne_zero.lt_or_gt with h' | h'
    · exact h'
    · exact absurd ((Basis.orientation_eq_iff_det_pos b₁ b₂).2 h') hne
  rw [obsValF_basis ν f bV c b₁ b₂, sign_neg hdet]
  simp

/-! ### Zeros and local indices -/

theorem coneMap_eq_zero_iff {ν : E → ℝ} (f : E → V) (bV : Basis (Fin m) ℝ V)
    (v : Fin (m + 1) → E) (u : Fin (m + 1) → ℝ) :
    coneMap ν f bV v u = 0 ↔ ν (frameMap v u) = 1 ∧ f (frameMap v u) = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [coneMap, Fin.cons_zero, Pi.zero_apply, sub_eq_zero] at h0
    refine ⟨h0, ?_⟩
    have h1 : bV.equivFun (f (ConeCell.nrm ν (frameMap v u))) = 0 := by
      funext i
      have := congrFun h i.succ
      simpa [coneMap] using this
    rw [← ConeCell.nrm_eq_self h0]
    simpa using h1
  · rintro ⟨h0, h1⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [coneMap, h0]
    · simp [coneMap, ConeCell.nrm_eq_self h0, h1]

/-- **The value vanishes if `f` has no zeros on the open cell** `c ∩ {ν = 1}` (the easy half of
"`g` extends over the cell iff the obstruction vanishes"). -/
theorem obsValF_eq_zero {ν : E → ℝ} (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    (v : Fin (m + 1) → E) (h : ∀ x ∈ c, ν x = 1 → f x ≠ 0) : obsValF ν f bV c v = 0 :=
  brouwerDegree_eq_zero_of_forall_ne fun u hu h0 =>
    h _ hu ((coneMap_eq_zero_iff f bV v u).1 h0).1 ((coneMap_eq_zero_iff f bV v u).1 h0).2

/-- **The value is the sum of the local indices at the zeros** (for finitely many zeros), the
formula `𝔬(e) = ∑ deg(ν ∘ β|S_i)` of Section 2.6 of arXiv:1509.02959. -/
theorem obsValF_eq_sum_localIndex {ν : E → ℝ} (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    (v : Fin (m + 1) → E) (hΩ : IsOpen {u | frameMap v u ∈ c})
    (hF : ContinuousOn (coneMap ν f bV v) {u | frameMap v u ∈ c})
    (hfin : {u | u ∈ {u | frameMap v u ∈ c} ∧ coneMap ν f bV v u = 0}.Finite) :
    obsValF ν f bV c v = ∑ u ∈ hfin.toFinset, brouwerLocalIndex hΩ hF u :=
  brouwerDegree_eq_sum_localIndex hΩ hF hfin

/-- **Parity**: if the local indices at the finitely many zeros are `±1` and the zeros are odd in
number, the value is odd. -/
theorem odd_obsValF {ν : E → ℝ} (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    (v : Fin (m + 1) → E) (hΩ : IsOpen {u | frameMap v u ∈ c})
    (hF : ContinuousOn (coneMap ν f bV v) {u | frameMap v u ∈ c})
    (hfin : {u | u ∈ {u | frameMap v u ∈ c} ∧ coneMap ν f bV v u = 0}.Finite)
    (hloc : ∀ u ∈ hfin.toFinset, brouwerLocalIndex hΩ hF u = 1 ∨ brouwerLocalIndex hΩ hF u = -1)
    (hodd : Odd hfin.toFinset.card) : Odd (obsValF ν f bV c v) := by
  rw [obsValF_eq_sum_localIndex f bV c v hΩ hF hfin,
    odd_sum_iff_of_eq_one_or_eq_neg_one _ _ hloc]
  exact hodd

/-! ### Continuity and openness -/

theorem continuous_frameMap (v : Fin (m + 1) → E) : Continuous (frameMap v) := by
  unfold frameMap; fun_prop

/-- The map on the cone is continuous away from the apex, if `f` is continuous on the sphere. -/
theorem continuousOn_coneMap [FiniteDimensional ℝ V] {ν : E → ℝ} (hν : ConeCell.IsRadial ν)
    (f : E → V) (hf : ContinuousOn f {x | ν x = 1}) (bV : Basis (Fin m) ℝ V)
    (v : Fin (m + 1) → E) : ContinuousOn (coneMap ν f bV v) {u | frameMap v u ≠ 0} := by
  intro u hu
  have hx : frameMap v u ≠ 0 := hu
  have hnrm : ContinuousAt (ConeCell.nrm ν) (frameMap v u) :=
    ((hν.continuous.continuousAt.inv₀ (hν.pos hx).ne').smul continuousAt_id)
  have hfr := (continuous_frameMap v).continuousAt (x := u)
  have h1 : ContinuousWithinAt (fun u => ConeCell.nrm ν (frameMap v u)) {u | frameMap v u ≠ 0} u :=
    (hnrm.comp hfr).continuousWithinAt
  have h2 : ContinuousWithinAt (fun u => f (ConeCell.nrm ν (frameMap v u)))
      {u | frameMap v u ≠ 0} u :=
    ContinuousWithinAt.comp (g := f) (f := fun u => ConeCell.nrm ν (frameMap v u))
      (t := {x | ν x = 1}) (hf _ (hν.nrm_apply hx)) h1
      fun w hw => hν.nrm_apply (x := frameMap v w) hw
  have h3 : ContinuousWithinAt (fun u => bV.equivFun (f (ConeCell.nrm ν (frameMap v u))))
      {u | frameMap v u ≠ 0} u :=
    (LinearMap.continuous_of_finiteDimensional
      (bV.equivFun : V →ₗ[ℝ] (Fin m → ℝ))).continuousAt.comp_continuousWithinAt h2
  have h0 : ContinuousWithinAt (fun u => ν (frameMap v u) - 1) {u | frameMap v u ≠ 0} u :=
    ((hν.continuous.continuousAt.comp hfr).sub continuousAt_const).continuousWithinAt
  refine continuousWithinAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [coneMap] using h0
  · have := (continuous_apply i).continuousAt.comp_continuousWithinAt h3
    simp only [coneMap, Fin.cons_succ]
    exact this

/-- The open cone in coordinates is open, for a basis of its span `W`. -/
theorem isOpen_frameMap_preimage [FiniteDimensional ℝ E] {c : Set E}
    (hc : IsOpen ((span ℝ c).subtype ⁻¹' c)) {W : Submodule ℝ E} (hW : span ℝ c = W)
    (b : Basis (Fin (m + 1)) ℝ W) : IsOpen {u | frameMap (fun i => (b i : E)) u ∈ c} := by
  subst hW
  have : {u | frameMap (fun i => (b i : E)) u ∈ c} =
      (fun u => b.equivFun.symm u) ⁻¹' ((span ℝ c).subtype ⁻¹' c) := by
    ext u
    simp [frameMap_basis]
  rw [this]
  exact hc.preimage (LinearMap.continuous_of_finiteDimensional
    (b.equivFun.symm : (Fin (m + 1) → ℝ) →ₗ[ℝ] span ℝ c))

/-! ### Equivariance -/

/-- The block map `(a, w) ↦ (a, M w)` on `ℝ × ℝ^m` in the coordinates `ℝ^{m+1}`. -/
def consMap (M : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  ((Fin.consLinearEquiv ℝ fun _ => ℝ).symm.trans ((LinearEquiv.refl ℝ ℝ).prodCongr M)).trans
    (Fin.consLinearEquiv ℝ fun _ => ℝ)

theorem consMap_cons (M : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (a : ℝ) (w : Fin m → ℝ) :
    consMap M (Fin.cons a w) = Fin.cons a (M w) := by
  simp [consMap, Fin.consLinearEquiv]

theorem det_consMap (M : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
    LinearMap.det (consMap M : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) =
      LinearMap.det (M : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
  have : (consMap M : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) =
      (Fin.consLinearEquiv ℝ fun _ => ℝ).toLinearMap ∘ₗ
        (LinearMap.prodMap LinearMap.id (M : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))) ∘ₗ
          (Fin.consLinearEquiv ℝ fun _ => ℝ).symm.toLinearMap := by
    exact LinearMap.ext fun x => rfl
  rw [this, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-! ### The value on an oriented cell -/

variable [FiniteDimensional ℝ E]

/-- **The value of the obstruction cochain on an oriented cell** `(c, o)`: `obsValF` for a basis
of `W = span c` with the orientation `o`. -/
def obsVal (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E) {W : Submodule ℝ E}
    (o : Orientation ℝ W (Fin (m + 1))) : ℤ :=
  open Classical in
  if h : finrank ℝ W = m + 1 then
    obsValF ν f bV c fun i => ((finBasisOfFinrankEq ℝ W h).adjustToOrientation o i : E)
  else 0

/-- `obsVal` is `obsValF` of any basis with the orientation `o`. -/
theorem obsVal_eq (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    {W : Submodule ℝ E} (b : Basis (Fin (m + 1)) ℝ W) :
    obsVal ν f bV c b.orientation = obsValF ν f bV c (fun i => (b i : E)) := by
  have h : finrank ℝ W = m + 1 := by rw [finrank_eq_card_basis b]; simp
  rw [obsVal, dite_eq_left h]
  exact obsValF_eq_of_orientation_eq ν f bV c
    (Basis.orientation_adjustToOrientation _ _).symm

/-- **The value changes sign with the orientation.** -/
theorem obsVal_neg (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    {W : Submodule ℝ E} (hW : finrank ℝ W = m + 1) (o : Orientation ℝ W (Fin (m + 1))) :
    obsVal ν f bV c (-o) = -obsVal ν f bV c o := by
  set b := (finBasisOfFinrankEq ℝ W hW).adjustToOrientation o
  have hb : b.orientation = o := Basis.orientation_adjustToOrientation _ _
  set b' := (finBasisOfFinrankEq ℝ W hW).adjustToOrientation (-o)
  have hb' : b'.orientation = -o := Basis.orientation_adjustToOrientation _ _
  rw [← hb', obsVal_eq, ← hb, obsVal_eq]
  exact obsValF_eq_neg_of_orientation_eq_neg ν f bV c (by rw [hb', hb])

/-- Renaming the subspace does not change the value. -/
theorem obsVal_ofEq (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    {W W' : Submodule ℝ E} (h : W = W') (o : Orientation ℝ W (Fin (m + 1))) :
    obsVal ν f bV c (Orientation.map _ (LinearEquiv.ofEq W W' h) o) = obsVal ν f bV c o := by
  subst h
  simp [LinearEquiv.ofEq_rfl, Orientation.map_refl]

theorem obsVal_eq_zero {ν : E → ℝ} (f : E → V) (bV : Basis (Fin m) ℝ V) (c : Set E)
    {W : Submodule ℝ E} (o : Orientation ℝ W (Fin (m + 1))) (h : ∀ x ∈ c, ν x = 1 → f x ≠ 0) :
    obsVal ν f bV c o = 0 := by
  unfold obsVal
  split_ifs
  · exact obsValF_eq_zero f bV c _ h
  · rfl

/-- **Equivariance with twisted coefficients.** If a linear automorphism `e` of `E` preserves
`ν` and `T` is a linear automorphism of `V` with `f ∘ e = T ∘ f`, then
`obsVal (e c) (e_* o) = sign det T · obsVal c o`. -/
theorem obsVal_map {ν : E → ℝ} (f : E → V) (bV : Basis (Fin m) ℝ V)
    (c : Set E) {W : Submodule ℝ E} (hW : finrank ℝ W = m + 1) (o : Orientation ℝ W (Fin (m + 1)))
    (e : E ≃ₗ[ℝ] E) (T : V ≃ₗ[ℝ] V) (heν : ∀ x, ν (e x) = ν x) (hef : ∀ x, f (e x) = T (f x)) :
    obsVal ν f bV (e '' c) (Orientation.map _ (e.submoduleMap W) o) =
      SignType.sign (LinearMap.det (T : V →ₗ[ℝ] V)) * obsVal ν f bV c o := by
  set b := (finBasisOfFinrankEq ℝ W hW).adjustToOrientation o
  have hb : b.orientation = o := Basis.orientation_adjustToOrientation _ _
  set b' := b.map (e.submoduleMap W)
  have hb' : b'.orientation = Orientation.map _ (e.submoduleMap W) o := by
    rw [Basis.orientation_map, hb]
  rw [← hb', obsVal_eq, ← hb, obsVal_eq]
  set M : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := (bV.equivFun.symm.trans T).trans bV.equivFun
  set L := (consMap M).toContinuousLinearEquiv
  have hfr : ∀ u, frameMap (fun i => (b' i : E)) u = e (frameMap (fun i => (b i : E)) u) :=
    fun u => by simp [frameMap, b', map_sum]
  have hnrm : ∀ y, ConeCell.nrm ν (e y) = e (ConeCell.nrm ν y) := fun y => by
    simp [ConeCell.nrm, heν]
  have hF : coneMap ν f bV (fun i => (b' i : E)) = L ∘ coneMap ν f bV (fun i => (b i : E)) := by
    funext u
    simp only [coneMap, Function.comp_apply, hfr, heν, hnrm, hef, L,
      LinearEquiv.coe_toContinuousLinearEquiv', consMap_cons]
    congr 2
    simp [M]
  have hΩ : {u | frameMap (fun i => (b' i : E)) u ∈ e '' c} =
      {u | frameMap (fun i => (b i : E)) u ∈ c} := by
    ext u
    simp only [mem_ofPred_eq, hfr]
    simp
  unfold obsValF
  rw [hF, hΩ, brouwerDegree_linear_comp]
  congr 2
  change SignType.sign (LinearMap.det (consMap M : (Fin (m + 1) → ℝ) →ₗ[ℝ] _)) = _
  rw [det_consMap]
  congr 1
  have : (M : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = (bV.equivFun.toLinearMap ∘ₗ
      (T : V →ₗ[ℝ] V) ∘ₗ bV.equivFun.symm.toLinearMap) := rfl
  rw [this, LinearMap.det_conj]

/-! ### The obstruction cochain -/

variable {C A : Set (Set E)}

/-- **The obstruction cochain** `𝔬(f) ∈ C^m(X, A; ℤ)`: on the basis vector of a cell `c`, the value
`obsVal` with the reference orientation. -/
def obsCochain (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V) : Chains C A m →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun c => obsVal ν f bV c.1.1 (refOr c.1)

/-- The obstruction cochain on an oriented cell is `obsVal`. -/
theorem obsCochain_cellChain (ν : E → ℝ) (f : E → V) (bV : Basis (Fin m) ℝ V)
    (c : FreeCell C A m) {W : Submodule ℝ E} (hW : span ℝ c.1.1 = W)
    (o : Orientation ℝ W (Fin (m + 1))) :
    obsCochain ν f bV (cellChain c hW o) = obsVal ν f bV c.1.1 o := by
  subst hW
  have hcard : Fintype.card (Fin (m + 1)) = finrank ℝ (span ℝ c.1.1) := by
    rw [c.1.2.2.2]; simp
  rw [cellChain, obsCochain, Finsupp.linearCombination_single, smul_eq_mul]
  rcases Orientation.eq_or_eq_neg o (refOr c.1) hcard with h | h
  · subst h
    rw [orSign_refOr, one_mul]
  · rw [h, orSign_neg, orSign_refOr, obsVal_neg _ _ _ _ c.1.2.2.2]
    ring

variable {G : Type*} [Group G] {ρ : G →* (E ≃ₗ[ℝ] E)}

/-- **The obstruction cochain of an equivariant map has twisted coefficients**: if `ρ` acts on the
cone complex, preserves `ν`, and `f (ρ g x) = τ g (f x)`, then `𝔬(f)` is equivariant with
coefficients twisted by `g ↦ sign det τ(g)` (`TopObstruction.chiDet`). -/
theorem isTwisted_obsCochain [FiniteDimensional ℝ V] (hρ : IsCellAction ρ C A)
    {ν : E → ℝ} (f : E → V) (bV : Basis (Fin m) ℝ V)
    (τ : G →* (V ≃L[ℝ] V)) (hρν : ∀ g x, ν (ρ g x) = ν x) (hf : ∀ g x, f (ρ g x) = τ g (f x)) :
    IsTwisted hρ (TopObstruction.chiDet τ) (obsCochain (C := C) (A := A) ν f bV) := by
  intro g x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | single c a =>
    rw [show Finsupp.single c a = a • cellChain c rfl (refOr c.1) by
      rw [cellChain, orSign_refOr, Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [map_smul, chainAct_cellChain, obsCochain_cellChain, smul_eq_mul,
      TopObstruction.coe_chiDet]
    change a * obsVal ν f bV (ρ g '' c.1.1) _ = _
    rw [obsVal_map f bV c.1.1 c.1.2.2.2 _ (ρ g) (τ g).toLinearEquiv (hρν g) (hf g)]
    change a * ((SignType.sign (LinearMap.det ((τ g : V →L[ℝ] V) : V →ₗ[ℝ] V)) : ℤ) *
      obsVal ν f bV c.1.1 (refOr c.1)) = _
    ring

end TopComb.CW.ConeChains
