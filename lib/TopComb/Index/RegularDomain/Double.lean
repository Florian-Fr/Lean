module

public import TopComb.Index.RegularDomain.Structure
public import TopComb.EquivariantTriangulation.Manifold

/-!
# The double of a regular domain and equivariant triangulations

Let `h` be a smooth function on a smooth manifold `X` with boundary such that `{h ≥ 0}` is a regular
domain (`TopComb.IsRegularDomain`). The set of the pairs `(x, t)` in `X × ℝ` with `t² = h(x)` is a
smooth manifold without boundary, the double of `{h ≥ 0}`. The coordinates near a point with
`t = 0` are `(t, y)`, if `(h, y)` are the coordinates of `{h ≥ 0}`. The part `t ≥ 0` is homeomorphic
to `{h ≥ 0}`, and `t` has no critical points on the level `t = 0`.

* `TopComb.RegularDouble`: the double;
* `TopComb.IsRegularDomain.exists_double`: its smooth structure;
* `TopComb.IsRegularDomain.exists_equivariant_triangulation`: if a finite group acts smoothly on
  a compact manifold `X` with boundary and `h` is invariant, then `{h ≥ 0}` has a finite invariant
  triangulation. This follows from the case of closed manifolds
  (`TopComb.EquivariantTriangulation.exists_equivariant_triangulation_sublevel`).
-/

@[expose] public section

noncomputable section

open Set Function Manifold Topology Module

open scoped ContDiff Manifold

namespace TopComb

open Whitney

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]

/-- **The double** of `{h ≥ 0}`: the pairs `(x, t)` with `t² = h(x)`. -/
abbrev RegularDouble (h : X → ℝ) : Type _ := {q : X × ℝ // q.2 ^ 2 = h q.1}

namespace DomainParam

variable {h : X → ℝ} (θ : DomainParam (m := m) h)

/-- The substitution `(t, y) ↦ (t², y)`. -/
def sq (p : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ × EuclideanSpace ℝ (Fin m) := (p.1 ^ 2, p.2)

theorem contDiff_sq : ContDiff ℝ ∞ (sq (m := m)) := (contDiff_fst.pow 2).prodMk contDiff_snd

theorem sq_mem (p : ℝ × EuclideanSpace ℝ (Fin m)) : sq p ∈ halfSpace (EuclideanSpace ℝ (Fin m)) :=
  sq_nonneg p.1

open Classical in
/-- The parametrization `(t, y) ↦ (θ(t², y), t)` of the double. -/
def foldInv (q₀ : RegularDouble h) (p : ℝ × EuclideanSpace ℝ (Fin m)) : RegularDouble h :=
  if hp : p.1 ^ 2 = h (θ.toFun (sq p)) then ⟨(θ.toFun (sq p), p.1), hp⟩ else q₀

variable (hc : ∀ p ∈ halfSpace _ ∩ θ.dom, h (θ.toFun p) = p.1)

include hc in
theorem coe_foldInv (q₀ : RegularDouble h) {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : sq p ∈ θ.dom) :
    (θ.foldInv q₀ p : X × ℝ) = (θ.toFun (sq p), p.1) := by
  have h1 : p.1 ^ 2 = h (θ.toFun (sq p)) := (hc _ ⟨sq_mem p, hp⟩).symm
  rw [foldInv, dite_eq_left h1]

omit [TopologicalSpace X] in
theorem nonneg_of_double (q : RegularDouble h) : 0 ≤ h q.1.1 := q.2 ▸ sq_nonneg _

include hc in
theorem sq_coordinate {q : RegularDouble h} (hq : q.1.1 ∈ θ.nhd) :
    sq (q.1.2, (θ.invFun q.1.1).2) = θ.invFun q.1.1 := by
  obtain ⟨h1, h2⟩ := θ.inv_mem _ hq (nonneg_of_double q)
  refine Prod.ext ?_ rfl
  change q.1.2 ^ 2 = _
  rw [q.2, ← hc _ h1, h2]

/-- **The chart of the double near the level `t = 0`.** -/
def foldChart (q₀ : RegularDouble h) :
    OpenPartialHomeomorph (RegularDouble h) (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun q := (q.1.2, (θ.invFun q.1.1).2)
  invFun := θ.foldInv q₀
  source := {q | q.1.1 ∈ θ.nhd}
  target := {p | sq p ∈ θ.dom}
  map_source' q hq := by
    rw [mem_ofPred_eq, θ.sq_coordinate hc hq]
    exact (θ.inv_mem _ hq (nonneg_of_double q)).1.2
  map_target' p hp := by
    rw [mem_ofPred_eq, θ.coe_foldInv hc q₀ hp]
    exact (θ.map_mem _ ⟨sq_mem p, hp⟩).1
  left_inv' q hq := by
    obtain ⟨h1, h2⟩ := θ.inv_mem _ hq (nonneg_of_double q)
    have h3 := θ.sq_coordinate hc hq
    refine Subtype.ext ?_
    rw [θ.coe_foldInv hc q₀ (by rw [h3]; exact h1.2), h3, h2]
  right_inv' p hp := by
    rw [θ.coe_foldInv hc q₀ hp, (θ.map_mem _ ⟨sq_mem p, hp⟩).2.2]
    rfl
  open_source := θ.isOpen_nhd.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := θ.isOpen_dom.preimage contDiff_sq.continuous
  continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn.prodMk
    (continuous_snd.comp_continuousOn (θ.smooth_invFun.continuousOn.comp
      (continuous_fst.comp continuous_subtype_val).continuousOn fun _ hq => hq))
  continuousOn_invFun := by
    refine (IsInducing.subtypeVal (t := {q : X × ℝ | q.2 ^ 2 = h q.1})).continuousOn_iff.2 ?_
    exact ((θ.smooth_toFun.continuousOn.comp contDiff_sq.continuous.continuousOn
      fun p hp => ⟨sq_mem p, hp⟩).prodMk continuous_fst.continuousOn).congr
        fun p hp => θ.coe_foldInv hc q₀ hp

theorem isEmbeddedChart_foldChart (q₀ : RegularDouble h) :
    IsEmbeddedChart ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) (Subtype.val : RegularDouble h → X × ℝ)
      (θ.foldChart hc q₀) where
  smooth_symm := ((θ.smooth_toFun.comp contDiff_sq.contMDiff.contMDiffOn
    fun p hp => ⟨sq_mem p, hp⟩).prodMk contDiff_fst.contMDiff.contMDiffOn).congr
      fun _ hp => θ.coe_foldInv hc q₀ hp
  exists_extension := ⟨Prod.fst ⁻¹' θ.nhd, fun q => (q.2, (θ.invFun q.1).2),
    θ.isOpen_nhd.preimage continuous_fst,
    contMDiff_snd.contMDiffOn.prodMk_space (contDiff_snd.contMDiff.comp_contMDiffOn
      (θ.smooth_invFun.comp contMDiff_fst.contMDiffOn fun _ hq => hq)),
    fun _ hq => ⟨hq, rfl⟩⟩

variable (hp : ∀ p ∈ halfSpace _ ∩ θ.dom, 0 < p.1 ∧ 0 < h (θ.toFun p)) {ε : ℝ} (hε : ε ^ 2 = 1)

open Classical in
/-- The parametrization `p ↦ (θ(p), ε √h(θ(p)))` of the double. -/
def sheetInv (ε : ℝ) (q₀ : RegularDouble h) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    RegularDouble h :=
  if hp : (ε * √(h (θ.toFun p))) ^ 2 = h (θ.toFun p) then
    ⟨(θ.toFun p, ε * √(h (θ.toFun p))), hp⟩ else q₀

include hε in
theorem coe_sheetInv (q₀ : RegularDouble h) {p : ℝ × EuclideanSpace ℝ (Fin m)}
    (hpd : p ∈ halfSpace _ ∩ θ.dom) :
    (θ.sheetInv ε q₀ p : X × ℝ) = (θ.toFun p, ε * √(h (θ.toFun p))) := by
  rw [sheetInv, dite_eq_left (by rw [mul_pow, hε, one_mul, Real.sq_sqrt (θ.map_mem p hpd).2.1])]

variable (hsm : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ h)

include hp hsm in
theorem smooth_sheet (ε : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) ∞
      (fun p => (θ.toFun p, ε * √(h (θ.toFun p)))) ({p | 0 < p.1} ∩ θ.dom) := by
  have h0 : {p | 0 < p.1} ∩ θ.dom ⊆ halfSpace (EuclideanSpace ℝ (Fin m)) ∩ θ.dom :=
    fun p hpt => ⟨show 0 ≤ p.1 from le_of_lt hpt.1, hpt.2⟩
  have h1 := θ.smooth_toFun.mono h0
  have h2 : ContDiffOn ℝ ∞ (fun t : ℝ => ε * √t) {t | 0 < t} :=
    contDiffOn_const.mul (contDiffOn_id.sqrt fun t ht => (ne_of_gt ht))
  exact h1.prodMk (h2.contMDiffOn.comp (hsm.comp_contMDiffOn h1)
    fun p hpt => (hp p (h0 hpt)).2)

/-- **The charts of the double on the sheets `t > 0` and `t < 0`.** -/
def sheetChart (q₀ : RegularDouble h) :
    OpenPartialHomeomorph (RegularDouble h) (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun q := θ.invFun q.1.1
  invFun := θ.sheetInv ε q₀
  source := {q | q.1.1 ∈ θ.nhd ∧ 0 < ε * q.1.2}
  target := {p | 0 < p.1} ∩ θ.dom
  map_source' q hq := by
    have h1 := (θ.inv_mem _ hq.1 (nonneg_of_double q)).1
    exact ⟨(hp _ h1).1, h1.2⟩
  map_target' p hpt := by
    have h1 : p ∈ halfSpace _ ∩ θ.dom := ⟨show 0 ≤ p.1 from le_of_lt hpt.1, hpt.2⟩
    rw [mem_ofPred_eq, θ.coe_sheetInv hε q₀ h1]
    refine ⟨(θ.map_mem p h1).1, ?_⟩
    rw [← mul_assoc, ← pow_two, hε, one_mul]
    exact Real.sqrt_pos.2 (hp p h1).2
  left_inv' q hq := by
    obtain ⟨h1, h2⟩ := θ.inv_mem _ hq.1 (nonneg_of_double q)
    refine Subtype.ext ?_
    rw [θ.coe_sheetInv hε q₀ h1, h2, ← q.2]
    refine Prod.ext rfl ?_
    change ε * √(q.1.2 ^ 2) = q.1.2
    have h3 : q.1.2 ^ 2 = (ε * q.1.2) ^ 2 := by rw [mul_pow, hε, one_mul]
    rw [h3, Real.sqrt_sq hq.2.le, ← mul_assoc, ← pow_two, hε, one_mul]
  right_inv' p hpt := by
    have h1 : p ∈ halfSpace _ ∩ θ.dom := ⟨show 0 ≤ p.1 from le_of_lt hpt.1, hpt.2⟩
    rw [θ.coe_sheetInv hε q₀ h1]
    exact (θ.map_mem p h1).2.2
  open_source := (θ.isOpen_nhd.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))
  open_target := (isOpen_lt continuous_const continuous_fst).inter θ.isOpen_dom
  continuousOn_toFun := θ.smooth_invFun.continuousOn.comp
    (continuous_fst.comp continuous_subtype_val).continuousOn fun _ hq => hq.1
  continuousOn_invFun := by
    refine (IsInducing.subtypeVal (t := {q : X × ℝ | q.2 ^ 2 = h q.1})).continuousOn_iff.2 ?_
    exact (θ.smooth_sheet hp hsm ε).continuousOn.congr fun p hpt =>
      θ.coe_sheetInv hε q₀ ⟨show 0 ≤ p.1 from le_of_lt hpt.1, hpt.2⟩

theorem isEmbeddedChart_sheetChart (q₀ : RegularDouble h) :
    IsEmbeddedChart ((𝓡∂ (m + 1)).prod 𝓘(ℝ)) (Subtype.val : RegularDouble h → X × ℝ)
      (θ.sheetChart hp hε hsm q₀) where
  smooth_symm := (θ.smooth_sheet hp hsm ε).congr fun p hpt =>
    θ.coe_sheetInv hε q₀ ⟨show 0 ≤ p.1 from le_of_lt hpt.1, hpt.2⟩
  exists_extension := ⟨Prod.fst ⁻¹' θ.nhd, fun q => θ.invFun q.1,
    θ.isOpen_nhd.preimage continuous_fst,
    θ.smooth_invFun.comp contMDiff_fst.contMDiffOn fun _ hq => hq, fun _ hq => ⟨hq.1, rfl⟩⟩

end DomainParam

/-- The function `-t` on the double. -/
def doubleHeight (h : X → ℝ) (q : RegularDouble h) : ℝ := -q.1.2

namespace IsRegularDomain

variable {h : X → ℝ} (hh : IsRegularDomain m h)

include hh

/-- **The double of a regular domain is a smooth manifold without boundary**, embedded in `X × ℝ`.
The function `-t` has no critical points on the level `t = 0`. -/
theorem exists_double : ∃ _ : ChartedSpace (ℝ × EuclideanSpace ℝ (Fin m)) (RegularDouble h),
    IsManifold 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ (RegularDouble h) ∧
      IsSmoothlyEmbedded (ℝ × EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).prod 𝓘(ℝ))
        (Subtype.val : RegularDouble h → X × ℝ) ∧
      ∀ q : RegularDouble h, doubleHeight h q = 0 → Surjective
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) (doubleHeight h) q) := by
  obtain ⟨cs, hman, hemb⟩ := exists_isSmoothlyEmbedded (K := ℝ × EuclideanSpace ℝ (Fin m))
    (IN := (𝓡∂ (m + 1)).prod 𝓘(ℝ)) (j := (Subtype.val : RegularDouble h → X × ℝ))
    (IsInducing.subtypeVal (t := {q : X × ℝ | q.2 ^ 2 = h q.1})) fun q => by
      obtain ⟨θ, hθ⟩ := hh.exists_param q.1.1 (DomainParam.nonneg_of_double q)
      obtain ⟨h1, h2⟩ := θ.inv_mem _ hθ (DomainParam.nonneg_of_double q)
      rcases θ.coordinate with hc | hp
      · exact ⟨θ.foldChart hc q, hθ, θ.isEmbeddedChart_foldChart hc q⟩
      · have h3 : q.1.2 ≠ 0 := fun h0 => by
          have h4 := (hp _ h1).2
          rw [h2, ← q.2, h0] at h4
          norm_num at h4
        rcases lt_or_gt_of_ne h3 with h4 | h4
        · exact ⟨θ.sheetChart hp (ε := -1) (by norm_num) hh.contMDiff q, ⟨hθ, by linarith⟩,
            θ.isEmbeddedChart_sheetChart hp _ hh.contMDiff q⟩
        · exact ⟨θ.sheetChart hp (ε := 1) (by norm_num) hh.contMDiff q, ⟨hθ, by linarith⟩,
            θ.isEmbeddedChart_sheetChart hp _ hh.contMDiff q⟩
  refine ⟨cs, hman, hemb, fun q hq => ?_⟩
  have hq0 : q.1.2 = 0 := neg_eq_zero.1 hq
  obtain ⟨θ, hθ⟩ := hh.exists_param q.1.1 (DomainParam.nonneg_of_double q)
  obtain ⟨h1, h2⟩ := θ.inv_mem _ hθ (DomainParam.nonneg_of_double q)
  rcases θ.coordinate with hc | hp
  swap
  · have h4 := (hp _ h1).2
    rw [h2, ← q.2, hq0] at h4
    norm_num at h4
  let c := θ.foldChart hc q
  have hcq : c q ∈ c.target := c.map_source hθ
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞
      c.symm (c q) := hemb.contMDiffAt_iff.2
    ((θ.isEmbeddedChart_foldChart hc q).smooth_symm.contMDiffAt (c.open_target.mem_nhds hcq))
  have hf : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) ∞ (doubleHeight h) :=
    contDiff_neg.contMDiff.comp (contMDiff_snd.comp hemb.contMDiff)
  have hqc : c.symm (c q) = q := c.left_inv hθ
  have h3 := ((hf (c.symm (c q))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (c q)
    (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : (fun p : ℝ × EuclideanSpace ℝ (Fin m) => -p.1) =ᶠ[𝓝 (c q)]
      doubleHeight h ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds hcq] with p hp
    exact congrArg (fun z : X × ℝ => -z.2) (θ.coe_foldInv hc q hp).symm
  have h5 := (h3.congr_of_eventuallyEq h4).mfderiv
  have h6 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin m) => -p.1)
      (-(ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)))) (c q) := hasFDerivAt_fst.neg
  rw [mfderiv_eq_fderiv, h6.fderiv] at h5
  rw [hqc] at h5
  intro s
  refine ⟨mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) c.symm
    (c q) ((-s, 0) : ℝ × EuclideanSpace ℝ (Fin m)), ?_⟩
  refine (DFunLike.congr_fun h5 ((-s, 0) : ℝ × EuclideanSpace ℝ (Fin m))).symm.trans ?_
  exact neg_neg s

omit hh [ChartedSpace (EuclideanHalfSpace (m + 1)) X] in
/-- The part `t ≥ 0` of the double is homeomorphic to `{h ≥ 0}`. -/
def _root_.TopComb.halfDoubleHomeomorph (hcont : Continuous h) :
    {q : RegularDouble h | doubleHeight h q ≤ 0} ≃ₜ {x // 0 ≤ h x} where
  toFun q := ⟨q.1.1.1, DomainParam.nonneg_of_double q.1⟩
  invFun x := ⟨⟨(x, √(h x)), Real.sq_sqrt x.2⟩, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  left_inv q := by
    have h1 : 0 ≤ q.1.1.2 := neg_nonpos.1 q.2
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change √(h q.1.1.1) = q.1.1.2
    rw [← q.1.2, Real.sqrt_sq h1]
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Equivariant triangulations of regular domains.** Let a finite group `G` act smoothly on the
compact smooth manifold `X` with boundary, and let `h` be invariant. There are a finite simplicial
complex `K` in `G → Fin n → ℝ` whose set of faces is invariant under translation by `G`, and an
equivariant homeomorphism from its space to `{h ≥ 0}`. If a vertex and its image under an element of
`G` belong to one face, they are equal. -/
theorem exists_equivariant_triangulation [T2Space X] [CompactSpace X] {G : Type*} [Group G]
    [Fintype G] [MulAction G X]
    (hG : ∀ g : G, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun x : X => g • x)
    (hhG : ∀ (g : G) (x : X), h (g • x) = h x) :
    ∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (G → Fin n → ℝ)) (T : K.space ≃ₜ {x // 0 ≤ h x})
      (hK : ∀ g : G, ∀ x ∈ K.space, EquivariantTriangulation.shift g x ∈ K.space),
      K.faces.Finite ∧
      (∀ g : G, ∀ s ∈ K.faces, ∃ t ∈ K.faces,
        (t : Set (G → Fin n → ℝ)) = EquivariantTriangulation.shift g '' s) ∧
      (∀ g : G, ∀ s ∈ K.faces, ∀ v ∈ s, EquivariantTriangulation.shift g v ∈ s →
        EquivariantTriangulation.shift g v = v) ∧
      ∀ (g : G) (x : K.space),
        (T ⟨EquivariantTriangulation.shift g x, hK g x x.2⟩ : X) = g • (T x : X) := by
  obtain ⟨cs, hman, hemb, hreg⟩ := hh.exists_double
  have hcont := hh.contMDiff.continuous
  let act : MulAction G (RegularDouble h) :=
    { smul := fun g q => ⟨(g • q.1.1, q.1.2), by rw [hhG]; exact q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext (one_smul G q.1.1) rfl)
      mul_smul := fun g g' q => Subtype.ext (Prod.ext (mul_smul g g' q.1.1) rfl) }
  have hcpt : CompactSpace (RegularDouble h) := by
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hcont.continuousOn
    refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
      (isCompact_univ.prod (isCompact_Icc (a := -(C + 1)) (b := C + 1)))
      (isClosed_eq (continuous_snd.pow 2) (hcont.comp continuous_fst)) ?_)
    rintro ⟨x, t⟩ ht
    have h1 : t ^ 2 = h x := ht
    have h2 : h x ≤ C := hC (mem_image_of_mem _ (mem_univ x))
    have h3 : 0 ≤ C := (sq_nonneg t).trans (h1.trans_le h2)
    exact ⟨mem_univ _, abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) (by linarith))⟩
  have hGd : ∀ g : G, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ fun q : RegularDouble h => g • q := fun g =>
    hemb.contMDiff_iff.2 (((hG g).comp (contMDiff_fst.comp hemb.contMDiff)).prodMk
      (contMDiff_snd.comp hemb.contMDiff))
  have hf : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) ∞ (doubleHeight h) :=
    contDiff_neg.contMDiff.comp (contMDiff_snd.comp hemb.contMDiff)
  obtain ⟨n, K, T, hK, h1, h2, h3, h4⟩ :=
    EquivariantTriangulation.exists_equivariant_triangulation_sublevel (G := G) hGd hf
      (fun _ _ => rfl) hreg
  exact ⟨n, K, T.trans (halfDoubleHomeomorph hcont), hK, h1, h2, h3, fun g x =>
    congrArg (fun q : RegularDouble h => q.1.1) (h4 g x)⟩

end IsRegularDomain

end TopComb
