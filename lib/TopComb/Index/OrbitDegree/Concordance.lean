module

public import TopComb.Index.OrbitDegree.CoefficientTransport
public import TopComb.Index.DegreeFactorization
public import TopComb.Index.EquivHopf.OrderedProduct
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Coefficients and the action of the normalizer

The coefficient of the point `g a` of an orbit in the degree on the `H`-fixed points is the
coefficient of the point `a` in the degree on the points fixed by `g⁻¹ H g`, up to a sign which
compares the orientations. If the action of the normalizer `N(H)` on `M^H` and on the unit sphere of
`V^H` is concordant with the orientations (Kushkuley and Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps*, p. 44), and if the points of the orbit fixed by `H` form one orbit of
`N(H)`, the coefficient of the orbit is the product of the number of these points and of the
coefficient of one of them.

* `TopComb.OrbitDegree.exists_degree_eq_one_or`: maps of degree `±1` from a closed manifold to a
  sphere;
* `TopComb.OrbitDegree.FixedRow.Concordant`: rows whose degrees agree under a translation;
* `TopComb.OrbitDegree.FixedRow.coeff_translate`: the coefficients of concordant rows;
* `TopComb.OrbitDegree.FixedRow.coeff_mul_right`: the coefficient depends only on the coset;
* `TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_card_mul`: orbits with one `N(H)`-orbit of `H`-fixed
  points.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction
open scoped unitInterval

namespace TopComb.OrbitDegree

open EquivHopf

/-! ### Maps of degree one to a sphere -/

section Collapse

variable {X E W F : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (sphere (0 : W) 1)] {n : ℕ}

/-- A closed oriented manifold of positive dimension has a map of degree `1` or `-1` to the sphere
of the same dimension: the complement of a coordinate ball is mapped to a point. -/
theorem exists_degree_eq_one_or (o : HomologicalOrientation X E n)
    (o' : HomologicalOrientation (sphere (0 : W) 1) F n) (hE : finrank ℝ E = n)
    (hF : finrank ℝ F = n) (hW : finrank ℝ W = n + 1) (hn : 0 < n) :
    ∃ φ : C(X, sphere (0 : W) 1), o.degree o' hE φ = 1 ∨ o.degree o' hE φ = -1 := by
  classical
  have : Fact (finrank ℝ W = n + 1) := ⟨hW⟩
  have : ConnectedSpace (sphere (0 : W) 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have : Fact (finrank ℝ W = 0 + m + 1 + 1) := ⟨hW⟩
    exact BoundaryDegree.connectedSpace_sphere (m := 0 + m)
  obtain ⟨j, hj, -⟩ := exists_full_chart E (Classical.arbitrary X)
  -- the sphere as the one-point compactification of `E`
  let e : OnePoint E ≃ₜ sphere (0 : W) 1 :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := E) (by simp [hE])).trans
      (((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm.toHomeomorph.subtype
        fun x => by simp)
  let q (x : X) : OnePoint E := if h : ∃ u, j u = x then (h.choose : OnePoint E) else OnePoint.infty
  have hq (u : E) : q (j u) = u := by
    have h : ∃ v, j v = j u := ⟨u, rfl⟩
    rw [show q (j u) = (h.choose : OnePoint E) from dite_eq_left h, hj.injective h.choose_spec]
  have hq' (x : X) (hx : x ∉ range j) : q x = OnePoint.infty := dite_eq_right hx
  have hqc : Continuous q := by
    refine continuous_def.mpr fun U hU => ?_
    by_cases h : OnePoint.infty ∈ U
    · have h₁ : (q ⁻¹' U)ᶜ = j '' ((↑) ⁻¹' U : Set E)ᶜ := by
        ext x
        by_cases hx : x ∈ range j
        · obtain ⟨u, rfl⟩ := hx
          rw [hj.injective.mem_set_image, mem_compl_iff, mem_preimage, hq]
          rfl
        · refine iff_of_false (fun h' => h' ?_) fun ⟨u, _, hu⟩ => hx ⟨u, hu⟩
          rwa [mem_preimage, hq' x hx]
      rw [← isClosed_compl_iff, h₁]
      exact (((OnePoint.isOpen_iff_of_mem h).mp hU).2.image j.continuous).isClosed
    · have h₁ : q ⁻¹' U = j '' ((↑) ⁻¹' U : Set E) := by
        ext x
        by_cases hx : x ∈ range j
        · obtain ⟨u, rfl⟩ := hx
          rw [hj.injective.mem_set_image, mem_preimage, hq]
          rfl
        · refine iff_of_false (fun h' => h ?_) fun ⟨u, _, hu⟩ => hx ⟨u, hu⟩
          rwa [mem_preimage, hq' x hx] at h'
      rw [h₁]
      exact hj.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem h).mp hU)
  let φ : C(X, sphere (0 : W) 1) := ⟨fun x => e (q x), e.continuous.comp hqc⟩
  refine ⟨φ, o.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o' hE hF φ.continuous.isProperMap
    (x := j 0) ?_ (s := range j) ?_ ⟨0, rfl⟩⟩
  · ext x
    constructor
    · intro hx
      have h : q x = q (j 0) := e.injective hx
      by_cases hx' : x ∈ range j
      · obtain ⟨u, rfl⟩ := hx'
        rw [hq, hq, OnePoint.coe_eq_coe] at h
        rw [h]
        rfl
      · rw [hq' x hx', hq] at h
        exact (OnePoint.infty_ne_coe _ h).elim
    · rintro rfl
      rfl
  · rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    refine fun x hx => ⟨range j, hj.isOpen_range.mem_nhds hx, ?_⟩
    have h₁ : (range j).domRestrict φ = e ∘ (↑) ∘ hj.isEmbedding.toHomeomorph.symm := by
      funext ⟨x, u, hu⟩
      subst hu
      change e (q (j u)) = e (hj.isEmbedding.toHomeomorph.symm (hj.isEmbedding.toHomeomorph u))
      rw [hq, Homeomorph.symm_apply_apply]
    rw [h₁]
    exact e.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp
      hj.isEmbedding.toHomeomorph.symm.isOpenEmbedding)

end Collapse

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}
  {H H' : Subgroup G} {n : G}

/-! ### Translations of the fixed sets -/

omit [T2Space M] [CompactSpace M] in
variable (M) in
/-- Translation by `n` from the points fixed by `H' = n⁻¹ H n` to the points fixed by `H`. -/
def fixTranslate (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H) :
    fixedSubMulAction H' M ≃ₜ fixedSubMulAction H M :=
  (Homeomorph.smul n).subtype fun y => by
    constructor
    · intro hy h hh
      change h • n • y = n • y
      have h₁ : (n⁻¹ * h * n) • y = y := hy _ ((hn _).mpr (by simpa [mul_assoc] using hh))
      conv_rhs => rw [← h₁]
      simp [mul_smul]
    · intro hy h hh
      have h₁ : (n * h * n⁻¹) • n • y = n • y := hy _ ((hn h).mp hh)
      simpa [mul_smul] using h₁

variable (ρ) in
/-- Translation by `n` from the vectors fixed by `H' = n⁻¹ H n` to the vectors fixed by `H`. -/
def vecTranslate (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H) : fixedVec ρ H' ≃ₗᵢ[ℝ] fixedVec ρ H where
  toFun v := ⟨ρ n v, rep_mem_fixedVec fun h hh =>
    v.2 _ ((hn _).mpr (by simpa [mul_assoc] using hh))⟩
  invFun v := ⟨ρ n⁻¹ v, rep_mem_fixedVec fun h hh => v.2 _ (by simpa using (hn h).mp hh)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv _ := Subtype.ext (rep_inv_apply_self n _)
  right_inv _ := Subtype.ext (rep_apply_inv_self n _)
  norm_map' v := (ρ n).norm_map v

/-- The map `n⁻¹ ∘ φ ∘ n` from the points of `M` fixed by `H' = n⁻¹ H n` to the unit vectors fixed
by `H'`, for a map `φ` on the points fixed by `H`. -/
def translateMap (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H)
    (φ : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1)) :
    C(fixedSubMulAction H' M, sphere (0 : fixedVec ρ H') 1) where
  toFun y := ⟨(vecTranslate ρ hn).symm (φ (fixTranslate M hn y)), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp (φ _).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (vecTranslate ρ hn).symm.continuous.comp (continuous_subtype_val.comp
      (φ.continuous.comp (fixTranslate M hn).continuous))

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ V] in
theorem translateMap_fixedMap (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H) {φ : C(M, sphere (0 : V) 1)}
    (hφ : IsEquiv ρ φ) : translateMap hn (fixedMap H φ hφ) = fixedMap H' φ hφ := by
  ext y : 3
  change ρ n⁻¹ (φ (n • (y : M)) : V) = φ y
  rw [hφ, rep_inv_apply_self]

namespace FixedRow

/-- **Concordant rows.** The orientations of the fixed sets of `H` and of `H' = n⁻¹ H n` are
concordant with the translation by `n` if the degree of a map from `M^H` to the unit sphere of `V^H`
is equal to that of its translate `n⁻¹ ∘ φ ∘ n`. -/
def Concordant (r : FixedRow ρ M H) (r' : FixedRow ρ M H') (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H) :
    Prop :=
  ∀ φ : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1),
    r'.o.degree r'.oS r'.finrank_eq (translateMap hn φ) = r.o.degree r.oS r.finrank_eq φ

omit [CompactSpace M] [FiniteDimensional ℝ V] in
/-- The degrees of an equivariant map in concordant rows are equal. -/
theorem Concordant.deg_eq {r : FixedRow ρ M H} {r' : FixedRow ρ M H'}
    {hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H} (h : r.Concordant r' hn) {φ : C(M, sphere (0 : V) 1)}
    (hφ : IsEquiv ρ φ) : r'.deg φ hφ = r.deg φ hφ := by
  rw [deg, deg, ← translateMap_fixedMap hn, h]

/-- The degree of a constant equivariant map is zero. -/
theorem deg_const (r : FixedRow ρ M H) (y : sphere (0 : V) 1)
    (hy : IsEquiv ρ (ContinuousMap.const M y)) : r.deg (ContinuousMap.const M y) hy = 0 := by
  have := r.connectedSpace
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := fixedSubMulAction H M)
  exact degree_comp_eq_zero_of_hasCoveringDimLE (X := Unit) r.o r.finrank_eq r.oS
    (n := 0) (hasCoveringDimLE_zero_of_subsingleton _) (Nat.succ_pos _)
    (ContinuousMap.const _ (fixedMap H (ContinuousMap.const M y) hy x)) (ContinuousMap.const _ ())

/-- The degrees and the coefficients of two rows whose groups correspond under a translation agree
up to one sign. -/
theorem exists_sign_translate (r : FixedRow ρ M H) (r' : FixedRow ρ M H')
    (hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ φ : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1),
        r'.o.degree r'.oS r'.finrank_eq (translateMap hn φ) =
          ε * r.o.degree r.oS r.finrank_eq φ) ∧
      ∀ {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
        {K : Subgroup G} {a : M} {τ : LinearTube M T K a} (D : NormalModel τ ρ) {g g' : G}
        (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) (hg' : ∀ h ∈ H', g'⁻¹ * h * g' ∈ K) (_ : g = n * g'),
        r'.coeff D hg' = ε * r.coeff D hg := by
  have := r.connectedSpace
  have := r'.connectedSpace
  have : ConnectedSpace ioo := isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
  have hm : r'.m + 1 + 1 = r.m + 1 + 1 := by
    rw [← r.fact.out, ← r'.fact.out]
    exact (vecTranslate ρ hn).toLinearEquiv.finrank_eq
  let j : C(fixedSubMulAction H' M × ioo, fixedSubMulAction H M × ioo) :=
    (fixTranslate M hn : C(_, _)).prodMap (ContinuousMap.id _)
  have hj : IsOpenEmbedding j := (fixTranslate M hn).isOpenEmbedding.prodMap IsOpenEmbedding.id
  let L : fixedVec ρ H ≃ₜ fixedVec ρ H' := (vecTranslate ρ hn).symm.toHomeomorph
  have hL0 : L 0 = 0 := (vecTranslate ρ hn).symm.map_zero
  obtain ⟨η, hη, h⟩ := exists_sign_localDegree_comap hm r'.oP r.oP r.oV r'.oV r.finrank_prod
    r'.finrank_prod r.fact.out r'.fact.out hj L
  have hs := r.sign_eq
  have hs' := r'.sign_eq
  refine ⟨r'.sign * η * r.sign, ?_, fun φ => ?_, ?_⟩
  · rcases hs with hs | hs <;> rcases hs' with hs' | hs' <;> rcases hη with rfl | rfl <;>
      simp [hs, hs']
  · -- the degree of `φ` is the local degree of the homotopy from a constant map
    obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := fixedSubMulAction H M)
    let y₀ := φ x₀
    let F : C(fixedSubMulAction H M × I, fixedVec ρ H) :=
      ⟨fun p => (1 - (p.2 : ℝ)) • (y₀ : fixedVec ρ H) + (p.2 : ℝ) • (φ p.1 : fixedVec ρ H), by
        fun_prop⟩
    let F' : C(fixedSubMulAction H' M × I, fixedVec ρ H') :=
      ((L : C(_, _)).comp F).comp ((fixTranslate M hn : C(_, _)).prodMap (ContinuousMap.id _))
    have h₁ := r.exists_sign.choose_spec.2 (ContinuousMap.const _ y₀) φ F
      (fun x => by simp [F]) (fun x => by simp [F])
    have h₂ := r'.exists_sign.choose_spec.2 (translateMap hn (ContinuousMap.const _ y₀))
      (translateMap hn φ) F' (fun x => by
        change (vecTranslate ρ hn).symm ((1 - (0 : ℝ)) • (y₀ : fixedVec ρ H) + (0 : ℝ) • _) = _
        rw [sub_zero, one_smul, zero_smul, add_zero]
        rfl) (fun x => by
        change (vecTranslate ρ hn).symm ((1 - (1 : ℝ)) • _ + (1 : ℝ) • _) = _
        rw [sub_self, one_smul, zero_smul, zero_add]
        rfl)
    have hc {H : Subgroup G} (r : FixedRow ρ M H) (y : sphere (0 : fixedVec ρ H) 1) :
        r.o.degree r.oS r.finrank_eq (ContinuousMap.const _ y) = 0 :=
      degree_comp_eq_zero_of_hasCoveringDimLE (X := Unit) r.o r.finrank_eq r.oS
        (n := 0) (hasCoveringDimLE_zero_of_subsingleton _) (Nat.succ_pos _)
        (ContinuousMap.const _ y) (ContinuousMap.const _ ())
    have hc' : translateMap hn (ContinuousMap.const (fixedSubMulAction H M) y₀) =
      ContinuousMap.const _ (translateMap hn (ContinuousMap.const _ y₀)
        ((fixTranslate M hn).symm x₀)) := rfl
    rw [hc, sub_zero] at h₁
    rw [hc', hc, sub_zero] at h₂
    have h₃ := h (k := ContinuousMap.id _) IsOpenEmbedding.id (k' := ContinuousMap.id _)
      IsOpenEmbedding.id hj rfl (F.comp ⟨cylι _, continuous_cylι _⟩) 0 fun x _ =>
        ((fixTranslate M hn).surjective.prodMap Function.surjective_id) x
    have h₄ : r'.oP.comap (j := ContinuousMap.id _) IsOpenEmbedding.id = r'.oP := r'.oP.comap_id
    have h₅ : r.oP.comap (j := ContinuousMap.id _) IsOpenEmbedding.id = r.oP := r.oP.comap_id
    rw [h₄, h₅, hL0, h₁] at h₃
    have h₆ := h₂.symm.trans h₃
    change r'.sign * _ = η * (r.sign * _) at h₆
    rcases hs' with hs' | hs' <;> rw [hs'] at h₆ ⊢ <;> linarith
  · intro T _ _ _ K a τ D g g' hg hg' hgg
    subst hgg
    let _ := r.chart τ hg
    let _ := r'.chart τ hg'
    have hfix (t : T) : t ∈ τ.fixAt H' g' ↔ t ∈ τ.fixAt H (n * g') := by
      refine forall_congr' fun k => ?_
      have : g' * k * g'⁻¹ ∈ H' ↔ n * g' * k * (n * g')⁻¹ ∈ H := by
        rw [hn]
        simp only [mul_assoc, mul_inv_rev]
      exact imp_congr this Iff.rfl
    let i : τ.fixAt H' g' × ℝ ≃ₜ τ.fixAt H (n * g') × ℝ :=
      ((Homeomorph.refl T).subtype hfix).prodCongr (Homeomorph.refl ℝ)
    have h₁ := h (τ.isOpenEmbedding_cyl hg) (τ.isOpenEmbedding_cyl hg') (i := (i : C(_, _)))
      i.isOpenEmbedding (by
        ext x : 1
        exact Prod.ext (Subtype.ext (mul_smul n g' _).symm) rfl)
      (D.std hg (ContinuousMap.id _)) 0 fun x _ => by
        obtain ⟨y, hy⟩ := i.surjective x
        exact ⟨y, hy⟩
    have h₂ : ((L : C(fixedVec ρ H, fixedVec ρ H')).comp (D.std hg (ContinuousMap.id _))).comp
        (i : C(_, _)) = D.std hg' (ContinuousMap.id _) := by
      ext x : 2
      change ρ n⁻¹ (ρ (n * g') _) = ρ g' _
      rw [← rep_mul_apply, inv_mul_cancel_left]
      rfl
    rw [h₂, hL0] at h₁
    change r'.sign * (r'.oP.comap (τ.isOpenEmbedding_cyl hg')).localDegree r'.oV r'.finrank_prod
      (D.std hg' (ContinuousMap.id _)) 0 = r'.sign * η * r.sign * (r.sign *
        (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod
          (D.std hg (ContinuousMap.id _)) 0)
    rw [h₁]
    rcases hs with hs | hs <;> rw [hs] <;> ring

/-- **The coefficients of concordant rows.** The coefficient of the point `n g' a` in the row `H` is
the coefficient of the point `g' a` in the row `H' = n⁻¹ H n`. In particular the coefficient of
`g a` in the row `H` is the coefficient of `a` in the row `g⁻¹ H g`. -/
theorem coeff_translate {r : FixedRow ρ M H} {r' : FixedRow ρ M H'}
    {hn : ∀ x, x ∈ H' ↔ n * x * n⁻¹ ∈ H} (hc : r.Concordant r' hn) {T : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] {K : Subgroup G} {a : M}
    {τ : LinearTube M T K a} (D : NormalModel τ ρ) {g g' : G} (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K)
    (hg' : ∀ h ∈ H', g'⁻¹ * h * g' ∈ K) (hgg : g = n * g') : r'.coeff D hg' = r.coeff D hg := by
  obtain ⟨ε, -, h₁, h₂⟩ := r.exists_sign_translate r' hn
  have := r.connectedSpace
  obtain ⟨φ, hφ⟩ := exists_degree_eq_one_or r.o r.oS r.finrank_eq finrank_euclideanSpace_fin
    r.fact.out (Nat.succ_pos _)
  have h₃ := (h₁ φ).symm.trans (hc φ)
  have hε : ε = 1 := by rcases hφ with hφ | hφ <;> rw [hφ] at h₃ <;> linarith
  rw [h₂ D hg hg' hgg, hε, one_mul]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {K : Subgroup G} {a : M} {τ : LinearTube M T K a}

/-- **The coefficient depends only on the coset.** -/
theorem coeff_mul_right (r : FixedRow ρ M H) (D : NormalModel τ ρ) {g g' : G}
    (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K) (hg' : ∀ h ∈ H, g'⁻¹ * h * g' ∈ K) (hk : g⁻¹ * g' ∈ K) :
    r.coeff D hg' = r.coeff D hg := by
  obtain ⟨k, rfl⟩ : ∃ k : K, g' = g * k := ⟨⟨_, hk⟩, (mul_inv_cancel_left _ _).symm⟩
  let _ := r.chart τ hg
  let _ := r.chart τ hg'
  have hfix (t : T) : t ∈ τ.fixAt H (g * k) ↔ τ.rep k t ∈ τ.fixAt H g := by
    rw [← τ.smul_e_mem_iff hg', ← τ.smul_e_mem_iff hg, τ.apply_smul, mul_smul]
  let i : τ.fixAt H (g * k) × ℝ ≃ₜ τ.fixAt H g × ℝ :=
    ((τ.rep k).toHomeomorph.subtype hfix).prodCongr (Homeomorph.refl ℝ)
  have h₁ : (r.oP.comap (τ.isOpenEmbedding_cyl hg)).comap i.isOpenEmbedding =
      r.oP.comap (τ.isOpenEmbedding_cyl hg') :=
    r.oP.comap_comap_of_comp_eq _ _ _ (funext fun x => Prod.ext (Subtype.ext (by
      change g • τ.e (τ.rep k x.1) = (g * k : G) • τ.e x.1
      rw [τ.apply_smul, mul_smul])) rfl)
  have h₂ : (D.std hg (ContinuousMap.id _)).comp (i : C(_, _)) =
      D.std hg' (ContinuousMap.id _) := by
    ext x : 2
    change ρ g (D.A (τ.proj (τ.rep k x.1), x.2) + D.c (τ.rep k x.1)) =
      ρ (g * k) (D.A (τ.proj x.1, x.2) + D.c x.1)
    rw [τ.proj_rep, D.c_smul, rep_mul_apply, map_add (ρ k), (D.A _).2 k k.2]
  change r.sign * (r.oP.comap (τ.isOpenEmbedding_cyl hg')).localDegree r.oV r.finrank_prod
    (D.std hg' (ContinuousMap.id _)) 0 = r.sign * (r.oP.comap
      (τ.isOpenEmbedding_cyl hg)).localDegree r.oV r.finrank_prod (D.std hg (ContinuousMap.id _)) 0
  rw [← h₁, ← h₂]
  have h₃ := (r.oP.comap (τ.isOpenEmbedding_cyl hg)).localDegree_comap_comp r.oV
    r.finrank_prod r.fact.out
    (j := (i : C(τ.fixAt H (g * k) × ℝ, τ.fixAt H g × ℝ))) i.isOpenEmbedding
    (D.std hg (ContinuousMap.id _)) (y := 0) fun x _ => by
      obtain ⟨y, hy⟩ := i.surjective x
      exact ⟨y, hy⟩
  exact congrArg _ h₃

/-- The orientations of a row are concordant with the action of the normalizer of `H` (Kushkuley and
Balanov, p. 44): the elements of `N(H)` preserve the degrees of the maps from `M^H` to the unit
sphere of `V^H`. -/
def NormalizerConcordant (r : FixedRow ρ M H) : Prop :=
  ∀ (n : G) (hn : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H), r.Concordant r hn

/-- The homeomorphism of the unit sphere of `V^H` given by an element of the normalizer. -/
def sphereTranslate (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (hn : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H) :
    sphere (0 : fixedVec ρ H) 1 ≃ₜ sphere (0 : fixedVec ρ H) 1 :=
  (vecTranslate ρ hn).toHomeomorph.subtype fun x => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact ((vecTranslate ρ hn).norm_map x).symm ▸ Iff.rfl

/-- The orientations of a row are concordant with the action of the normalizer of `H` if each
element of `N(H)` acts on `M^H` and on the unit sphere of `V^H` by homeomorphisms of the same
degree. -/
theorem normalizerConcordant_of_degree_eq (r : FixedRow ρ M H)
    (h : ∀ (n : G) (hn : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H),
      r.o.degree r.o r.finrank_eq (fixTranslate M hn) =
        r.oS.degree r.oS finrank_euclideanSpace_fin (sphereTranslate ρ hn)) :
    r.NormalizerConcordant := by
  intro n hn φ
  have := r.connectedSpace
  have : ConnectedSpace (sphere (0 : fixedVec ρ H) 1) :=
    BoundaryDegree.connectedSpace_sphere (m := r.m)
  have h₁ : translateMap hn φ = ((sphereTranslate ρ hn).symm : C(_, _)).comp
      (φ.comp (fixTranslate M hn : C(_, _))) := rfl
  let L := sphereTranslate ρ hn
  have hs := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := r.m + 1)
  let S := sphere (0 : fixedVec ρ H) 1
  have h₂ : r.oS.degree r.oS hs (L.symm : C(S, S)) * r.oS.degree r.oS hs (L : C(S, S)) = 1 := by
    rw [← r.oS.degree_comp r.oS r.oS hs hs hs L.symm.isProperMap L.isProperMap]
    have h₃ : (L.symm : C(S, S)).comp (L : C(S, S)) = ContinuousMap.id _ := by
      ext1 x
      exact L.symm_apply_apply x
    rw [h₃, r.oS.degree_id]
  rw [h₁, r.o.degree_comp r.oS r.oS r.finrank_eq hs hs L.symm.isProperMap
    (ContinuousMap.continuous _).isProperMap, r.o.degree_comp r.o r.oS r.finrank_eq r.finrank_eq hs
    φ.continuous.isProperMap (fixTranslate M hn).isProperMap, h n hn]
  linear_combination r.o.degree r.oS r.finrank_eq φ * h₂

/-- **Orbits whose `H`-fixed points form one orbit of the normalizer.** If the orientations of the
row are concordant with the action of `N(H)`, the coefficient of such an orbit is the product of the
number of its `H`-fixed points and of the coefficient of one of them. -/
theorem orbitCoeff_eq_card_mul [Finite G] (r : FixedRow ρ M H) (hr : r.NormalizerConcordant)
    (D : NormalModel τ ρ) {g : G} (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ K)
    (h : ∀ g' : G, (∀ h ∈ H, g'⁻¹ * h * g' ∈ K) →
      ∃ n ∈ Subgroup.normalizer (H : Set G), ∃ k ∈ K, g' = n * g * k) :
    r.orbitCoeff D =
      Nat.card {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} * r.coeff D hg := by
  let _ := Fintype.ofFinite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
  have h₁ (q : {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}) :
      r.coeff D q.2 = r.coeff D hg := by
    obtain ⟨n, hn, k, hk, hq⟩ := h _ q.2
    have hn' : ∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H := fun x => Subgroup.mem_normalizer_iff.mp hn x
    have hng : ∀ h ∈ H, (n * g)⁻¹ * h * (n * g) ∈ K := fun x hx => by
      have h₂ := hg (n⁻¹ * x * n) ((hn' _).mpr (by simpa [mul_assoc] using hx))
      simpa [mul_assoc] using h₂
    rw [coeff_translate (hr n hn') D hng hg rfl]
    exact r.coeff_mul_right D hng q.2 (by rw [hq, inv_mul_cancel_left]; exact hk)
  rw [orbitCoeff, Finset.sum_congr rfl fun q _ => h₁ q, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  congr!

/-- An orbit without `H`-fixed points has the coefficient zero in the row `H`. -/
theorem orbitCoeff_eq_zero [Finite G] (r : FixedRow ρ M H) (D : NormalModel τ ρ)
    (h : ∀ g : G, ¬ ∀ h ∈ H, g⁻¹ * h * g ∈ K) : r.orbitCoeff D = 0 := by
  have : IsEmpty {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K} := ⟨fun q => h _ q.2⟩
  rw [orbitCoeff]
  exact Finset.sum_of_isEmpty _

end FixedRow

end TopComb.OrbitDegree
