module

public import TopComb.Index.OrbitDegreeCompact.MaximalTorusDegree
public import TopComb.Index.OrbitDegreeMaximalRank.AdmissibleInduction

/-!
# Degrees of admissible maps on the fixed sets of the groups above a torus

Let a compact Lie group `G` act on `M` and by linear isometries on `V`, and let `T` be a closed
subgroup, for example a maximal torus. The Weyl group `W(T)` acts on `M^T` and on `V^T`. The
restrictions to `M^T` of the `G`-equivariant maps from `M` to `V` take a point `x` to a vector which
is fixed by the isotropy group `G_x`. The maps from `M^T` to `V^T` with this property, which are
equivariant for `W(T)`, have a degree on `M^H` for each subgroup `H` which contains `T`.

* `TopComb.OrbitDegreeMaximalRank.isotropyVec`: the vectors of `V^T` fixed by `G_x`;
* `TopComb.OrbitDegreeMaximalRank.rowDeg`: the degree of an admissible map on `M^H`;
* `TopComb.OrbitDegreeMaximalRank.isotropyDepth`: a function on `M^T` which describes the strata.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TauCeti.HomologicalOrientation

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact EquivHopf

local notation "I" => unitInterval

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (T : Subgroup G)

/-! ### The subspaces -/

/-- The vectors of `V^T` which are fixed by the isotropy group of the point `x` of `M^T`. -/
def isotropyVec (x : fixedSubMulAction T M) : Submodule ℝ (fixedVec ρ T) :=
  (fixedVec ρ (stabilizer G (x : M))).comap (fixedVec ρ T).subtype

variable {ρ T}

omit [TopologicalSpace M] in
theorem le_stabilizer (x : fixedSubMulAction T M) : T ≤ stabilizer G (x : M) := fun g hg => x.2 g hg

omit [TopologicalSpace M] in
theorem mem_isotropyVec {x : fixedSubMulAction T M} {v : fixedVec ρ T} :
    v ∈ isotropyVec ρ T x ↔ ∀ g ∈ stabilizer G (x : M), ρ g v = v := Iff.rfl

theorem fixedVec_mono {H K : Subgroup G} (h : H ≤ K) : fixedVec ρ K ≤ fixedVec ρ H :=
  fun _ hv g hg => hv g (h hg)

omit [TopologicalSpace M] in
theorem finrank_isotropyVec (x : fixedSubMulAction T M) :
    finrank ℝ (isotropyVec ρ T x) = finrank ℝ (fixedVec ρ (stabilizer G (x : M))) :=
  (Submodule.comapSubtypeEquivOfLe (fixedVec_mono (le_stabilizer x))).finrank_eq

omit [TopologicalSpace M] in
theorem smul_mem_isotropyVec (γ : NormalizerQuotient T) (x : fixedSubMulAction T M)
    (v : fixedVec ρ T) (hv : v ∈ isotropyVec ρ T x) :
    weylIsometry T ρ γ v ∈ isotropyVec ρ T (γ • x) := by
  induction γ using QuotientGroup.induction_on with | H n =>
  intro g hg
  have h₁ : (n : G)⁻¹ * g * n ∈ stabilizer G (x : M) := by
    have h₂ : g • (n : G) • (x : M) = (n : G) • (x : M) := hg
    rw [mem_stabilizer_iff, mul_smul, mul_smul, h₂, inv_smul_smul]
  change ρ g (ρ n v) = ρ n v
  have h₂ : ρ ((n : G)⁻¹ * g * n) v = v := hv _ h₁
  conv_rhs => rw [← h₂]
  rw [← rep_mul_apply, ← rep_mul_apply]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The restriction to `M^T` of an equivariant map is admissible. -/
theorem isAdmissibleSphereMap_fixedMap {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) :
    IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) (fixedMap T φ hφ) where
  smul g x := isEquiv_fixedMap hφ g x
  mem x g hg := by
    have h₁ : g • (x : M) = x := hg
    change ρ g (φ x : V) = φ x
    rw [← hφ, h₁]

/-- Equivariant maps which are related on a set `N` are related on `N ∩ M^T` by an admissible
homotopy. -/
theorem admissibleRelated_fixedMap {φ ψ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ)
    (hψ : IsEquiv ρ ψ) {N : Set M} (h : Related ρ N φ ψ) :
    AdmissibleRelated (weylIsometry T ρ) (isotropyVec ρ T) (Subtype.val ⁻¹' N) (fixedMap T φ hφ)
      (fixedMap T ψ hψ) := by
  obtain ⟨F, hF, h0, h1, hFN⟩ := h
  refine ⟨fixedHomotopy T F hF, ⟨fun g x s => ?_, fun x s g hg => ?_⟩,
    fun x => Subtype.ext (h0 x), fun x => Subtype.ext (h1 x), fun x hx s h => ?_⟩
  · induction g using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (hF n x s)
  · have h₁ : g • (x : M) = x := hg
    change ρ g (F (x, s)) = F (x, s)
    rw [← hF, h₁]
  · exact hFN x hx s (congrArg Subtype.val h)

/-! ### The degrees -/

variable {H : Subgroup G}

/-- The inclusion of `M^H` into `M^T` for `T ≤ H`. -/
def fixedInclusion (hTH : T ≤ H) : C(fixedSubMulAction H M, fixedSubMulAction T M) :=
  ⟨fun x => ⟨x, fun g hg => x.2 g (hTH hg)⟩, by fun_prop⟩

/-- The restriction of an admissible homotopy to the points fixed by a group `H ≥ T`. -/
def rowHomotopy (hTH : T ≤ H) (F : C(fixedSubMulAction T M × I, fixedVec ρ T))
    (hF : IsAdmissible (weylIsometry T ρ) (isotropyVec ρ T) F) :
    C(fixedSubMulAction H M × I, fixedVec ρ H) where
  toFun p := ⟨F (fixedInclusion hTH p.1, p.2), fun h hh => hF.mem _ _ h (p.1.2 h hh)⟩
  continuous_toFun := by fun_prop

/-- The restriction of an admissible map to the points fixed by a group `H ≥ T`. -/
def rowMap (hTH : T ≤ H) (ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ) :
    C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1) where
  toFun x := ⟨⟨(ψ (fixedInclusion hTH x) : fixedVec ρ T), fun h hh => hψ.mem _ h (x.2 h hh)⟩, by
    rw [mem_sphere_zero_iff_norm]
    exact mem_sphere_zero_iff_norm.mp (ψ (fixedInclusion hTH x)).2⟩
  continuous_toFun := by fun_prop

variable [T2Space M]

/-- **The degree of an admissible map** on the points fixed by a group `H ≥ T`. -/
def rowDeg (r : FixedRow ρ M H) (hTH : T ≤ H)
    (ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ) : ℤ :=
  r.o.degree r.oS r.finrank_eq (rowMap hTH ψ hψ)

/-- The degree of the restriction of an equivariant map. -/
theorem rowDeg_fixedMap (r : FixedRow ρ M H) (hTH : T ≤ H) {φ : C(M, sphere (0 : V) 1)}
    (hφ : IsEquiv ρ φ) :
    rowDeg r hTH (fixedMap T φ hφ) (isAdmissibleSphereMap_fixedMap hφ) = r.deg φ hφ := rfl

variable [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V]

/-- The difference of the degrees of the ends of an admissible homotopy is the local degree at the
origin, up to the sign of the row. -/
theorem sign_mul_localDegree_rowHomotopy (r : FixedRow ρ M H) (hTH : T ≤ H)
    {φ ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
    (hφ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) φ)
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ)
    (F : C(fixedSubMulAction T M × I, fixedVec ρ T))
    (hF : IsAdmissible (weylIsometry T ρ) (isotropyVec ρ T) F) (h0 : ∀ x, F (x, 0) = φ x)
    (h1 : ∀ x, F (x, 1) = ψ x) :
    r.sign * r.oP.localDegree r.oV r.finrank_prod
      ((rowHomotopy hTH F hF).comp ⟨cylι _, continuous_cylι _⟩) 0 =
      rowDeg r hTH ψ hψ - rowDeg r hTH φ hφ := by
  have h := r.exists_sign.choose_spec.2 (rowMap hTH φ hφ) (rowMap hTH ψ hψ) (rowHomotopy hTH F hF)
    (fun x => Subtype.ext (congrArg (fun v : fixedVec ρ T => (v : V)) (h0 (fixedInclusion hTH x))))
    fun x => Subtype.ext (congrArg (fun v : fixedVec ρ T => (v : V)) (h1 (fixedInclusion hTH x)))
  rw [h]
  change r.sign * (r.sign * (rowDeg r hTH ψ hψ - rowDeg r hTH φ hφ)) = _
  rcases r.sign_eq with h | h <;> rw [h] <;> ring

/-- Admissible maps which are the ends of an admissible homotopy without zeros have the same
degrees. -/
theorem rowDeg_eq_of_related (r : FixedRow ρ M H) (hTH : T ≤ H)
    {φ ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
    (hφ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) φ)
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ)
    (h : AdmissibleRelated (weylIsometry T ρ) (isotropyVec ρ T) univ φ ψ) :
    rowDeg r hTH ψ hψ = rowDeg r hTH φ hφ := by
  obtain ⟨F, hF, h0, h1, hz⟩ := h
  have h := sign_mul_localDegree_rowHomotopy r hTH hφ hψ F hF h0 h1
  rw [r.oP.localDegree_eq_zero_of_notMem_range r.oV r.finrank_prod r.fact.out, mul_zero] at h
  · omega
  · rintro ⟨x, hx⟩
    exact hz (fixedInclusion hTH x.1) (mem_univ _) _
      (Subtype.ext (congrArg (fun v : fixedVec ρ H => (v : V)) hx))

/-! ### The strata -/

variable (T) in
omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
/-- The number of the isotropy groups on `M^T` which are contained in the isotropy group of `x`. -/
def isotropyDepth (x : fixedSubMulAction T M) : ℕ :=
  {L ∈ stabilizer G '' (fixedSubMulAction T M : Set M) | L ≤ stabilizer G (x : M)}.ncard

section Depth

variable (hf : (stabilizer G '' (fixedSubMulAction T M : Set M)).Finite)

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
include hf in
theorem isotropyDepth_le (x : fixedSubMulAction T M) :
    isotropyDepth T x ≤ (stabilizer G '' (fixedSubMulAction T M : Set M)).ncard :=
  ncard_le_ncard (sep_subset _ _) hf

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
include hf in
/-- Along points with smaller isotropy groups the function decreases strictly. -/
theorem isotropyDepth_le_iff {x y : fixedSubMulAction T M}
    (h : stabilizer G (y : M) ≤ stabilizer G (x : M)) :
    isotropyDepth T x ≤ isotropyDepth T y ↔ stabilizer G (x : M) ≤ stabilizer G (y : M) := by
  constructor
  · intro hc
    have h₁ := eq_of_subset_of_ncard_le
      (s := {L ∈ stabilizer G '' (fixedSubMulAction T M : Set M) | L ≤ stabilizer G (y : M)})
      (t := {L ∈ stabilizer G '' (fixedSubMulAction T M : Set M) | L ≤ stabilizer G (x : M)})
      (fun L hL => ⟨hL.1, hL.2.trans h⟩) hc (hf.subset (sep_subset _ _))
    have h₂ : stabilizer G (x : M) ∈
        {L ∈ stabilizer G '' (fixedSubMulAction T M : Set M) | L ≤ stabilizer G (x : M)} :=
      ⟨⟨x, x.2, rfl⟩, le_rfl⟩
    exact (h₁.ge h₂).2
  · exact fun hle => ncard_le_ncard (fun L hL => ⟨hL.1, hL.2.trans hle⟩)
      (hf.subset (sep_subset _ _))

omit [CompactSpace M] in
include hf in
theorem isClosed_le_isotropyDepth (j : ℕ) :
    IsClosed {x : fixedSubMulAction T M | j ≤ isotropyDepth T x} := by
  have h : {x : fixedSubMulAction T M | j ≤ isotropyDepth T x} =
      ⋃ A ∈ {A ∈ 𝒫 (stabilizer G '' (fixedSubMulAction T M : Set M)) | j ≤ A.ncard},
        {x : fixedSubMulAction T M | (x : M) ∈ ⋂ L ∈ A, (fixedSubMulAction L M : Set M)} := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · exact fun hx => ⟨_, ⟨sep_subset _ _, hx⟩, mem_iInter₂.mpr fun L hL g hg => hL.2 hg⟩
    · rintro ⟨A, ⟨hA, hj⟩, hx⟩
      exact hj.trans (ncard_le_ncard (fun L hL => ⟨hA hL, fun g hg => mem_iInter₂.mp hx L hL g hg⟩)
        (hf.subset (sep_subset _ _)))
  rw [h]
  refine (hf.finite_subsets.subset (sep_subset _ _)).isClosed_biUnion fun A _ => ?_
  exact (isClosed_biInter fun L _ => isClosed_fixedSet L).preimage continuous_subtype_val

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
theorem isotropyDepth_smul (γ : NormalizerQuotient T) (x : fixedSubMulAction T M) :
    isotropyDepth T (γ • x) = isotropyDepth T x := by
  induction γ using QuotientGroup.induction_on with | H n =>
  have hinj := Subgroup.map_injective (f := (MulAut.conj (n : G)).toMonoidHom)
    (MulAut.conj (n : G)).injective
  rw [isotropyDepth, isotropyDepth]
  refine Eq.trans ?_ (ncard_image_of_injective _ hinj)
  congr 1
  have hx : stabilizer G (((n : NormalizerQuotient T) • x : fixedSubMulAction T M) : M) =
      (stabilizer G (x : M)).map (MulAut.conj (n : G)).toMonoidHom :=
    stabilizer_smul_eq_stabilizer_map_conj (n : G) (x : M)
  ext L
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hL⟩
    have h₁ : stabilizer G y = (stabilizer G ((n : G)⁻¹ • y)).map
        (MulAut.conj (n : G)).toMonoidHom := by
      rw [← stabilizer_smul_eq_stabilizer_map_conj, smul_inv_smul]
    have h₂ := (((n⁻¹ : Subgroup.normalizer (T : Set G)) : NormalizerQuotient T) •
      (⟨y, hy⟩ : fixedSubMulAction T M)).2
    refine ⟨stabilizer G ((n : G)⁻¹ • y), ⟨⟨_, h₂, rfl⟩, ?_⟩, h₁.symm⟩
    change stabilizer G y ≤ _ at hL
    rw [h₁, hx] at hL
    exact (Subgroup.map_le_map_iff_of_injective (MulAut.conj (n : G)).injective).mp hL
  · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hL⟩, rfl⟩
    refine ⟨⟨(n : G) • y, ((n : NormalizerQuotient T) • (⟨y, hy⟩ : fixedSubMulAction T M)).2,
      stabilizer_smul_eq_stabilizer_map_conj (n : G) y⟩, ?_⟩
    rw [hx]
    exact Subgroup.map_mono hL

end Depth

end TopComb.OrbitDegreeMaximalRank
