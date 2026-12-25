module

public import TopComb.Index.OrbitDegreeMaximalRank.RestrictedModel

/-!
# The change of the degrees on all fixed sets of maximal rank

Let a compact Lie group `G` act on `M` and by linear isometries on `V`, let `T` be a closed
subgroup, for example a maximal torus, and let `a` be a point of `M^T` with the isotropy group `K`.
A homotopy in standard form near the orbit of `a` between admissible maps from `M^T` to the unit
sphere of `V^T` changes the degrees on `M^H`, for all groups `H ≥ T` at once, by the products of one
integer and of the sums of the coefficients of the points of `G / K` which are fixed by `H`.

* `TopComb.OrbitDegreeMaximalRank.fixedCosetCoeff`: the sum over the fixed points of `G / K`;
* `TopComb.OrbitDegreeMaximalRank.exists_rowDeg_sub_eq_mul`: the change of the degrees.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TauCeti.HomologicalOrientation

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact EquivHopf

local notation "I" => unitInterval

variable {G : Type*} [Group G] {M V S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {H K : Subgroup G}

/-- **The sum of the coefficients over the fixed points of `G / K`** in the degree on the `H`-fixed
points: the sum over the cosets `g K` which are fixed by `H` of the coefficients of the points
`g a`. The set of these cosets is finite if `H` is closed with finite Weyl group; the sum is set to
be zero if infinitely many coefficients are different from zero. -/
def fixedCosetCoeff (r : FixedRow ρ M H) {a : M} {τ : LinearTube M S K a} (D : NormalModel τ ρ) :
    ℤ :=
  ∑ᶠ q : {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}, r.coeff D q.2

/-- For a finite group this is the coefficient of the orbit. -/
theorem fixedCosetCoeff_eq_orbitCoeff [Finite G] (r : FixedRow ρ M H) {a : M}
    {τ : LinearTube M S K a} (D : NormalModel τ ρ) : fixedCosetCoeff r D = r.orbitCoeff D := by
  classical
  let _ := Fintype.ofFinite {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
  exact finsum_eq_sum_of_fintype _

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The coset of `g` is fixed by `H` if and only if `g⁻¹ H g ≤ K`. -/
theorem out_conj_mem_iff (q : G ⧸ K) :
    (∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K) ↔ ∀ h ∈ H, h • q = q := by
  conv_rhs => rw [← Quotient.out_eq' q]
  refine forall₂_congr fun h _ => ?_
  change _ ↔ ((h * q.out : G) : G ⧸ K) = (q.out : G ⧸ K)
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

variable {T : Subgroup G} {a : fixedSubMulAction T M}
  {τ : LinearTube M S (stabilizer G (a : M)) (a : M)}

/-- **The change of the degrees under a homotopy in standard form.** Let the points of `G / K` which
are fixed by `T` form a finite set and one orbit of the normalizer of `T`, where `K` is the isotropy
group of `a`. For each map `b` with a compact set of zeros there is an integer `c` such that a
homotopy in standard form with the map `b` changes the degree on the `H`-fixed points, for all
groups `H ≥ T`, by the product of `c` and of the sum of the coefficients over the `H`-fixed points
of `G / K`. -/
theorem exists_rowDeg_sub_eq_mul (hτ : IsFixedTube τ) (D : NormalModel τ ρ)
    (hfin : {q : G ⧸ stabilizer G (a : M) | ∀ h ∈ T, h • q = q}.Finite)
    (hn : ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ stabilizer G (a : M)) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ stabilizer G (a : M)) = g)
    (b : C(fixDirections τ × ℝ, fixDirections τ × ℝ)) (hb : IsCompact (b ⁻¹' {0})) :
    ∃ c : ℤ, ∀ (ψ ψ' : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
      (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ)
      (hψ' : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ'),
      StandardHomotopy (fixedModel hτ D) b ψ ψ' →
        ∀ (H : Subgroup G) (hTH : T ≤ H) (r : FixedRow ρ M H),
          rowDeg r hTH ψ hψ - rowDeg r hTH ψ' hψ' = c * fixedCosetCoeff r D := by
  classical
  let K := stabilizer G (a : M)
  -- the map `b` on the directions of the chart of `M`
  let j : (fixDirections τ × ℝ) ≃L[ℝ] (τ.fix × ℝ) :=
    (fixEquiv τ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let f : C(τ.fix × ℝ, τ.fix × ℝ) := ⟨fun x => j (b (j.symm x)), by fun_prop⟩
  have hf0 (x) : f x = 0 ↔ b (j.symm x) = 0 := map_eq_zero_iff _ j.injective
  have hf : IsCompact (f ⁻¹' {0}) := by
    have h : f ⁻¹' {0} = j '' (b ⁻¹' {0}) := by
      ext x
      obtain ⟨y, rfl⟩ := j.surjective x
      rw [j.injective.mem_set_image, mem_preimage, mem_singleton_iff, hf0, j.symm_apply_apply]
      rfl
    rw [h]
    exact hb.image j.continuous
  obtain ⟨s⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := τ.fix × ℝ)
    (E := τ.fix × ℝ) (d := finrank ℝ (τ.fix × ℝ)) rfl
  refine ⟨-s.localDegree s rfl f 0, ?_⟩
  rintro ψ ψ' hψ hψ' ⟨Φ, hΦ, hΦ0, hΦ1, hz, O, hO, hΦO, hbO, hstd⟩ H hTH r
  -- the points of `G / K` which are fixed by `H`
  let Q := {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
  have hQT (q : Q) : ∀ h ∈ T, h • q.1 = q.1 := fun h hh =>
    (out_conj_mem_iff q.1).mp q.2 h (hTH hh)
  have : Finite Q := (hfin.subset (t := {q : G ⧸ K | ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K})
    fun q hq => hQT ⟨q, hq⟩).to_subtype
  let _ := Fintype.ofFinite Q
  -- representatives in the normalizer of `T`
  have hrep (q : Q) : ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = q.1 := by
    obtain ⟨n, hn₁, hn₂⟩ := hn q.1.out fun x hx => q.2 x (hTH hx)
    exact ⟨n, hn₁, hn₂.trans (Quotient.out_eq' q.1)⟩
  choose n hnT hnq using hrep
  have hnk (q : Q) : q.1.out⁻¹ * n q ∈ K :=
    QuotientGroup.eq.mp ((Quotient.out_eq' q.1).trans (hnq q).symm)
  have hnH (q : Q) : ∀ h ∈ H, (n q)⁻¹ * h * n q ∈ K := fun h hh => by
    have h₁ := mul_mem (mul_mem (inv_mem (hnk q)) (q.2 h hh)) (hnk q)
    simpa [mul_assoc] using h₁
  let _ (q : Q) := r.chart τ (hnH q)
  let F := rowHomotopy hTH Φ hΦ
  let F' := F.comp ⟨cylι _, continuous_cylι _⟩
  have hF (x : fixedSubMulAction H M) (t : I) :
      ((F (x, t) : fixedVec ρ H) : V) = Φ (fixedInclusion hTH x, t) := rfl
  have hF0 (x : fixedSubMulAction H M) (t : I) (h : F (x, t) = 0) :
      Φ (fixedInclusion hTH x, t) = 0 :=
    Subtype.ext (congrArg (fun v : fixedVec ρ H => (v : V)) h)
  have hK : IsCompact (F' ⁻¹' {0}) := by
    have h₁ : IsCompact (F ⁻¹' {0}) := (isClosed_singleton.preimage F.continuous).isCompact
    refine ((isOpenEmbedding_cylι _).isInducing.isCompact_preimage_iff ?_).mpr h₁
    rintro ⟨x, t⟩ hx
    have hx' := hF0 x t hx
    refine (mem_range_cylι _).mpr ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [show t = 0 from Subtype.ext h', hΦ0] at hx'
      exact ne_zero_of_mem_unit_sphere _ hx'
    · rw [show t = 1 from Subtype.ext h', hΦ1] at hx'
      exact ne_zero_of_mem_unit_sphere _ hx'
  -- the elements of the normalizer map `M^T` to itself
  have hnM {m : G} (hm : m ∈ Subgroup.normalizer (T : Set G)) {y : M}
      (hy : m • y ∈ fixedSubMulAction T M) : y ∈ fixedSubMulAction T M := fun h hh => by
    have h₁ := hy (m * h * m⁻¹) ((Subgroup.mem_normalizer_iff.mp hm h).mp hh)
    rw [mul_smul, mul_smul, inv_smul_smul] at h₁
    exact smul_left_cancel m h₁
  have hu (x) (hx : x ∈ F' ⁻¹' {0}) : ∃! q : Q, x ∈ range (τ.cyl (hnH q)) := by
    obtain ⟨y, t⟩ := x
    obtain ⟨γ, u, hy⟩ := hz _ _ (hF0 y _ hx)
    induction γ using QuotientGroup.induction_on with | H m =>
    have hy₁ : (y : M) = (m : G) • τ.e (u : τ.fixAt T 1) := congrArg Subtype.val hy
    have hus : stabilizer G (τ.e (u : τ.fixAt T 1)) = K := stabilizer_e_of_mem_fix hτ u.2
    have hmH : ∀ h ∈ H, (m : G)⁻¹ * h * m ∈ K := fun h hh => by
      rw [← hus, mem_stabilizer_iff, mul_smul, mul_smul, ← hy₁, y.2 h hh, hy₁, inv_smul_smul]
    have hqm : ∀ h ∈ H, ((m : G) : G ⧸ K).out⁻¹ * h * ((m : G) : G ⧸ K).out ∈ K := by
      rw [out_conj_mem_iff]
      intro h hh
      change ((h * m : G) : G ⧸ K) = (m : G)
      rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
      exact hmH h hh
    let q : Q := ⟨((m : G) : G ⧸ K), hqm⟩
    have hy₂ : (y : M) = n q • τ.e (u : τ.fixAt T 1) := by
      have h₁ : (n q)⁻¹ * m ∈ stabilizer G (τ.e (u : τ.fixAt T 1)) := by
        rw [hus]
        exact QuotientGroup.eq.mp (hnq q)
      have h₂ : ((n q)⁻¹ * (m : G)) • τ.e (u : τ.fixAt T 1) = τ.e (u : τ.fixAt T 1) := h₁
      rw [hy₁]
      nth_rw 2 [← h₂]
      rw [smul_smul, mul_inv_cancel_left]
    refine ⟨q, ⟨(⟨u, (τ.smul_e_mem_iff (hnH q) _).mp (hy₂ ▸ y.2)⟩, ioo.param.symm t),
      Prod.ext (Subtype.ext hy₂.symm) (ioo.param.apply_symm_apply t)⟩, ?_⟩
    rintro q' ⟨⟨t', s'⟩, h'⟩
    have h₂ : n q' • τ.e t' = n q • τ.e (u : τ.fixAt T 1) :=
      (congrArg (fun p => (p.1 : M)) h').trans hy₂
    have h₃ : τ.e t' ∈ fixedSubMulAction T M :=
      hnM (hnT q') (h₂.trans hy₂.symm ▸ (fixedInclusion hTH y).2)
    refine Subtype.ext ((hnq q').symm.trans (Eq.trans ?_ (hnq q)))
    refine (QuotientGroup.eq.mpr (hτ.mem _ (mul_mem (inv_mem (hnT q')) (hnT q)) u t'
      ((mem_fixAt_one τ).mp u.1.2) h₃ ?_))
    rw [mul_smul, ← h₂, inv_smul_smul]
  have key : r.sign * r.oP.localDegree r.oV r.finrank_prod F' 0 =
      fixedCosetCoeff r D * s.localDegree s rfl f 0 := by
    rw [localDegree_eq_sum_open r.oP r.finrank_prod (fun q : Q => τ.isOpenEmbedding_cyl (hnH q))
      r.oV r.fact.out F' hK hu, Finset.mul_sum, fixedCosetCoeff, finsum_eq_sum_of_fintype,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    -- the point `n q • e t` belongs to `M^T`
    have hmem (p : τ.fixAt H (n q)) : (p : S) ∈ τ.fixAt T 1 := by
      rw [mem_fixAt_one]
      exact hnM (hnT q) fun h hh => (τ.smul_e_mem_iff (hnH q) p).mpr p.2 h (hTH hh)
    have hval (p : τ.fixAt H (n q) × ℝ) : ((F'.comp (τ.cyl (hnH q)) p : fixedVec ρ H) : V) =
        ρ (n q) (Φ ((fixedTube τ).e ⟨p.1, hmem p.1⟩, paramI p.2)) := by
      have h₁ := hΦ.smul (((⟨n q, hnT q⟩ : Subgroup.normalizer (T : Set G)) :
        NormalizerQuotient T)) ((fixedTube τ).e ⟨p.1, hmem p.1⟩) (paramI p.2)
      exact congrArg (fun v : fixedVec ρ T => (v : V)) h₁
    have hA (p : τ.fixAt H (n q) × ℝ) :
        (((fixedModel hτ D).A (b (proj (fixDirections τ) ⟨p.1, hmem p.1⟩, p.2)) : fixedVec ρ T) :
          V) + (fixedModel hτ D).c ⟨p.1, hmem p.1⟩ = D.A (f (τ.proj p.1, p.2)) + D.c p.1 := by
      have h₁ : f (τ.proj p.1, p.2) =
          j (b (proj (fixDirections τ) ⟨p.1, hmem p.1⟩, p.2)) := by
        have h₂ : (τ.proj p.1, p.2) = j (proj (fixDirections τ) ⟨p.1, hmem p.1⟩, p.2) :=
          Prod.ext (fixEquiv_proj (τ := τ) ⟨p.1, hmem p.1⟩).symm rfl
        rw [h₂]
        change j (b (j.symm (j _))) = _
        rw [j.symm_apply_apply]
      rw [h₁]
      rfl
    let O' : Set (τ.fixAt H (n q) × ℝ) := (fun p => ((⟨p.1, hmem p.1⟩ : τ.fixAt T 1), p.2)) ⁻¹' O
    have hk : (n q)⁻¹ * q.1.out ∈ K := by
      have h := inv_mem (hnk q)
      rwa [mul_inv_rev, inv_inv] at h
    rw [r.coeff_mul_right D (hnH q) q.2 hk]
    refine r.localDegree_comap_eq_coeff_mul D (hnH q) s rfl f hf (F'.comp (τ.cyl (hnH q)))
      (O := O') (hO.preimage (by fun_prop)) (fun p hp => hΦO _ _ (Subtype.ext ?_))
      (fun p hp => ?_) fun p hp => ?_
    · have h₁ := (hval p).symm.trans (congrArg Subtype.val hp)
      exact (map_eq_zero_iff _ (ρ (n q)).injective).mp h₁
    · obtain ⟨t, t'⟩ := p
      obtain ⟨h₁, h₂⟩ := D.apply_eq_zero (congrArg Subtype.val hp)
      have h₃ : b (j.symm (τ.proj t, t')) = 0 := (hf0 _).mp h₁
      have h₄ : (j.symm (τ.proj t, t')) = (⟨⟨t, hmem t⟩, h₂⟩, t') := by
        rw [j.symm_apply_eq]
        exact Prod.ext (τ.proj_coe ⟨t, h₂⟩) rfl
      rw [h₄] at h₃
      exact hbO _ _ h₃
    · obtain ⟨l, hl, he⟩ := hstd _ _ hp
      refine ⟨l, hl, Subtype.ext ?_⟩
      rw [hval, he, Submodule.coe_smul, map_smul, Submodule.coe_add, hA]
      rfl
  have h₁ := sign_mul_localDegree_rowHomotopy r hTH hψ hψ' Φ hΦ hΦ0 hΦ1
  rw [show (rowHomotopy hTH Φ hΦ).comp ⟨cylι _, continuous_cylι _⟩ = F' from rfl, key] at h₁
  linear_combination h₁

end TopComb.OrbitDegreeMaximalRank
