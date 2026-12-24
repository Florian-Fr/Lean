module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.EulerTorsion

/-!
# Vanishing of the localization by exhaustion

Let `h` be an additive stable equivariant homology theory, `S` a class of complex representations
closed under direct sums, and `E` a `G`-space with an invariant continuous function `v : E → [0, ∞[`
such that for each `n` there is a `G`-map `E → V`, with `V` in `S`, which has no zeros on
`{v ≤ n}`. Then `S⁻¹h_*(E⁺ ∧ X) = 0` for all `X`
(`StableHomologyTheory.IsEulerAcyclic.of_exhaustion`).

The proof decomposes `E` into the sets `C_m = {m ≤ v ≤ m + 1}`: up to homotopy the map from `E⁺ ∧ X`
to the mapping cone of `(⨆ {2k - 1 ≤ v ≤ 2k + 1})⁺ ∧ X → E⁺ ∧ X` factors through the mapping cone of
`(⨆ C_m)⁺ ∧ X → (⨆ {2k ≤ v ≤ 2k + 2})⁺ ∧ X`. This takes the place of the mapping telescope of the
sequence `{v ≤ n}` (compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 195).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u v w

namespace TopComb

open PointedGSpace

/-! ### Gluing along the slabs of a function -/

section Slabs

variable {G : Type v} [Group G] {E : Type u} [TopologicalSpace E] [MulAction G E]

/-- The invariant subspace `{l ≤ v ≤ r}` of an invariant function `v`. -/
def slab (v : E → ℝ) (hv : ∀ (g : G) e, v (g • e) = v e) (l r : ℝ) : SubMulAction G E where
  carrier := {e | l ≤ v e ∧ v e ≤ r}
  smul_mem' g e he := by
    change l ≤ v (g • e) ∧ v (g • e) ≤ r
    rwa [hv]

/-- **Gluing.** Maps `φ_m` on the sets `{m ≤ v ≤ m + 1} × Z`, `m ∈ ℕ`, which agree on the common
boundaries are the restrictions of a continuous map on `E × Z`. -/
theorem exists_glue_slabs {v : E → ℝ} (hvc : Continuous v) (hv0 : ∀ e, 0 ≤ v e)
    {hv : ∀ (g : G) e, v (g • e) = v e} {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (φ : ∀ m : ℕ, slab v hv m (m + 1) → Z → W)
    (hφ : ∀ m : ℕ, Continuous fun p : slab v hv m (m + 1) × Z ↦ φ m p.1 p.2)
    (h : ∀ (m : ℕ) (e : E) (h : e ∈ slab v hv m (m + 1))
      (h' : e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1)) z,
      φ m ⟨e, h⟩ z = φ (m + 1) ⟨e, h'⟩ z) :
    ∃ g : E × Z → W, Continuous g ∧ ∀ (m : ℕ) (e : slab v hv m (m + 1)) z, g (e, z) = φ m e z := by
  let g : E × Z → W := fun p ↦
    φ ⌊v p.1⌋₊ ⟨p.1, Nat.floor_le (hv0 _), (Nat.lt_floor_add_one _).le⟩ p.2
  have aux : ∀ {n m : ℕ} (_ : n = m) {e : E} (h : e ∈ slab v hv n (n + 1))
      (h' : e ∈ slab v hv m (m + 1)) z, φ n ⟨e, h⟩ z = φ m ⟨e, h'⟩ z := by
    rintro n _ rfl e h h' z
    rfl
  have hg : ∀ (m : ℕ) (e : slab v hv m (m + 1)) z, g (e, z) = φ m e z := by
    rintro m ⟨e, he⟩ z
    rcases he.2.eq_or_lt with h1 | h1
    · have h2 : ⌊v e⌋₊ = m + 1 := by
        rw [h1]
        exact_mod_cast Nat.floor_natCast (R := ℝ) (m + 1)
      have h3 : e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1) :=
        ⟨by rw [h1]; push_cast; exact le_rfl, by rw [h1]; push_cast; linarith⟩
      exact (aux h2 _ h3 z).trans (h m e he h3 z).symm
    · exact aux ((Nat.floor_eq_iff (hv0 e)).2 ⟨he.1, h1⟩) _ he z
  refine ⟨g, ?_, hg⟩
  have hlf : LocallyFinite fun m : ℕ ↦ {p : E × Z | p.1 ∈ slab v hv m (m + 1)} := fun p ↦ by
    refine ⟨{q | v q.1 < v p.1 + 1}, (isOpen_lt (hvc.comp continuous_fst)
      continuous_const).mem_nhds (by simp), (finite_le_nat ⌈v p.1 + 1⌉₊).subset ?_⟩
    rintro m ⟨q, hq, hq'⟩
    exact_mod_cast (hq.1.trans hq'.le).trans (Nat.le_ceil _)
  refine hlf.continuous (eq_univ_of_forall fun p ↦ mem_iUnion.2 ⟨⌊v p.1⌋₊,
    Nat.floor_le (hv0 _), (Nat.lt_floor_add_one _).le⟩) (fun m ↦ ?_) fun m ↦ ?_
  · exact (isClosed_le continuous_const (hvc.comp continuous_fst)).inter
      (isClosed_le (hvc.comp continuous_fst) continuous_const)
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((hφ m).comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      fun p ↦ p.2).prodMk (continuous_snd.comp continuous_subtype_val))).congr fun p ↦ ?_
    exact (hg m ⟨p.1.1, p.2⟩ p.1.2).symm

/-- The function on `{m ≤ v ≤ m + 1}` with values in `[0, 1]` which is `0` where `v` is the even
number among `m`, `m + 1`, and `1` where `v` is the odd one. -/
def zigzag (m : ℕ) (r : ℝ) : I :=
  if Even m then projIcc 0 1 zero_le_one (r - m) else projIcc 0 1 zero_le_one (m + 1 - r)

theorem continuous_zigzag (m : ℕ) : Continuous (zigzag m) := by
  by_cases h : Even m
  · exact (continuous_projIcc.comp (continuous_id.sub continuous_const)).congr
      fun _ ↦ (ite_eq_left h).symm
  · exact (continuous_projIcc.comp (continuous_const.sub continuous_id)).congr
      fun _ ↦ (ite_eq_right h).symm

theorem zigzag_right (m : ℕ) : zigzag m (m + 1) = if Even m then 1 else 0 := by
  unfold zigzag
  rw [add_sub_cancel_left, sub_self, projIcc_unit_one, projIcc_unit_zero]

theorem zigzag_left (m : ℕ) : zigzag m m = if Even m then 0 else 1 := by
  unfold zigzag
  rw [add_sub_cancel_left, sub_self, projIcc_unit_one, projIcc_unit_zero]

end Slabs

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C)
  {S : AddSubmonoid (ComplexRepClass G)}

section Exhaustion

variable {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] (v : E → ℝ)
  (hv : ∀ (g : G) e, v (g • e) = v e)

/-- The disjoint union of the sets `{l_k ≤ v ≤ r_k}`, `k ∈ ℕ`. -/
abbrev SlabSum (l r : ℕ → ℝ) : Type u := Σ k : ℕ, slab v hv (l k) (r k)

/-- The projection of the disjoint union of the sets `{l_k ≤ v ≤ r_k}` to `E`. -/
def slabProj (l r : ℕ → ℝ) : EquivariantMap G (SlabSum v hv l r) E :=
  ⟨⟨fun p ↦ p.2, continuous_sigma fun _ ↦ continuous_subtype_val⟩, fun _ _ ↦ rfl⟩

/-- The map between disjoint unions of slabs which is given by a map of the index sets. -/
def slabMap {l r l' r' : ℕ → ℝ} (j : ℕ → ℕ) (hl : ∀ m, l' (j m) ≤ l m) (hr : ∀ m, r m ≤ r' (j m)) :
    EquivariantMap G (SlabSum v hv l r) (SlabSum v hv l' r') :=
  ⟨⟨fun p ↦ ⟨j p.1, ⟨p.2, (hl _).trans p.2.2.1, p.2.2.2.trans (hr _)⟩⟩,
    continuous_sigma fun m ↦ by
      have h : Continuous fun e : slab v hv (l m) (r m) ↦
          (⟨e, (hl m).trans e.2.1, e.2.2.trans (hr m)⟩ : slab v hv (l' (j m)) (r' (j m))) :=
        continuous_subtype_val.subtype_mk _
      exact (@continuous_sigmaMk _ (fun k ↦ slab v hv (l' k) (r' k)) _ (j m)).comp h⟩,
    fun _ _ ↦ rfl⟩

omit [Finite G] [TopologicalSpace G] [TopologicalSpace E] [ContinuousSMul G E] in
theorem slabSum_ext {l r : ℕ → ℝ} {k k' : ℕ} (h : k = k') {e : E} (he : e ∈ slab v hv (l k) (r k))
    (he' : e ∈ slab v hv (l k') (r k')) :
    (⟨k, ⟨e, he⟩⟩ : SlabSum v hv l r) = ⟨k', ⟨e, he'⟩⟩ := by
  subst h
  rfl

variable {v hv}

/-- The localization vanishes on the disjoint unions of bounded slabs. -/
theorem IsEulerAcyclic.slabSum (hT : T.IsAdditive) (X : C.FullSubcategory)
    (hS : ∀ n : ℕ, ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ ∃ f : EquivariantMap G E V,
      ∀ e, v e ≤ n → f e ≠ 0) (l r : ℕ → ℝ) :
    T.IsEulerAcyclic hC.suspension S (hC.halfObj (SlabSum v hv l r) X) := by
  refine .of_fibres hC hT _ X Sigma.fst ((IsLocallyConstant.iff_continuous _).2
    (continuous_sigma fun _ ↦ continuous_const)) (fun _ _ ↦ rfl) fun k ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (r k)
  obtain ⟨V, hV, f, hf⟩ := hS n
  refine ⟨V, hV, fun p ↦ f p.2, (f.continuous.comp (slabProj v hv l r).continuous).continuousOn,
    fun g p ↦ f.map_smul g p.2, ?_⟩
  rintro ⟨k', e⟩ rfl
  exact hf _ (e.2.2.trans hn)

/-- **Vanishing by exhaustion.** Let `h` be an additive stable homology theory and `v : E → [0, ∞[`
an invariant continuous function on a `G`-space `E`, such that for each `n` there are a
representation `V` of the class `S` and a `G`-map `E → V` without zeros in `{v ≤ n}`. Then
`S⁻¹h_*(E⁺ ∧ X) = 0`. -/
theorem IsEulerAcyclic.of_exhaustion (hT : T.IsAdditive) (X : C.FullSubcategory)
    (hvc : Continuous v) (hv0 : ∀ e, 0 ≤ v e) (hv : ∀ (g : G) e, v (g • e) = v e)
    (hS : ∀ n : ℕ, ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ ∃ f : EquivariantMap G E V,
      ∀ e, v e ≤ n → f e ≠ 0) :
    T.IsEulerAcyclic hC.suspension S (hC.halfObj E X) := by
  -- the slabs `C_m`, `{2k ≤ v ≤ 2k + 2}` and `{2k - 1 ≤ v ≤ 2k + 1}`
  let B := SlabSum v hv (fun m ↦ m) fun m ↦ m + 1
  let F := SlabSum v hv (fun k ↦ 2 * k) fun k ↦ 2 * k + 2
  let D := SlabSum v hv (fun k ↦ 2 * k - 1) fun k ↦ 2 * k + 1
  have hdiv : ∀ m : ℕ, (2 * (m / 2 : ℕ) : ℝ) ≤ m ∧ (m : ℝ) + 1 ≤ 2 * (m / 2 : ℕ) + 2 := fun m ↦
    ⟨by exact_mod_cast Nat.mul_div_le m 2, by exact_mod_cast (by omega : m + 1 ≤ 2 * (m / 2) + 2)⟩
  have hdiv' : ∀ m : ℕ, (2 * ((m + 1) / 2 : ℕ) : ℝ) - 1 ≤ m ∧
      (m : ℝ) + 1 ≤ 2 * ((m + 1) / 2 : ℕ) + 1 := fun m ↦ by
    have h1 := hdiv (m + 1)
    push_cast at h1
    constructor <;> linarith [h1.1, h1.2]
  let bF : EquivariantMap G B F := slabMap v hv (fun m ↦ m / 2) (fun m ↦ (hdiv m).1)
    fun m ↦ (hdiv m).2
  let bD : EquivariantMap G B D := slabMap v hv (fun m ↦ (m + 1) / 2) (fun m ↦ (hdiv' m).1)
    fun m ↦ (hdiv' m).2
  have hbF : ∀ (m : ℕ) (e : E) (h : e ∈ slab v hv m (m + 1))
      (h' : e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1)), Even m →
        bF ⟨m, ⟨e, h⟩⟩ = bF ⟨m + 1, ⟨e, h'⟩⟩ := fun m e h h' h2 ↦
    slabSum_ext v hv (l := fun k ↦ 2 * k) (r := fun k ↦ 2 * k + 2) (by
      obtain ⟨k, rfl⟩ := h2
      change (k + k) / 2 = (k + k + 1) / 2
      omega) _ _
  have hbD : ∀ (m : ℕ) (e : E) (h : e ∈ slab v hv m (m + 1))
      (h' : e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1)), ¬ Even m →
        bD ⟨m, ⟨e, h⟩⟩ = bD ⟨m + 1, ⟨e, h'⟩⟩ := fun m e h h' h2 ↦
    slabSum_ext v hv (l := fun k ↦ 2 * k - 1) (r := fun k ↦ 2 * k + 1) (by
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 h2
      change (2 * k + 1 + 1) / 2 = (2 * k + 1 + 1 + 1) / 2
      omega) _ _
  let f₀ := halfHom hC bF X
  let f₁ := halfHom hC (slabProj v hv (fun k ↦ 2 * k - 1) fun k ↦ 2 * k + 1) X
  have hW : T.IsEulerAcyclic hC.suspension S (hC.coneObj f₀) :=
    .cone hC f₀ (.slabSum hC hT X hS _ _) (.slabSum hC hT X hS _ _)
  let Q : hC.coneObj f₀ ⟶ hC.coneObj f₁ := ObjectProperty.homMk (coneMap f₀.hom f₁.hom
    (halfHom hC bD X).hom (halfHom hC (slabProj v hv (fun k ↦ 2 * k) fun k ↦ 2 * k + 2) X).hom
    (RelSmash.hom_ext fun p x ↦ (rfl : _ = RelSmash.mk (GTopPair.ofSpace E) X.obj p.2 x).trans
      (rfl : RelSmash.mk (GTopPair.ofSpace E) X.obj p.2 x = _)))
  -- the map to the first mapping cone
  let φ : ∀ m : ℕ, slab v hv m (m + 1) → X.obj → PointedGSpace.cone f₀.hom := fun m e x ↦
    conePoint f₀.hom (RelSmash.mk (GTopPair.ofSpace B) X.obj ⟨m, e⟩ x) (zigzag m (v e))
  have hmk : ∀ m : ℕ, Continuous fun p : slab v hv m (m + 1) × X.obj ↦
      RelSmash.mk (GTopPair.ofSpace B) X.obj ⟨m, p.1⟩ p.2 := fun m ↦
    ((@continuous_sigmaMk _ (fun m : ℕ ↦ slab v hv m (m + 1)) _ m).comp
      continuous_fst).relSmash_mk (E := GTopPair.ofSpace B) continuous_snd
  have hz : ∀ m : ℕ, Continuous fun p : slab v hv m (m + 1) × X.obj ↦ zigzag m (v p.1) := fun m ↦
    (continuous_zigzag m).comp (hvc.comp (continuous_subtype_val.comp continuous_fst))
  have hve : ∀ {m : ℕ} {e : E}, e ∈ slab v hv m (m + 1) →
      e ∈ slab v hv (m + 1 : ℕ) ((m + 1 : ℕ) + 1) →
      v e = m + 1 := fun h h' ↦ le_antisymm h.2 (by simpa using h'.1)
  have hz1 : ∀ {m : ℕ} {e : E}, v e = m + 1 → zigzag m (v e) = if Even m then 1 else 0 :=
    fun h ↦ by rw [h, zigzag_right]
  have hz2 : ∀ {m : ℕ} {e : E}, v e = m + 1 →
      zigzag (m + 1) (v e) = if Even m then 1 else 0 := fun {m _} h ↦ by
      have h1 := zigzag_left (m + 1)
      push_cast at h1
      rw [h, h1]
      by_cases h2 : Even m
      · rw [ite_eq_left h2, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.2 h2)]
      · rw [ite_eq_right h2, ite_eq_left (Nat.even_add_one.2 h2)]
  obtain ⟨g, hgc, hg⟩ := exists_glue_slabs hvc hv0 φ
    (fun m ↦ (continuous_conePoint f₀.hom).comp ((hmk m).prodMk (hz m))) (by
      intro m e h h' x
      change conePoint f₀.hom _ (zigzag m (v e)) = conePoint f₀.hom _ (zigzag (m + 1) (v e))
      rw [hz1 (hve h h'), hz2 (hve h h')]
      by_cases h2 : Even m
      · rw [ite_eq_left h2, conePoint_one, conePoint_one]
        exact congrArg (fun p ↦ (map (coneIncl f₀.hom)).1
          (RelSmash.mk (GTopPair.ofSpace F) X.obj p x)) (hbF m e h h' h2)
      · rw [ite_eq_right h2, conePoint_zero, conePoint_zero])
  have hex : ∀ e, ∃ m : ℕ, e ∈ slab v hv m (m + 1) := fun e ↦
    ⟨⌊v e⌋₊, Nat.floor_le (hv0 _), (Nat.lt_floor_add_one _).le⟩
  let Φ₀ : relSmash (GTopPair.ofSpace E) X.obj ⟶ PointedGSpace.cone f₀.hom :=
    RelSmash.desc (E := GTopPair.ofSpace E) (fun e x ↦ g (e, x)) hgc (fun a e x ↦ by
        obtain ⟨m, he⟩ := hex e
        have h1 := hg m (a • ⟨e, he⟩) (a • x)
        refine h1.trans ((congrArg (a • ·) (hg m ⟨e, he⟩ x)).trans ?_).symm
        change _ = conePoint f₀.hom _ (zigzag m (v (a • e)))
        rw [hv]
        rfl) (fun _ h ↦ h.elim) fun e ↦ by
        obtain ⟨m, he⟩ := hex e
        refine (hg m ⟨e, he⟩ X.obj.pt).trans ((congrArg (conePoint f₀.hom · _)
          (RelSmash.mk_pt _)).trans (conePoint_pt _ _))
  let Φ : hC.halfObj E X ⟶ hC.coneObj f₀ := ObjectProperty.homMk Φ₀
  -- the homotopy from the composite with `Q` to the inclusion
  let ψ : ∀ m : ℕ, slab v hv m (m + 1) → I × X.obj → PointedGSpace.cone f₁.hom := fun m e p ↦
    conePoint f₁.hom ((map (halfHom hC bD X).hom).1
      (RelSmash.mk (GTopPair.ofSpace B) X.obj ⟨m, e⟩ p.2)) (zigzag m (v e) ⊔ p.1)
  obtain ⟨k, hkc, hk⟩ := exists_glue_slabs hvc hv0 ψ
    (fun m ↦ (continuous_conePoint f₁.hom).comp (((map (halfHom hC bD X).hom).1.continuous.comp
      ((hmk m).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
        (((hz m).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sup
          (continuous_fst.comp continuous_snd)))) (by
      rintro m e h h' ⟨s, x⟩
      change conePoint f₁.hom _ (zigzag m (v e) ⊔ s) =
        conePoint f₁.hom _ (zigzag (m + 1) (v e) ⊔ s)
      rw [hz1 (hve h h'), hz2 (hve h h')]
      by_cases h2 : Even m
      · rw [ite_eq_left h2, sup_eq_left.2 (show s ≤ 1 from s.2.2), conePoint_one, conePoint_one]
        rfl
      · exact congrArg (fun p ↦ conePoint f₁.hom (RelSmash.mk (GTopPair.ofSpace D) X.obj p x) _)
          (hbD m e h h' h2))
  have hh : Homotopic (Φ₀ ≫ Q.hom) (coneIncl f₁.hom) := by
    refine RelSmash.homotopic_of (E := GTopPair.ofSpace E) (fun s e x ↦ k (e, (s, x)))
      (hkc.comp (by fun_prop)) (fun a s e x ↦ ?_) (fun _ _ h ↦ h.elim) (fun s e ↦ ?_)
      (fun e x ↦ ?_) fun e x ↦ ?_
    all_goals obtain ⟨m, he⟩ := hex e
    · have h1 := hk m (a • ⟨e, he⟩) (s, a • x)
      refine h1.trans ((congrArg (a • ·) (hk m ⟨e, he⟩ (s, x))).trans ?_).symm
      change _ = conePoint f₁.hom _ (zigzag m (v (a • e)) ⊔ s)
      rw [hv]
      rfl
    · refine (hk m ⟨e, he⟩ (s, X.obj.pt)).trans ((congrArg (conePoint f₁.hom · _)
        (RelSmash.mk_pt _)).trans (conePoint_pt _ _))
    · refine (hk m ⟨e, he⟩ (0, x)).trans ?_
      change conePoint f₁.hom _ (zigzag m (v e) ⊔ 0) = (map Q.hom).1 (g (e, x))
      rw [hg m ⟨e, he⟩ x, sup_eq_left.2 (show (0 : I) ≤ _ from (zigzag m (v e)).2.1)]
      rfl
    · refine (hk m ⟨e, he⟩ (1, x)).trans ?_
      change conePoint f₁.hom _ (zigzag m (v e) ⊔ 1) = _
      rw [sup_eq_right.2 (show _ ≤ (1 : I) from (zigzag m (v e)).2.2), conePoint_one]
      rfl
  intro a y
  refine mem_eulerTorsion_of_exact hC.suspension f₁ (coneInclHom hC f₁)
    (fun a ↦ T.exact_map_coneIncl hC a f₁) (.slabSum hC hT X hS _ _) ?_
  have h1 : (T.h a).map (coneInclHom hC f₁) y = (T.h a).map Q ((T.h a).map Φ y) := by
    rw [← map_comp_apply]
    exact (map_apply_congr a (f := Φ ≫ Q) (g := coneInclHom hC f₁) hh y).symm
  exact h1 ▸ map_mem_eulerTorsion hC.suspension Q (hW a _)

end Exhaustion

end StableHomologyTheory

end TopComb
