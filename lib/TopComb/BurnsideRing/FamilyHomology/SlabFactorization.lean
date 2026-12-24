module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.Exhaustion

/-!
# Decomposition of a `G`-space into the slabs of an invariant function

Let `v : E → [0, ∞[` be an invariant continuous function on a `G`-space `E`. Up to homotopy, the map
from `E⁺ ∧ X` to the mapping cone of `f₁ : (⨆ {2k - 1 ≤ v ≤ 2k + 1})⁺ ∧ X → E⁺ ∧ X` factors through
the mapping cone of a map `f₀ : (⨆ {m ≤ v ≤ m + 1})⁺ ∧ X → (⨆ {2k ≤ v ≤ 2k + 2})⁺ ∧ X`
(`TopComb.exists_slab_factorization`). Hence a property of pointed `G`-spaces which passes to
disjoint unions, to mapping cones and to the middle term of an exact sequence holds for `E⁺ ∧ X` if
it holds for the slabs. For the localization at Euler classes this is the argument in
`TopComb.StableHomologyTheory.IsEulerAcyclic.of_exhaustion`; here the statement is separated from
the theory. It takes the place of the skeleton filtration in T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, IV.(10.3), p. 286.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti

universe u

namespace TopComb

open PointedGSpace StableHomologyTheory

variable {G : Type u} [Group G] [TopologicalSpace G]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsFamilyStable C)
  {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] {v : E → ℝ}

/-- **The factorization.** The map from `E⁺ ∧ X` to the mapping cone of the projection `f₁` of the
odd slabs factors up to homotopy through the mapping cone of a map `f₀` between disjoint unions of
slabs. -/
theorem exists_slab_factorization (X : C.FullSubcategory)
    (hvc : Continuous v) (hv0 : ∀ e, 0 ≤ v e) (hv : ∀ (g : G) e, v (g • e) = v e) :
    ∃ (f₀ : hC.halfObj (SlabSum v hv (fun m ↦ m) fun m ↦ m + 1) X ⟶
        hC.halfObj (SlabSum v hv (fun k ↦ 2 * k) fun k ↦ 2 * k + 2) X)
      (Φ : hC.halfObj E X ⟶ hC.coneObj f₀)
      (Q : hC.coneObj f₀ ⟶ hC.coneObj
        (halfHom hC (slabProj v hv (fun k ↦ 2 * k - 1) fun k ↦ 2 * k + 1) X)),
      Homotopic (Φ ≫ Q).hom (coneInclHom hC
        (halfHom hC (slabProj v hv (fun k ↦ 2 * k - 1) fun k ↦ 2 * k + 1) X)).hom := by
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
  exact ⟨f₀, Φ, Q, hh⟩

end TopComb
