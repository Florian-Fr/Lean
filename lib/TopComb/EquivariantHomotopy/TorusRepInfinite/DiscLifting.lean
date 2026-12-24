module

public import TopComb.EquivariantHomotopy.TorusRep.PolydiscExtension

/-!
# Lifting equivariant maps on discs of characters

Let `T` be a compact abelian group and `q : E → Q` a `T`-map such that for every closed subgroup `H`
of `T` the map `E^H → Q^H` has the lifting property for the pairs `(Dⁿ, S^{n-1})`
(`TopComb.TorusRep.IsAcyclicMap`). Then `q` has the lifting property for `H`-maps and the pairs
`(Dⁿ, S^{n-1}) × (D_χ, S_χ)`, where `D_χ` is the unit disc of the complex plane on which `T` acts
through a character `χ` (`TopComb.TorusRep.IsAcyclicMap.lifts_disc`). The proof is the one of the
extension of maps in `TopComb.EquivariantHomotopy.TorusRep.Polydisc`: a map on the disc is
determined by its values on a ray or on a sector. This is a relative form, without an equivariant
cell structure of the disc, of the obstruction theory of T. tom Dieck, *Transformation Groups*,
II.2.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

variable {T : Type*} [CommGroup T] [TopologicalSpace T]

section Definitions

variable {E Q : Type*} [TopologicalSpace E] [TopologicalSpace Q] [MulAction T E] [MulAction T Q]

/-- **The lifting property** of a map `q : E → Q` for `H`-maps on the pair `(P, S)`: an `H`-map
`v : P → Q` with a lift on `S` has a lift on `P` which extends the given one. -/
def Lifts (H : Subgroup T) (P : Type*) [TopologicalSpace P] [MulAction T P] (S : Set P)
    (q : C(E, Q)) : Prop :=
  ∀ (v : C(P, Q)) (f : P → E), (∀ h ∈ H, ∀ p, v (h • p) = h • v p) → ContinuousOn f S →
    (∀ h ∈ H, ∀ p ∈ S, f (h • p) = h • f p) → (∀ p ∈ S, q (f p) = v p) →
      ∃ F : C(P, E), (∀ h ∈ H, ∀ p, F (h • p) = h • F p) ∧ (∀ p ∈ S, F p = f p) ∧
        ∀ p, q (F p) = v p

/-- A `T`-map `q : E → Q` is **acyclic** if for every closed subgroup `H` the map `E^H → Q^H` of
fixed sets is surjective and has the lifting property for all pairs `(Dⁿ, S^{n-1})`. (The
surjectivity is the case of the empty boundary; it is stated separately because the map on the
boundary is given by a function on the disc.) -/
structure IsAcyclicMap (q : C(E, Q)) : Prop where
  surjective : ∀ H : Subgroup T, IsClosed (H : Set T) → ∀ y ∈ fixedPoints H Q,
    ∃ x ∈ fixedPoints H E, q x = y
  lifts : ∀ H : Subgroup T, IsClosed (H : Set T) → ∀ n : ℕ,
    Lifts H (Triv (CubeDisk n)) (CubeDisk.boundary n) q

omit [TopologicalSpace T] in
/-- Transport of the lifting property along an equivariant homeomorphism. -/
theorem Lifts.congr {H : Subgroup T} {P P' : Type*} [TopologicalSpace P] [MulAction T P]
    [TopologicalSpace P'] [MulAction T P'] {S : Set P} {S' : Set P'} {q : C(E, Q)}
    (h : Lifts H P S q) (e : P ≃ₜ P') (he : ∀ (g : T) p, e (g • p) = g • e p)
    (hS : ∀ p, e p ∈ S' ↔ p ∈ S) : Lifts H P' S' q := by
  intro v f hv hf hfH hfv
  have he' (g : T) (p : P') : e.symm (g • p) = g • e.symm p :=
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  obtain ⟨F, hF, hFf, hFv⟩ := h (v.comp (e : C(P, P'))) (f ∘ e)
    (fun g hg p => (congrArg v (he g p)).trans (hv g hg _))
    (hf.comp e.continuous.continuousOn fun p hp => (hS p).mpr hp)
    (fun g hg p hp => by
      rw [Function.comp_apply, he, hfH g hg _ ((hS p).mpr hp)]
      rfl) fun p hp => hfv _ ((hS p).mpr hp)
  refine ⟨F.comp (e.symm : C(P', P)), fun g hg p => ?_, fun p hp => ?_, fun p => ?_⟩
  · change F (e.symm (g • p)) = g • F (e.symm p)
    rw [he', hF g hg]
  · change F (e.symm p) = f p
    rw [hFf _ ((hS _).mp (by rwa [e.apply_symm_apply])), Function.comp_apply, e.apply_symm_apply]
  · refine (hFv (e.symm p)).trans (congrArg v ?_)
    exact e.apply_symm_apply p

end Definitions

section Step

variable [CompactSpace T] {P E Q : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [MulAction T P] [ContinuousSMul T P] [TopologicalSpace E] [MulAction T E] [ContinuousSMul T E]
  [TopologicalSpace Q] [MulAction T Q] {H : Subgroup T} {S : Set P} {q : C(E, Q)}
  (hq : ∀ (g : T) y, q (g • y) = g • q y)

include hq

/-- **Lifting on a disc, first case**: the character maps `H` onto the circle. -/
theorem exists_lift_step_of_surjective (hH : IsClosed (H : Set T)) (χ : T →ₜ* Circle)
    (hS : ∀ h ∈ H, ∀ p, h • p ∈ S ↔ p ∈ S) (hχ : ∀ c, ∃ h ∈ H, χ h = c)
    (h₁ : Lifts (H ⊓ χ.toMonoidHom.ker) (Triv I × P) (cylBoundary S) q) :
    Lifts H (P × CharDisc χ) (discBoundary S χ) q := by
  intro v f hv hf hfH hfv
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨F, hF, hFf, hFv⟩ := h₁ (v.comp (rayMap P χ)) (f ∘ rayMap P χ)
    (fun h ⟨hh, hk⟩ p => by
      change v (rayMap P χ (h • p)) = h • v (rayMap P χ p)
      rw [← hv h hh]
      refine congrArg v (Prod.ext rfl ?_)
      change ray p.1 = rot (χ h) (ray p.1)
      rw [show χ h = 1 from hk, rot_one])
    (hf.comp (rayMap P χ).continuous.continuousOn fun p hp => (rayMap_mem χ).mpr hp) (by
      rintro h ⟨hh, hk⟩ p hp
      change f (rayMap P χ (h • p)) = h • f (rayMap P χ p)
      rw [← hfH h hh _ ((rayMap_mem χ).mpr hp)]
      refine congrArg f (Prod.ext rfl ?_)
      change ray p.1 = rot (χ h) (ray p.1)
      rw [show χ h = 1 from hk, rot_one])
    (fun p hp => hfv _ ((rayMap_mem χ).mpr hp))
  have hc (z : P × CharDisc χ) : ∃ (g : H) (x : Triv I × P), g • rayMap P χ x = z := by
    obtain ⟨c, r, h⟩ := exists_polar z.2
    obtain ⟨g, hg, rfl⟩ := hχ c
    refine ⟨⟨g, hg⟩, (r, g⁻¹ • z.1), Prod.ext (smul_inv_smul _ _) h.symm⟩
  obtain ⟨F', hF', hFF'⟩ := exists_spread (G := H) (rayMap P χ) hc F (by
    rintro ⟨g, hg⟩ ⟨g', hg'⟩ ⟨r, x⟩ ⟨r', x'⟩ h
    have h1 : g • x = g' • x' := congrArg Prod.fst h
    obtain ⟨rfl, h2⟩ := rot_ray_inj (congrArg Prod.snd h : rot (χ g) (ray r) = rot (χ g') (ray r'))
    change g • F (r, x) = g' • F (r, x')
    have hx : x' = (g'⁻¹ * g) • x := by rw [mul_smul, h1, inv_smul_smul]
    by_cases hr : r = (0 : I)
    · have hm (y : P) : ((r, y) : Triv I × P) ∈ cylBoundary S := .inl hr
      rw [hFf _ (hm x), hFf _ (hm x'), Function.comp_apply, Function.comp_apply,
        ← hfH g hg _ ((rayMap_mem χ).mpr (hm x)), ← hfH g' hg' _ ((rayMap_mem χ).mpr (hm x'))]
      exact congrArg f h
    · have hk : g'⁻¹ * g ∈ H ⊓ χ.toMonoidHom.ker := by
        refine ⟨H.mul_mem (H.inv_mem hg') hg, ?_⟩
        change χ (g'⁻¹ * g) = 1
        rw [map_mul, map_inv, h2 hr, inv_mul_cancel]
      have h3 := hF _ hk (r, x)
      rw [hx]
      change g • F (r, x) = g' • F ((g'⁻¹ * g) • (r, x))
      rw [h3, ← mul_smul, mul_inv_cancel_left])
  refine ⟨F', fun h hh z => hF' ⟨h, hh⟩ z, fun z hz => ?_, fun z => ?_⟩
  swap
  · obtain ⟨⟨g, hg⟩, x, rfl⟩ := hc z
    rw [hF', hFF']
    exact (hq g _).trans ((congrArg (g • ·) (hFv x)).trans (hv g hg _).symm)
  obtain ⟨⟨g, hg⟩, x, rfl⟩ := hc z
  have hx : rayMap P χ x ∈ discBoundary S χ := by
    rcases hz with h | h | h
    · exact .inl ((hS g hg _).mp h)
    · exact .inr (.inl ((norm_rot _ _).symm.trans h))
    · refine .inr (.inr ?_)
      exact rot_eq_zero_iff.mp (h : rot (χ g) (ray x.1) = zero)
  rw [hF', hFF', hFf _ ((rayMap_mem χ).mp hx)]
  exact (hfH g hg _ hx).symm

/-- **Lifting on a disc, second case**: the image of `H` under the character is finite of order
`n`, with the generator `χ(h₀) = exp(2πi/n)`. -/
theorem exists_lift_step_of_finite (hH : IsClosed (H : Set T)) (χ : T →ₜ* Circle)
    (hS : ∀ h ∈ H, ∀ p, h • p ∈ S ↔ p ∈ S) (hSc : IsClosed S) {n : ℕ} (hn : 0 < n)
    (hχ : ∀ h ∈ H, χ h ^ n = 1) {h₀ : T} (hh₀ : h₀ ∈ H) (hχ₀ : χ h₀ = Circle.exp (2 * Real.pi / n))
    (h₁ : Lifts (H ⊓ χ.toMonoidHom.ker) (Triv I × P) (cylBoundary S) q)
    (h₂ : Lifts (H ⊓ χ.toMonoidHom.ker) (Triv I × Triv I × P) (cylBoundary (cylBoundary S)) q) :
    Lifts H (P × CharDisc χ) (discBoundary S χ) q := by
  classical
  intro v f hv hf hfH hfv
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  -- the map on the ray
  obtain ⟨F, hF, hFf, hFv⟩ := h₁ (v.comp (rayMap P χ)) (f ∘ rayMap P χ)
    (fun h ⟨hh, hk⟩ p => by
      change v (rayMap P χ (h • p)) = h • v (rayMap P χ p)
      rw [← hv h hh]
      refine congrArg v (Prod.ext rfl ?_)
      change ray p.1 = rot (χ h) (ray p.1)
      rw [show χ h = 1 from hk, rot_one])
    (hf.comp (rayMap P χ).continuous.continuousOn fun p hp => (rayMap_mem χ).mpr hp) (by
      rintro h ⟨hh, hk⟩ p hp
      change f (rayMap P χ (h • p)) = h • f (rayMap P χ p)
      rw [← hfH h hh _ ((rayMap_mem χ).mpr hp)]
      refine congrArg f (Prod.ext rfl ?_)
      change ray p.1 = rot (χ h) (ray p.1)
      rw [show χ h = 1 from hk, rot_one])
    (fun p hp => hfv _ ((rayMap_mem χ).mpr hp))
  have hcyl (h : T) (hh : h ∈ H) (p : Triv I × P) : h • p ∈ cylBoundary S ↔ p ∈ cylBoundary S :=
    or_congr Iff.rfl (or_congr Iff.rfl (hS h hh p.2))
  have hzero (q : Triv I × P) : sectorMap P χ n ((0 : I), q) = rayMap P χ q := by
    refine Prod.ext rfl ?_
    change rot (Circle.exp (2 * Real.pi * ((0 : I) : ℝ) / n)) (ray q.1) = ray q.1
    rw [Set.Icc.coe_zero, mul_zero, zero_div, Circle.exp_zero, rot_one]
  have hone (q : Triv I × P) : sectorMap P χ n ((1 : I), h₀ • q) = h₀ • rayMap P χ q := by
    refine Prod.ext rfl ?_
    change rot (Circle.exp (2 * Real.pi * ((1 : I) : ℝ) / n)) (ray q.1) = rot (χ h₀) (ray q.1)
    rw [Set.Icc.coe_one, mul_one, hχ₀]
  -- the map on the boundary of the sector
  let g : Triv I × Triv I × P → E := fun q =>
    if q.1 = (0 : I) then F q.2 else if q.1 = (1 : I) then h₀ • F (h₀⁻¹ • q.2)
      else f (sectorMap P χ n q)
  have hg₀ (q : Triv I × P) : g ((0 : I), q) = F q := ite_eq_left rfl
  have hg₁ (q : Triv I × P) : g ((1 : I), q) = h₀ • F (h₀⁻¹ • q) := by
    exact (ite_eq_right (one_ne_zero : (1 : I) ≠ 0)).trans (ite_eq_left rfl)
  have hg₂ (q : Triv I × Triv I × P) (hq : q.2 ∈ cylBoundary S) : g q = f (sectorMap P χ n q) := by
    obtain ⟨s, q⟩ := q
    by_cases h0 : s = (0 : I)
    · subst h0
      rw [hg₀, hFf q hq, hzero]
      rfl
    by_cases h1 : s = (1 : I)
    · subst h1
      have hq' : h₀⁻¹ • q ∈ cylBoundary S := (hcyl _ (H.inv_mem hh₀) _).mpr hq
      rw [hg₁, hFf _ hq', Function.comp_apply, ← hfH h₀ hh₀ _ ((rayMap_mem χ).mpr hq'), ← hone,
        smul_inv_smul]
    · exact (ite_eq_right h0).trans (ite_eq_right h1)
  have hgc : ContinuousOn g (cylBoundary (cylBoundary S)) := by
    have c₀ : IsClosed {q : Triv I × Triv I × P | q.1 = (0 : I)} :=
      isClosed_singleton.preimage continuous_fst
    have c₁ : IsClosed {q : Triv I × Triv I × P | q.1 = (1 : I)} :=
      isClosed_singleton.preimage continuous_fst
    have c₂ : IsClosed {q : Triv I × Triv I × P | q.2 ∈ cylBoundary S} :=
      (isClosed_cylBoundary hSc).preimage continuous_snd
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ c₁ c₂) c₀
      (c₁.union c₂)
    · refine (F.continuous.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨_, q⟩ rfl
      exact hg₀ q
    · refine (((F.continuous.comp (continuous_const_smul h₀⁻¹)).const_smul h₀).comp
        continuous_snd).continuousOn.congr ?_
      rintro ⟨_, q⟩ rfl
      exact hg₁ q
    · exact (hf.comp (sectorMap P χ n).continuous.continuousOn
        fun q hq => (sectorMap_mem χ n).mpr hq).congr hg₂
  obtain ⟨F₂, hF₂, hF₂g, hF₂v⟩ := h₂ (v.comp (sectorMap P χ n)) g (fun h ⟨hh, hk⟩ p => by
      change v (sectorMap P χ n (h • p)) = h • v (sectorMap P χ n p)
      rw [← hv h hh]
      refine congrArg v (Prod.ext rfl ?_)
      change rot _ _ = rot (χ h) (rot _ _)
      rw [show χ h = 1 from hk, rot_one]
      rfl) hgc (by
    rintro h ⟨hh, hk⟩ ⟨s, q⟩ hq
    change g (s, h • q) = h • g (s, q)
    rcases hq with (rfl : s = (0 : I)) | (rfl : s = (1 : I)) | hq
    · rw [hg₀, hg₀, hF h ⟨hh, hk⟩]
    · rw [hg₁, hg₁, smul_comm h₀⁻¹ h q, hF h ⟨hh, hk⟩, smul_comm]
    · change q ∈ cylBoundary S at hq
      rw [hg₂ (s, q) hq, hg₂ (s, h • q) ((hcyl h hh q).mpr hq),
        ← hfH h hh _ ((sectorMap_mem χ n).mpr hq)]
      refine congrArg f (Prod.ext rfl ?_)
      change rot _ _ = rot (χ h) (rot _ _)
      rw [show χ h = 1 from hk, rot_one]
      rfl) (by
    rintro ⟨s, x⟩ (h | h | h)
    · obtain rfl : s = (0 : I) := h
      rw [hg₀, hFv]
      exact congrArg v (hzero x).symm
    · obtain rfl : s = (1 : I) := h
      rw [hg₁, hq, hFv]
      refine (hv h₀ hh₀ _).symm.trans (congrArg v ?_)
      change h₀ • rayMap P χ (h₀⁻¹ • x) = sectorMap P χ n ((1 : I), x)
      rw [← hone, smul_inv_smul]
    · rw [hg₂ (s, x) h]
      exact hfv _ ((sectorMap_mem χ n).mpr h))
  have hc (z : P × CharDisc χ) : ∃ (g : H) (x : Triv I × Triv I × P),
      g • sectorMap P χ n x = z := by
    obtain ⟨c, r, h⟩ := exists_polar z.2
    let t : ℝ := Complex.arg c * n / (2 * Real.pi)
    let k : H := (⟨h₀, hh₀⟩ : H) ^ ⌊t⌋
    refine ⟨k, ((⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : I), r, k⁻¹ • z.1),
      Prod.ext (smul_inv_smul _ _) (Eq.trans ?_ h.symm)⟩
    change rot (χ (k : T)) (rot (Circle.exp (2 * Real.pi * Int.fract t / n)) (ray r)) = _
    rw [← rot_mul]
    congr 1
    have h1 : χ (k : T) = Circle.exp (⌊t⌋ * (2 * Real.pi / n)) := by
      change χ (((⟨h₀, hh₀⟩ : H) ^ ⌊t⌋ : H) : T) = _
      rw [Subgroup.coe_zpow, map_zpow, hχ₀, ← Circle.exp_zsmul, zsmul_eq_mul]
    rw [h1, ← Circle.exp_add]
    conv_rhs => rw [← Circle.exp_arg c]
    congr 1
    have h2 : (⌊t⌋ : ℝ) + Int.fract t = t := Int.floor_add_fract t
    calc (⌊t⌋ : ℝ) * (2 * Real.pi / n) + 2 * Real.pi * Int.fract t / n
        = (⌊t⌋ + Int.fract t) * (2 * Real.pi / n) := by ring
      _ = Complex.arg c := by
        rw [h2]
        change Complex.arg c * n / (2 * Real.pi) * (2 * Real.pi / n) = _
        field_simp
  -- the two edges of the sector
  have hedge (k : T) (hk : k ∈ H) (hχk : χ k = χ h₀) (q : Triv I × P) :
      F₂ ((1 : I), k • q) = k • F₂ ((0 : I), q) := by
    have hk' : h₀⁻¹ * k ∈ H ⊓ χ.toMonoidHom.ker := by
      refine ⟨H.mul_mem (H.inv_mem hh₀) hk, ?_⟩
      change χ (h₀⁻¹ * k) = 1
      rw [map_mul, map_inv, hχk, inv_mul_cancel]
    rw [hF₂g _ (.inr (.inl rfl)), hF₂g _ (.inl rfl), hg₀, hg₁, ← mul_smul, hF _ hk', ← mul_smul,
      mul_inv_cancel_left]
  obtain ⟨F', hF', hFF'⟩ := exists_spread (G := H) (sectorMap P χ n) hc F₂ (by
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ ⟨s, r, x⟩ ⟨s', r', x'⟩ h
    let e (s : I) : Circle := Circle.exp (2 * Real.pi * s.1 / n)
    have h1 : a • x = a' • x' := congrArg Prod.fst h
    have h2 : rot (χ a) (rot (e s) (ray r)) = rot (χ a') (rot (e s') (ray r')) :=
      congrArg Prod.snd h
    rw [← rot_mul, ← rot_mul] at h2
    obtain ⟨rfl, h2'⟩ := rot_ray_inj h2
    change a • F₂ (s, r, x) = a' • F₂ (s', r, x')
    by_cases hr : r = (0 : I)
    · have hm (y : P) : ((r, y) : Triv I × P) ∈ cylBoundary S := .inl hr
      rw [hF₂g _ (.inr (.inr (hm x))), hF₂g _ (.inr (.inr (hm x'))), hg₂ _ (hm x), hg₂ _ (hm x'),
        ← hfH a ha _ ((sectorMap_mem χ n).mpr (hm x)),
        ← hfH a' ha' _ ((sectorMap_mem χ n).mpr (hm x'))]
      exact congrArg f h
    have h3 := h2' hr
    have hx : x' = (a'⁻¹ * a) • x := by rw [mul_smul, h1, inv_smul_smul]
    have hx' : x = (a⁻¹ * a') • x' := by rw [mul_smul, ← h1, inv_smul_smul]
    have h4 : χ (a'⁻¹ * a) * e s = e s' := by
      rw [map_mul, map_inv, mul_assoc, h3, inv_mul_cancel_left]
    have h5 : ∃ m : ℤ, s'.1 - s.1 = m := by
      have h6 : e s' ^ n = e s ^ n := by
        rw [← h4, mul_pow, hχ _ (H.mul_mem (H.inv_mem ha') ha), one_mul]
      have h7 (s : I) : e s ^ n = Circle.exp (2 * Real.pi * s.1) := by
        change Circle.exp (2 * Real.pi * s.1 / n) ^ n = _
        rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn0]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp ((h7 s').symm.trans (h6.trans (h7 s)))
      refine ⟨m, ?_⟩
      have h8 : (2 * Real.pi) ≠ 0 := by positivity
      refine mul_left_cancel₀ h8 ?_
      rw [mul_sub, hm]
      ring
    obtain ⟨m, hm⟩ := h5
    have hs := s.2
    have hs' := s'.2
    have hm1 : m ≤ 1 := by
      have : (m : ℝ) ≤ 1 := by rw [← hm]; linarith [hs.1, hs'.2]
      exact_mod_cast this
    have hm2 : -1 ≤ m := by
      have : (-1 : ℝ) ≤ m := by rw [← hm]; linarith [hs.2, hs'.1]
      exact_mod_cast this
    have he (s : I) : s.1 = 0 → e s = 1 := fun h => by
      change Circle.exp (2 * Real.pi * s.1 / n) = 1
      rw [h, mul_zero, zero_div, Circle.exp_zero]
    have he' (s : I) : s.1 = 1 → e s = χ h₀ := fun h => by
      change Circle.exp (2 * Real.pi * s.1 / n) = _
      rw [h, mul_one, hχ₀]
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · have e1 : s'.1 = 0 := by push_cast at hm; linarith [hs.2, hs'.1]
      have e2 : s.1 = 1 := by push_cast at hm; linarith [hs.2, hs'.1]
      have h6 : χ (a⁻¹ * a') = χ h₀ := by
        rw [he s' e1, he' s e2] at h4
        rw [show a⁻¹ * a' = (a'⁻¹ * a)⁻¹ by group, map_inv]
        exact inv_eq_of_mul_eq_one_right h4
      have h7 := hedge _ (H.mul_mem (H.inv_mem ha) ha') h6 (r, x')
      obtain rfl : s = (1 : I) := Subtype.ext e2
      obtain rfl : s' = (0 : I) := Subtype.ext e1
      rw [hx']
      change a • F₂ ((1 : I), (a⁻¹ * a') • ((r, x') : Triv I × P)) = _
      rw [h7, ← mul_smul, mul_inv_cancel_left]
    · have e1 : s = s' := Subtype.ext (by push_cast at hm; linarith)
      subst e1
      have hk : a'⁻¹ * a ∈ H ⊓ χ.toMonoidHom.ker :=
        ⟨H.mul_mem (H.inv_mem ha') ha, mul_eq_right.mp h4⟩
      rw [hx]
      change _ = a' • F₂ ((a'⁻¹ * a) • ((s, r, x) : Triv I × Triv I × P))
      rw [hF₂ _ hk, ← mul_smul, mul_inv_cancel_left]
    · have e1 : s.1 = 0 := by push_cast at hm; linarith [hs.1, hs'.2]
      have e2 : s'.1 = 1 := by push_cast at hm; linarith [hs.1, hs'.2]
      have h6 : χ (a'⁻¹ * a) = χ h₀ := by
        rw [he s e1, he' s' e2, mul_one] at h4
        exact h4
      have h7 := hedge _ (H.mul_mem (H.inv_mem ha') ha) h6 (r, x)
      obtain rfl : s = (0 : I) := Subtype.ext e1
      obtain rfl : s' = (1 : I) := Subtype.ext e2
      rw [hx]
      change _ = a' • F₂ ((1 : I), (a'⁻¹ * a) • ((r, x) : Triv I × P))
      rw [h7, ← mul_smul, mul_inv_cancel_left])
  refine ⟨F', fun h hh z => hF' ⟨h, hh⟩ z, fun z hz => ?_, fun z => ?_⟩
  swap
  · obtain ⟨⟨g, hg⟩, x, rfl⟩ := hc z
    rw [hF', hFF']
    exact (hq g _).trans ((congrArg (g • ·) (hF₂v x)).trans (hv g hg _).symm)
  obtain ⟨⟨a, ha⟩, x, rfl⟩ := hc z
  have hx : sectorMap P χ n x ∈ discBoundary S χ := by
    rcases hz with h | h | h
    · exact .inl ((hS a ha _).mp h)
    · exact .inr (.inl ((norm_rot _ _).symm.trans h))
    · refine .inr (.inr ?_)
      exact rot_eq_zero_iff.mp (h : rot (χ a) (rot (Circle.exp
        (2 * Real.pi * (show I from x.1).1 / n)) (ray x.2.1)) = zero)
  have hx' := (sectorMap_mem χ n).mp hx
  rw [hF', hFF', hF₂g _ (.inr (.inr hx')), hg₂ _ hx']
  exact (hfH a ha _ hx).symm

/-- **Lifting on a disc**: from `P` to the product of `P` with the disc of a character `χ`. -/
theorem Lifts.disc (hH : IsClosed (H : Set T)) (χ : T →ₜ* Circle)
    (hS : ∀ h ∈ H, ∀ p, h • p ∈ S ↔ p ∈ S) (hSc : IsClosed S) (h₀ : Lifts H P S q)
    (h₁ : Lifts (H ⊓ χ.toMonoidHom.ker) (Triv I × P) (cylBoundary S) q)
    (h₂ : Lifts (H ⊓ χ.toMonoidHom.ker) (Triv I × Triv I × P) (cylBoundary (cylBoundary S)) q) :
    Lifts H (P × CharDisc χ) {p | p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1} q := by
  classical
  intro v f hv hf hfH hfv
  have hstep : Lifts H (P × CharDisc χ) (discBoundary S χ) q := by
    rcases circle_subgroup (K := H.map χ.toMonoidHom)
      (hH.isCompact.image χ.continuous).isClosed with h' | ⟨n, hn, hχ, h₀, hh₀, hχ₀⟩
    · refine exists_lift_step_of_surjective hq hH χ hS (fun c => ?_) h₁
      have hc : c ∈ H.map χ.toMonoidHom := by rw [h']; trivial
      exact hc
    · exact exists_lift_step_of_finite hq hH χ hS hSc hn (fun h hh => hχ _ ⟨h, hh, rfl⟩) hh₀ hχ₀
        h₁ h₂
  have hzero (h : T) : h • (show CharDisc χ from zero) = zero := rot_zero _
  -- the lift on the center
  obtain ⟨F₀, hF₀, hF₀f, hF₀v⟩ := h₀ (v.comp ⟨fun p => (p, zero), by fun_prop⟩)
    (fun p => f (p, zero))
    (fun h hh p => (congrArg v (Prod.ext rfl (hzero h).symm :
      ((h • p, zero) : P × CharDisc χ) = h • ((p, zero) : P × CharDisc χ))).trans (hv h hh _))
    (hf.comp (by fun_prop : Continuous fun p : P => ((p, zero) : P × CharDisc χ)).continuousOn
      fun p hp => .inl hp) (fun h hh p hp => by
        rw [← hfH h hh _ (.inl hp)]
        exact congrArg f (Prod.ext rfl (hzero h).symm)) fun p hp => hfv _ (.inl hp)
  let g : P × CharDisc χ → E := fun p => if p.2 = zero then F₀ p.1 else f p
  have hg₀ (p : P × CharDisc χ) (hp : p.2 = zero) : g p = F₀ p.1 := ite_eq_left hp
  have hg₁ (p : P × CharDisc χ) (hp : p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1) : g p = f p := by
    by_cases h : p.2 = zero
    · have hp' : p.1 ∈ S := hp.resolve_right fun h' => by
        rw [h] at h'
        simp [zero] at h'
      rw [hg₀ p h, hF₀f _ hp']
      exact congrArg f (Prod.ext rfl h.symm)
    · exact ite_eq_right h
  have hgc : ContinuousOn g (discBoundary S χ) := by
    have c₀ : IsClosed {p : P × CharDisc χ | p.2 = zero} :=
      isClosed_singleton.preimage continuous_snd
    have c₁ : IsClosed {p : P × CharDisc χ | p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1} :=
      (hSc.preimage continuous_fst).union (isClosed_eq
        ((continuous_norm.comp continuous_subtype_val).comp continuous_snd) continuous_const)
    refine (ContinuousOn.union_of_isClosed (s := {p : P × CharDisc χ | p.1 ∈ S ∨
      ‖(show Disc from p.2).1‖ = 1}) (t := {p | p.2 = zero}) ?_ ?_ c₁ c₀).mono ?_
    · exact ContinuousOn.congr hf hg₁
    · exact (F₀.continuous.comp continuous_fst).continuousOn.congr hg₀
    · rintro p (h | h | h)
      exacts [.inl (.inl h), .inl (.inr h), .inr h]
  obtain ⟨F, hF, hFg, hFv⟩ := hstep v g hv hgc (by
    rintro h hh p hp
    have key (hp : p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1) : g (h • p) = h • g p := by
      rw [hg₁ p hp, hg₁ (h • p) (hp.imp (hS h hh _).mpr fun h' => (norm_rot _ _).trans h'),
        hfH h hh p hp]
    rcases hp with hp | hp | hp
    · exact key (.inl hp)
    · exact key (.inr hp)
    · have h1 : (h • p).2 = zero := (congrArg (h • ·) hp).trans (hzero h)
      rw [hg₀ p hp, hg₀ _ h1]
      exact hF₀ h hh p.1) (by
    rintro p (hp | hp | hp)
    · rw [hg₁ p (.inl hp)]
      exact hfv p (.inl hp)
    · rw [hg₁ p (.inr hp)]
      exact hfv p (.inr hp)
    · rw [hg₀ p hp, hF₀v]
      exact congrArg v (Prod.ext rfl hp.symm))
  refine ⟨F, hF, ?_, hFv⟩
  rintro p (hp | hp)
  · exact (hFg p (.inl hp)).trans (hg₁ p (.inl hp))
  · exact (hFg p (.inr (.inl hp))).trans (hg₁ p (.inr hp))

omit [ContinuousSMul T E] hq [CompactSpace T] [TopologicalSpace T] in
/-- The lifting property for a cylinder over a cube. -/
theorem Lifts.cylinder {n : ℕ}
    (h : Lifts H (Triv (CubeDisk (n + 1))) (CubeDisk.boundary (n + 1)) q) :
    Lifts H (Triv I × Triv (CubeDisk n)) (cylBoundary (CubeDisk.boundary n)) q :=
  h.congr (cubeSuccHomeomorph n) (fun _ _ => rfl) fun p => cubeSuccHomeomorph_mem_iff p

omit [CompactSpace P] [T2Space P] [ContinuousSMul T P] [TopologicalSpace P] [MulAction T P] in
/-- **Lifting on `Dⁿ × D_χ`.** An acyclic `T`-map has the lifting property for `H`-maps on the pair
`(Dⁿ, S^{n-1}) × (D_χ, S_χ)`. -/
theorem IsAcyclicMap.lifts_disc (h : IsAcyclicMap (T := T) q) (hH : IsClosed (H : Set T))
    (χ : T →ₜ* Circle) (n : ℕ) :
    Lifts H (Triv (CubeDisk n) × CharDisc χ)
      {p | p.1 ∈ CubeDisk.boundary n ∨ ‖(show Disc from p.2).1‖ = 1} q := by
  have hK : IsClosed ((H ⊓ χ.toMonoidHom.ker : Subgroup T) : Set T) :=
    hH.inter (isClosed_singleton.preimage χ.continuous)
  refine Lifts.disc hq hH χ (fun _ _ _ => Iff.rfl) (CubeDisk.isClosed_boundary n) (h.lifts H hH n)
    (h.lifts _ hK (n + 1)).cylinder ?_
  refine (h.lifts _ hK (n + 2)).cylinder.congr
    ((Homeomorph.refl (Triv I)).prodCongr (cubeSuccHomeomorph n)) (fun _ _ => rfl) fun p => ?_
  exact or_congr Iff.rfl (or_congr Iff.rfl (cubeSuccHomeomorph_mem_iff p.2))

end Step

end TopComb.TorusRep
