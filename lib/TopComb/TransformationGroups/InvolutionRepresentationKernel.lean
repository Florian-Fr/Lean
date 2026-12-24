module

public import TopComb.Embedding.HurwitzRadon
public import TopComb.TransformationGroups.InvolutionTangentSpaces

@[expose] public section

/-!
# The kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`

Let the group `G` of order two act on the unit sphere `Sⁿ` of a real normed space of dimension
`n + 1` by the antipodal map, and let `Φ(n)` be the number of the integers `1 ≤ i ≤ n` which are
congruent to `0`, `1`, `2` or `4` modulo `8`.

* `TopComb.pointPullback_signRep`: for `N = 2 ^ Φ(n)` the trivial representation on `ℝᴺ` and the
  representation on `ℝᴺ` by the sign define isomorphic `G`-vector bundles over `Sⁿ`;
* `TopComb.exists_pointPullback_eq_zero_iff`: the image of the kernel of `RO(G) → KO_G(Sⁿ)` in
  `R(G) = ℤ[t]/(1 - t²)` consists of the multiples of `2 ^ Φ(n) (1 - t)`.

The isomorphism of the first statement is given by a nonsingular bilinear map
`ℝⁿ⁺¹ × ℝᴺ → ℝᴺ`, which exists by the theorem of Hurwitz and Radon.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 363.
-/

noncomputable section

open Set Topology CategoryTheory Function Metric Module
open TauCeti (adamsCliffordExp)
open Algebra (GrothendieckAddGroup)
open scoped Manifold ContDiff

namespace TopComb

open KTheory EquivariantVectorBundle

/-! ### Representations by real characters -/

section SignRep

variable {G : Type} [Group G] [TopologicalSpace G] (c : G →ₜ* sphere (0 : ℝ) 1) (N : ℕ)

/-- The vector space `ℝᴺ` with the action `g v = c(g) v` for a character `c : G → {1, -1}`. -/
def SignRep (_c : G →ₜ* sphere (0 : ℝ) 1) (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

instance : AddCommGroup (SignRep c N) := inferInstanceAs (AddCommGroup (EuclideanSpace ℝ (Fin N)))
instance : Module ℝ (SignRep c N) := inferInstanceAs (Module ℝ (EuclideanSpace ℝ (Fin N)))
instance : TopologicalSpace (SignRep c N) :=
  inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin N)))
instance : IsTopologicalAddGroup (SignRep c N) :=
  inferInstanceAs (IsTopologicalAddGroup (EuclideanSpace ℝ (Fin N)))
instance : ContinuousSMul ℝ (SignRep c N) :=
  inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin N)))
instance : T2Space (SignRep c N) := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin N)))
instance : FiniteDimensional ℝ (SignRep c N) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin N)))

instance : DistribMulAction G (SignRep c N) where
  smul g v := (c g : ℝ) • v
  one_smul v := (congrArg (fun s : sphere (0 : ℝ) 1 => (s : ℝ) • v) (map_one c)).trans
    (one_smul ℝ v)
  mul_smul g h v := (congrArg (fun s : sphere (0 : ℝ) 1 => (s : ℝ) • v) (map_mul c g h)).trans
    (mul_smul (c g : ℝ) (c h : ℝ) v)
  smul_zero g := smul_zero (c g : ℝ)
  smul_add g := smul_add (c g : ℝ)

theorem SignRep.smul_def (g : G) (v : SignRep c N) : g • v = (c g : ℝ) • v := rfl

instance : SMulCommClass G ℝ (SignRep c N) := ⟨fun g r v => smul_comm (c g : ℝ) r v⟩

instance : ContinuousSMul G (SignRep c N) :=
  ⟨((continuous_subtype_val.comp c.continuous_toFun).comp continuous_fst).smul continuous_snd⟩

theorem pointFiberRep_signRep (g : G) (v : SignRep c N) :
    (trivial ℝ G PUnit (SignRep c N)).pointFiberRep g v = (c g : ℝ) • v :=
  Bundle.TotalSpace.mk_injective (F := Unit) PUnit.unit
    ((mk_pointRep (trivial ℝ G PUnit (SignRep c N)) g v).trans rfl)

/-- The character of the representation by the real character `c`. -/
theorem trace_signRep (g : G) :
    LinearMap.trace ℝ _ ((trivial ℝ G PUnit (SignRep c N)).pointFiberRep g) = N * (c g : ℝ) := by
  have h : (trivial ℝ G PUnit (SignRep c N)).pointFiberRep g =
      ((c g : ℝ) • LinearMap.id : (trivial ℝ G PUnit (SignRep c N)).PointFiber →ₗ[ℝ] _) :=
    LinearMap.ext (pointFiberRep_signRep c N g)
  rw [h, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  exact congrArg (fun k : ℕ => (k : ℝ) * (c g : ℝ))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N))

end SignRep

/-! ### The kernel -/

section Kernel

variable {G : Type} [Group G] [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MulAction G (sphere (0 : E) 1)] [ContinuousSMul G (sphere (0 : E) 1)]

/-- **An element of the kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`.** Let `c : G → {1, -1}` be a character,
let `G` act on the unit sphere of the real normed space `E` of dimension `n + 1` by `g x = c(g) x`,
and let `N = 2 ^ Φ(n)`. Then the trivial representation on `ℝᴺ` and the representation on `ℝᴺ` by
`c` define isomorphic `G`-vector bundles over the sphere (G. E. Bredon, *Introduction to Compact
Transformation Groups*, p. 363). -/
theorem pointPullback_signRep (c : G →ₜ* sphere (0 : ℝ) 1) {n : ℕ} (hE : finrank ℝ E = n + 1)
    (hact : ∀ (g : G) (x : sphere (0 : E) 1),
      ((g • x : sphere (0 : E) 1) : E) = (c g : ℝ) • (x : E)) :
    pointPullback ℝ G (sphere (0 : E) 1) (GrothendieckAddGroup.of
      (trivial ℝ G PUnit (SignRep (G := G) 1 (2 ^ adamsCliffordExp n))).cls -
        GrothendieckAddGroup.of (trivial ℝ G PUnit (SignRep c (2 ^ adamsCliffordExp n))).cls) =
      0 := by
  obtain ⟨B, hB⟩ := Embedding.exists_nonsingular_of_clifford_dvd (r := n)
    (n := 2 ^ adamsCliffordExp n) dvd_rfl
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hE, finrank_euclideanSpace_fin])
  have hinj : ∀ x : sphere (0 : E) 1, Function.Injective (B (e x)) := fun x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => (hB _ _ hv).resolve_left fun h => ?_
    exact ne_zero_of_mem_unit_sphere x (e.map_eq_zero_iff.1 h)
  let L : sphere (0 : E) 1 → SignRep (G := G) 1 (2 ^ adamsCliffordExp n) ≃ₗ[ℝ]
      SignRep c (2 ^ adamsCliffordExp n) := fun x => LinearEquiv.ofInjectiveEndo _ (hinj x)
  have hL : ∀ x v, L x v = B (e x) v := fun _ _ => rfl
  rw [map_sub, pointPullback_trivial, pointPullback_trivial, sub_eq_zero]
  refine congrArg _ (cls_eq_cls_iff.2 ⟨trivialIsoOfFamily L ?_ fun g x v => ?_⟩)
  · have h : Continuous fun p : E × EuclideanSpace ℝ (Fin (2 ^ adamsCliffordExp n)) =>
        B (e p.1) p.2 :=
      (LinearMap.toContinuousBilinearMap (B.comp e.toLinearMap)).continuous₂
    exact h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · have h1 : g • v = v := one_smul ℝ v
    rw [h1, hL, hL, hact, map_smul, map_smul]
    rfl

variable [Finite G] {χ : G →ₜ* Circle}

/-- **The kernel of `RO(ℤ₂) → KO_{ℤ₂}(Sⁿ)`.** Let the group `G` of order two act on the unit sphere
`Sⁿ` of a real normed space of dimension `n + 1` by the antipodal map. The image of the kernel of
`RO(G) → KO_G(Sⁿ)` in `R(G) = ℤ[t]/(1 - t²)` consists of the multiples of `2 ^ Φ(n) (1 - t)`, where
`Φ(n)` is the number of the integers `1 ≤ i ≤ n` which are congruent to `0`, `1`, `2` or `4` modulo
`8` (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 363). -/
theorem exists_pointPullback_eq_zero_iff (hG : Nat.card G = 2) (hχ : Function.Injective χ) {n : ℕ}
    (hE : finrank ℝ E = n + 1) (hact : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x = -x)
    (b : CyclicRepRing (Nat.card G)) :
    (∃ a : KGroup.{0, 0, 0, 0} ℝ G PUnit, pointPullback ℝ G (sphere (0 : E) 1) a = 0 ∧
      (cyclicRepEquiv χ hχ).symm (complexGroup G a) = b) ↔
        2 ^ adamsCliffordExp n * (1 - CyclicRepRing.gen (Nat.card G)) ∣ b := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact two_pow_mul_dvd_of_pointPullback_eq_zero hG hχ hE hact ha
  rintro ⟨w, rfl⟩
  obtain ⟨z, hz⟩ := CyclicRepRing.one_sub_gen_mul _ hG w
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let c : G →ₜ* sphere (0 : ℝ) 1 :=
    { realCharacter χ hG hχ with continuous_toFun := continuous_realCharacter hG hχ }
  have hc : ∀ h : G, h ≠ 1 → (c h : ℝ) = -1 := fun h hh => by
    change (χ h : ℂ).re = -1
    rw [character_eq_neg_one hG hχ hh, Complex.neg_re, Complex.one_re]
  have h0 := pointPullback_signRep (E := E) c hE fun h x => by
    by_cases hh : h = 1
    · rw [hh, one_smul, map_one]
      exact (one_smul ℝ _).symm
    · rw [hact h hh, hc h hh, neg_one_smul]
      rfl
  refine ⟨z • _, by rw [map_zsmul, h0, smul_zero], ?_⟩
  have ht : ∀ h : G, traceHom h (complexGroup G (GrothendieckAddGroup.of
      (trivial ℝ G PUnit (SignRep (G := G) 1 (2 ^ adamsCliffordExp n))).cls -
        GrothendieckAddGroup.of (trivial ℝ G PUnit (SignRep c (2 ^ adamsCliffordExp n))).cls)) =
      2 ^ adamsCliffordExp n * (1 - ((c h : ℝ) : ℂ)) := fun h => by
    rw [traceHom_complexGroup_sub, trace_signRep, trace_signRep]
    change ((_ * (1 : ℝ) - _ : ℝ) : ℂ) = _
    push_cast
    ring
  refine (eq_mul_of_traceHom hG hχ hg (e := adamsCliffordExp n) (w := z) _ ?_ ?_).trans ?_
  · rw [AddEquiv.apply_symm_apply, map_zsmul, map_zsmul, ht, map_one]
    change z • (_ * (1 - ((1 : ℝ) : ℂ))) = 0
    rw [Complex.ofReal_one, sub_self, mul_zero, smul_zero]
  · rw [AddEquiv.apply_symm_apply, map_zsmul, map_zsmul, ht, hc g hg, zsmul_eq_mul]
    push_cast
    ring
  · rw [mul_assoc, mul_assoc, hz, mul_comm (1 - _)]

end Kernel

end TopComb
