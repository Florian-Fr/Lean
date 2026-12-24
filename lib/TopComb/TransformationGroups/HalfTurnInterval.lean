module

public import TopComb.TransformationGroups.HalfTurnSpace
public import TopComb.TransformationGroups.SpaceOverParts

/-!
# `S^{n-1} × S^{n-1}` as an `O(n)`-space over `I`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(p. 263): for `(G, K, H) = (O(n), O(n - 1), O(n - 2))`, `n ≥ 2`, `X = I` and `B = {0, 1}`, the
diagonal action of `O(n)` on `S^{n-1} × S^{n-1}` is a `G`-space over `I`.

* `TopComb.torusSection hn α = (e₀, cos α e₀ + sin α e₁)`: the cross section `{x₀} × C₊`
  (Bredon, p. 264), with `x · y = cos α` (`TopComb.inner_torusSection`).
* `TopComb.SigmaTorus.intervalMap`: the projection `(x, y) ↦ (1 - x · y)/2 ∈ I`; `0` corresponds
  to `y = x` and `1` to `y = -x`. Its fibers are the orbits, and the cross section meets every
  fiber (`TopComb.intervalMap_torusSection`).
* `TopComb.intervalOrbitStructure n`: type `O(n - 1)` at the end points `0, 1` and `O(n - 2)` on
  the interior; `TopComb.SigmaTorus.orbitTypeOf_eq` and `TopComb.sigmaTorusSpaceOver`: the torus
  is an `O(n)`-space over `I`.
* `TopComb.intervalCollar`: a collar of `B = {0, 1}` (indexed by `Bool`) in `I`, with
  `c(0, s) = s/5`, `c(1, s) = 1 - s/5`; the orbit structure has type `O(n - 1)` on `B` and
  `O(n - 2)` off `B` (`TopComb.intervalOrbitStructure_bottom`,
  `TopComb.intervalOrbitStructure_of_notMem`).
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix unitInterval

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### The cross section `{x₀} × C₊` -/

section Section

variable (hn : 2 ≤ n)

theorem norm_cos_smul_add_sin_smul (α : ℝ) :
    ‖Real.cos α • sigmaE0 hn + Real.sin α • sigmaE1 hn‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [norm_sq_sigmaE, Real.cos_sq_add_sin_sq, one_pow]

/-- **The cross section** `(x₀, y)`, `y = cos α e₀ + sin α e₁` (Bredon, p. 264). -/
def torusSection (α : ℝ) : SigmaTorus n :=
  SigmaTorus.mk (sigmaE0 hn) (Real.cos α • sigmaE0 hn + Real.sin α • sigmaE1 hn) (norm_sigmaE0 hn)
    (norm_cos_smul_add_sin_smul hn α)

@[simp] theorem torusSection_fst (α : ℝ) : (torusSection hn α).fst = sigmaE0 hn :=
  rfl

@[simp] theorem torusSection_snd (α : ℝ) :
    (torusSection hn α).snd = Real.cos α • sigmaE0 hn + Real.sin α • sigmaE1 hn :=
  rfl

theorem inner_torusSection (α : ℝ) : (torusSection hn α).inner = Real.cos α :=
  inner_sigmaE hn _ _

end Section

/-! ### The projection to `I` -/

namespace SigmaTorus

theorem abs_inner_le_one (a : SigmaTorus n) : |a.inner| ≤ 1 := by
  have h := abs_real_inner_le_norm a.fst a.snd
  rwa [a.norm_fst, a.norm_snd, one_mul] at h

/-- The coordinate `(1 - x · y)/2 ∈ [0, 1]` of a point of the torus. -/
def intervalCoord (a : SigmaTorus n) : ℝ := (1 - a.inner) / 2

theorem intervalCoord_mem (a : SigmaTorus n) : a.intervalCoord ∈ I := by
  have h := abs_le.1 a.abs_inner_le_one
  constructor <;> unfold intervalCoord <;> linarith [h.1, h.2]

/-- **The projection `S^{n-1} × S^{n-1} → I`**, `(x, y) ↦ (1 - x · y)/2`. -/
def intervalMap : C(SigmaTorus n, I) :=
  ⟨fun a => ⟨a.intervalCoord, a.intervalCoord_mem⟩,
    ((continuous_const.sub continuous_inner).div_const 2).subtype_mk _⟩

@[simp] theorem coe_intervalMap (a : SigmaTorus n) :
    (intervalMap a : ℝ) = (1 - a.inner) / 2 :=
  rfl

theorem inner_smul (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    (A • a).inner = a.inner :=
  inner_orthogonalGroup_smul A _ _

theorem intervalMap_smul (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    intervalMap (A • a) = intervalMap a :=
  Subtype.ext (by rw [coe_intervalMap, coe_intervalMap, inner_smul])

theorem inner_eq_of_intervalMap_eq {a b : SigmaTorus n} (h : intervalMap a = intervalMap b) :
    a.inner = b.inner := by
  have := congrArg Subtype.val h
  rw [coe_intervalMap, coe_intervalMap] at this
  linarith

/-- **Points with the same `x · y` lie in one orbit.** -/
theorem exists_smul_eq_of_inner_eq {a b : SigmaTorus n} (h : a.inner = b.inner) :
    ∃ A : orthogonalGroup (Fin n) ℝ, A • a = b := by
  obtain ⟨A, hA⟩ := SigmaPiece.exists_smul_eq (p := a.val) (q := b.val)
    (by rw [halfDiskCoord_eq, halfDiskCoord_eq, h])
  exact ⟨A, val_injective hA⟩

theorem stabilizer_eq (a : SigmaTorus n) :
    stabilizer (orthogonalGroup (Fin n) ℝ) a = stabilizer (orthogonalGroup (Fin n) ℝ) a.val := by
  ext A
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  exact ⟨fun h => congrArg val h, fun h => val_injective h⟩

end SigmaTorus

theorem intervalMap_torusSection (hn : 2 ≤ n) (t : I) :
    SigmaTorus.intervalMap (torusSection hn (Real.arccos (1 - 2 * t))) = t := by
  refine Subtype.ext ?_
  rw [SigmaTorus.coe_intervalMap, inner_torusSection,
    Real.cos_arccos (by linarith [t.2.2]) (by linarith [t.2.1])]
  ring

/-! ### The orbit structure of `I` -/

open Classical in
variable (n) in
/-- **The orbit structure of `I`** (Bredon, p. 263): type `O(n - 1)` at `0` and `1`, type
`O(n - 2)` on the interior. -/
def intervalOrbitStructure (t : I) : OrbitType (orthogonalGroup (Fin n) ℝ) :=
  if t = 0 ∨ t = 1 then OrbitType.mk (orthogonalStabilizer n 1)
  else OrbitType.mk (orthogonalStabilizer n 2)

theorem SigmaTorus.halfDiskCoord_im_eq_zero_iff (a : SigmaTorus n) :
    a.val.halfDiskCoord.im = 0 ↔ intervalMap a = 0 ∨ intervalMap a = 1 := by
  have h := abs_le.1 a.abs_inner_le_one
  rw [halfDiskCoord_eq]
  change √(1 - a.inner ^ 2) = 0 ↔ _
  rw [Real.sqrt_eq_zero', Subtype.ext_iff, Subtype.ext_iff, coe_intervalMap, Set.Icc.coe_zero,
    Set.Icc.coe_one]
  constructor
  · intro h2
    have h3 : (a.inner - 1) * (a.inner + 1) = 0 := by nlinarith [h.1, h.2]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left
      linarith
    · right
      linarith
  · rintro (h2 | h2) <;> nlinarith

/-- **The isotropy groups of `S^{n-1} × S^{n-1}`** (Bredon, p. 263): conjugate to `O(n - 1)` over
the end points of `I` and to `O(n - 2)` over its interior. -/
theorem SigmaTorus.orbitTypeOf_eq (hn : 2 ≤ n) (a : SigmaTorus n) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) a = intervalOrbitStructure n (intervalMap a) := by
  rw [orbitTypeOf, stabilizer_eq, ← orbitTypeOf, SigmaPiece.orbitTypeOf_eq hn,
    intervalOrbitStructure]
  exact if_congr (halfDiskCoord_im_eq_zero_iff a) rfl rfl

/-- **`S^{n-1} × S^{n-1}` is an `O(n)`-space over `I`** (Bredon, p. 263): the diagonal action,
with projection `(x, y) ↦ (1 - x · y)/2`, orbit type `O(n - 1)` over `{0, 1}` and `O(n - 2)` over
the interior. -/
def sigmaTorusSpaceOver (hn : 2 ≤ n) : SpaceOver (intervalOrbitStructure n) (SigmaTorus n) where
  homeo := orbitHomeomorphOfFibers SigmaTorus.intervalMap SigmaTorus.intervalMap_smul
    (fun _ _ h => SigmaTorus.exists_smul_eq_of_inner_eq (SigmaTorus.inner_eq_of_intervalMap_eq h))
    fun t => ⟨_, intervalMap_torusSection hn t⟩
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with | h a => ?_
    rw [orbitStructure_mk, SigmaTorus.orbitTypeOf_eq hn]
    rfl

theorem sigmaTorusSpaceOver_proj (hn : 2 ≤ n) (a : SigmaTorus n) :
    (sigmaTorusSpaceOver hn).proj a = SigmaTorus.intervalMap a :=
  rfl

/-- The self-equivalences of `S^{n-1} × S^{n-1}` over `I` are those of
`TopComb.halfTurnGroup n`: an equivariant self-homeomorphism lies over `I` exactly when it
preserves `x · y`. -/
theorem mem_halfTurnGroup_iff_proj (hn : 2 ≤ n) {φ : SigmaTorus n ≃ₜ SigmaTorus n} :
    φ ∈ halfTurnGroup n ↔ (∀ (A : orthogonalGroup (Fin n) ℝ) a, φ (A • a) = A • φ a) ∧
      ∀ a, (sigmaTorusSpaceOver hn).proj (φ a) = (sigmaTorusSpaceOver hn).proj a := by
  rw [mem_halfTurnGroup]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  rw [sigmaTorusSpaceOver_proj, sigmaTorusSpaceOver_proj]
  exact ⟨fun h => Subtype.ext (by rw [SigmaTorus.coe_intervalMap, SigmaTorus.coe_intervalMap, h]),
    SigmaTorus.inner_eq_of_intervalMap_eq⟩

/-! ### The collar of `B = {0, 1}` in `I` -/

/-- The collar map `Bool × [0, 2] → I`: `(false, s) ↦ s/5`, `(true, s) ↦ 1 - s/5`. -/
def intervalCollarFun (p : Bool × Icc (0 : ℝ) 2) : I :=
  ⟨if p.1 then 1 - (p.2 : ℝ) / 5 else (p.2 : ℝ) / 5, by
    have h := p.2.2
    split_ifs <;> constructor <;> linarith [h.1, h.2]⟩

theorem coe_intervalCollarFun_false (s : Icc (0 : ℝ) 2) :
    (intervalCollarFun (false, s) : ℝ) = s / 5 :=
  rfl

theorem coe_intervalCollarFun_true (s : Icc (0 : ℝ) 2) :
    (intervalCollarFun (true, s) : ℝ) = 1 - s / 5 :=
  rfl

theorem continuous_intervalCollarFun : Continuous intervalCollarFun := by
  refine continuous_prod_of_discrete_left.2 fun b => ?_
  refine Continuous.subtype_mk ?_ _
  cases b
  · exact continuous_subtype_val.div_const 5
  · exact continuous_const.sub (continuous_subtype_val.div_const 5)

theorem injective_intervalCollarFun : Function.Injective intervalCollarFun := by
  rintro ⟨b, s⟩ ⟨b', s'⟩ h
  have h' := congrArg Subtype.val h
  have hs := s.2
  have hs' := s'.2
  cases b <;> cases b' <;>
    simp only [coe_intervalCollarFun_false, coe_intervalCollarFun_true] at h'
  · exact Prod.ext rfl (Subtype.ext (by linarith))
  · linarith [hs.2, hs'.2]
  · linarith [hs.2, hs'.2]
  · exact Prod.ext rfl (Subtype.ext (by linarith))

theorem image_intervalCollarFun_lt :
    intervalCollarFun '' {p | (p.2 : ℝ) < 2} = {t : I | (t : ℝ) < 2 / 5 ∨ 3 / 5 < (t : ℝ)} := by
  ext t
  constructor
  · rintro ⟨⟨b, s⟩, hs, rfl⟩
    have h0 := s.2.1
    change (s : ℝ) < 2 at hs
    cases b
    · left
      rw [coe_intervalCollarFun_false]
      linarith
    · right
      rw [coe_intervalCollarFun_true]
      linarith
  · rintro (ht | ht)
    · refine ⟨(false, ⟨5 * t, by linarith [t.2.1], by linarith⟩), (by
        change 5 * (t : ℝ) < 2
        linarith), Subtype.ext ?_⟩
      rw [coe_intervalCollarFun_false]
      ring
    · refine ⟨(true, ⟨5 * (1 - t), by linarith [t.2.2], by linarith⟩), (by
        change 5 * (1 - (t : ℝ)) < 2
        linarith), Subtype.ext ?_⟩
      rw [coe_intervalCollarFun_true]
      ring

/-- **The collar of `B = {0, 1}` in `I`** (Bredon, p. 263, `X = I`, `B = {0, 1}`): the two
components of `B` are indexed by `Bool`, with `c(false, s) = s/5` and `c(true, s) = 1 - s/5`. -/
def intervalCollar : BoundaryCollar Bool I where
  toFun := ⟨intervalCollarFun, continuous_intervalCollarFun⟩
  isClosedEmbedding := continuous_intervalCollarFun.isClosedEmbedding injective_intervalCollarFun
  isOpen_image_lt := by
    change IsOpen (intervalCollarFun '' _)
    rw [image_intervalCollarFun_lt]
    exact (isOpen_lt continuous_subtype_val continuous_const).union
      (isOpen_lt continuous_const continuous_subtype_val)

theorem intervalCollar_bottom (b : Bool) :
    intervalCollar.bottom b = if b then 1 else 0 := by
  refine Subtype.ext ?_
  rw [BoundaryCollar.bottom_apply, BoundaryCollar.onI_apply]
  cases b
  · change (0 : ℝ) / 5 = _
    simp
  · change 1 - (0 : ℝ) / 5 = _
    simp

theorem range_intervalCollar_bottom : range intervalCollar.bottom = {0, 1} := by
  ext t
  simp only [mem_range, intervalCollar_bottom, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- The orbit structure of `I` has type `O(n - 1)` on `B = {0, 1}`. -/
theorem intervalOrbitStructure_bottom (b : Bool) :
    intervalOrbitStructure n (intervalCollar.bottom b) =
      OrbitType.mk (orthogonalStabilizer n 1) := by
  rw [intervalOrbitStructure, ite_eq_left]
  rw [intervalCollar_bottom]
  cases b <;> simp

/-- The orbit structure of `I` has type `O(n - 2)` off `B = {0, 1}`. -/
theorem intervalOrbitStructure_of_notMem {t : I} (ht : t ∉ range intervalCollar.bottom) :
    intervalOrbitStructure n t = OrbitType.mk (orthogonalStabilizer n 2) := by
  rw [range_intervalCollar_bottom] at ht
  rw [intervalOrbitStructure, ite_eq_right]
  simpa only [mem_insert_iff, mem_singleton_iff] using ht

end TopComb
