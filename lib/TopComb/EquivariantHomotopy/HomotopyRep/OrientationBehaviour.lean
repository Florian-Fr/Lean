module

public import TopComb.EquivariantHomotopy.HomotopyRep.Degree
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.GCW.Weyl

/-!
# The orientation behaviour of a homotopy representation

Tom Dieck, *Transformation Groups*, II(10.4) and (10.6), p. 169. If `X^H` is a homotopy
`(n - 1)`-sphere, then `WH = NH/H` acts on the infinite cyclic group `H^n(CX^H, X^H; ℤ)` by
signs.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

universe u v

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology

variable {G : Type v} [Group G] {X Y : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

instance : ContinuousConstSMul G (PairJoin X Y) where
  continuous_const_smul g := (PairJoin.map ⟨fun x : X => g • x, continuous_const_smul g⟩
    ⟨fun y : Y => g • y, continuous_const_smul g⟩).continuous

theorem homotopic_of_eq {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {f g : C(S, T)}
    (h : ∀ x, f x = g x) : f.Homotopic g := by
  rw [ContinuousMap.ext h]

/-- The translation of `X^H` by an element of `WH`. -/
def weylTranslate (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (H : Subgroup G) (w : NormalizerQuotient H) : C(fixedPoints H X, fixedPoints H X) where
  toFun x := w • x
  continuous_toFun := by
    induction w using QuotientGroup.induction_on with | H n =>
    exact ((continuous_const_smul (n : G)).comp continuous_subtype_val).subtype_mk _

/-- **The orientation behaviour** `e_{X,H} : WH → ℤˣ` (display (10.4)), for a fixed set `X^H`
which is a homotopy `(n - 1)`-sphere: `w` is sent to the sign by which translation by `w` acts
on `H^n(CX^H, X^H; ℤ)`. -/
def orientationBehaviour (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : Subgroup G) (n : ℕ) : NormalizerQuotient H →* ℤˣ :=
  MonoidHom.toHomUnits
    { toFun := fun w => degree n (weylTranslate X H w)
      map_one' := by
        rw [← degree_id (X := fixedPoints H X) n]
        exact congrArg _ (ContinuousMap.ext fun x => one_smul _ x)
      map_mul' := fun w w' => by
        rw [← degree_comp]
        exact congrArg _ (ContinuousMap.ext fun x => mul_smul w w' x) }

variable {H : Subgroup G} {m n : ℕ}

theorem coe_orientationBehaviour (w : NormalizerQuotient H) :
    (orientationBehaviour X H n w : ℤ) = degree n (weylTranslate X H w) := rfl

/-- Every class, in particular every generator, is multiplied by the orientation behaviour. -/
theorem pull_weylTranslate (h : HasIndex (fixedPoints H X) n) (w : NormalizerQuotient H)
    (z : ConeH (fixedPoints H X) n) :
    pull (weylTranslate X H w) n z = (orientationBehaviour X H n w : ℤ) • z :=
  pull_eq_smul h _ z

/-- The orientation behaviour is trivial at subgroups with empty fixed set. -/
theorem orientationBehaviour_of_isEmpty [IsEmpty (fixedPoints H X)] (n : ℕ) :
    orientationBehaviour X H n = 1 := by
  refine MonoidHom.ext fun w => Units.ext ?_
  rw [coe_orientationBehaviour, degree_homotopic n (homotopic_of_eq fun x => isEmptyElim x),
    degree_id]
  rfl

/-- The orientation behaviour is an invariant of the G-homotopy type. -/
theorem orientationBehaviour_congr (h : GHomotopyEquivalent G X Y) (H : Subgroup G) (n : ℕ) :
    orientationBehaviour X H n = orientationBehaviour Y H n := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  refine MonoidHom.ext fun w => Units.ext ?_
  rw [coe_orientationBehaviour, coe_orientationBehaviour]
  refine degree_conj n (fixedHomotopyEquiv f g h₁ h₂ H) _ _ ?_
  refine homotopic_of_eq fun x => ?_
  induction w using QuotientGroup.induction_on with | H k =>
  exact Subtype.ext (f.2 (k : G) x.1)

/-! ### Conjugate subgroups -/

variable {K : Subgroup G}

theorem mem_conj_iff {g : G} (hK : H.map (MulAut.conj g).toMonoidHom = K) (x : G) :
    x ∈ K ↔ g⁻¹ * x * g ∈ H := by
  rw [← hK, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- Left translation `l_g : X^H → X^K` for `K = gHg⁻¹`. -/
def conjTranslate (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (hK : H.map (MulAut.conj g).toMonoidHom = K) :
    fixedPoints H X ≃ₜ fixedPoints K X :=
  (conjugateFixed H g).trans (Homeomorph.setCongr (by rw [hK]))

@[simp] theorem coe_conjTranslate (g : G) (hK : H.map (MulAut.conj g).toMonoidHom = K)
    (x : fixedPoints H X) : (conjTranslate X g hK x : X) = g • (x : X) := rfl

/-- The isomorphism `c_g : NH → NK`, `n ↦ gng⁻¹`, for `K = gHg⁻¹`. -/
def normalizerConj (g : G) (hK : H.map (MulAut.conj g).toMonoidHom = K) :
    Subgroup.normalizer (H : Set G) ≃* Subgroup.normalizer (K : Set G) :=
  ((MulAut.conj g).subgroupMap _).trans (MulEquiv.subgroupCongr (by
    rw [← hK]
    exact Subgroup.map_equiv_normalizer_eq H (MulAut.conj g)))

/-- The isomorphism `c_g : WH → WK`, `nH ↦ gng⁻¹K`, for `K = gHg⁻¹`. -/
def weylConj (g : G) (hK : H.map (MulAut.conj g).toMonoidHom = K) :
    NormalizerQuotient H ≃* NormalizerQuotient K :=
  QuotientGroup.congr _ _ (normalizerConj g hK) (by
    ext y
    refine (Subgroup.mem_map_equiv (f := normalizerConj g hK)).trans ?_
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, mem_conj_iff hK]
    rfl)

/-- `e_{X,K} ∘ c_g = e_{X,H}` for `K = gHg⁻¹` (p. 169). -/
theorem orientationBehaviour_weylConj (g : G) (hK : H.map (MulAut.conj g).toMonoidHom = K)
    (n : ℕ) : (orientationBehaviour X K n).comp (weylConj g hK).toMonoidHom =
      orientationBehaviour X H n := by
  refine MonoidHom.ext fun w => Units.ext ?_
  refine (degree_conj n (conjTranslate X g hK).toHomotopyEquiv (weylTranslate X H w)
    (weylTranslate X K (weylConj g hK w)) ?_).symm
  refine homotopic_of_eq fun x => ?_
  induction w using QuotientGroup.induction_on with | H k =>
  apply Subtype.ext
  change g • (k : G) • (x : X) = (g * k * g⁻¹) • g • (x : X)
  rw [mul_smul, inv_smul_smul, mul_smul]

theorem map_conj_mul (g : G) (k : Subgroup.normalizer (H : Set G)) :
    H.map (MulAut.conj (g * k)).toMonoidHom = H.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_conj_iff rfl, mem_conj_iff rfl, Subgroup.mem_normalizer_iff''.mp k.2 (g⁻¹ * x * g)]
  simp only [mul_inv_rev, mul_assoc]

theorem pull_conjTranslate_mul (g : G) (hK : H.map (MulAut.conj g).toMonoidHom = K)
    (k : Subgroup.normalizer (H : Set G)) (hK' : H.map (MulAut.conj (g * k)).toMonoidHom = K) :
    pull (conjTranslate X (g * k) hK' : C(fixedPoints H X, fixedPoints K X)) n =
      pull (weylTranslate X H k) n ∘ₗ
        pull (conjTranslate X g hK : C(fixedPoints H X, fixedPoints K X)) n := by
  rw [← pull_comp]
  congr 1
  exact ContinuousMap.ext fun x => Subtype.ext (mul_smul g (k : G) (x : X))

/-- The isomorphism `l_g^* : H^n(CX^K, X^K) → H^n(CX^H, X^H)` does not depend on the choice of
`g` with `gHg⁻¹ = K` exactly if `e_{X,H}` is trivial (p. 169). -/
theorem pull_conjTranslate_independent_iff (h : HasIndex (fixedPoints H X) n) (g : G)
    (hK : H.map (MulAut.conj g).toMonoidHom = K) :
    (∀ (g' : G) (hK' : H.map (MulAut.conj g').toMonoidHom = K),
      pull (conjTranslate X g' hK' : C(fixedPoints H X, fixedPoints K X)) n =
        pull (conjTranslate X g hK : C(fixedPoints H X, fixedPoints K X)) n) ↔
      orientationBehaviour X H n = 1 := by
  constructor
  · intro hg
    refine MonoidHom.ext fun w => Units.ext ?_
    induction w using QuotientGroup.induction_on with | H k =>
    obtain ⟨a⟩ := nonempty_equiv_int h
    let E := pullEquiv (conjTranslate X g hK).toHomotopyEquiv n
    have hK' := (map_conj_mul g k).trans hK
    have h₁ := LinearMap.congr_fun ((pull_conjTranslate_mul g hK k hK').symm.trans
      (hg _ hK')) (E.symm (a.symm 1))
    have h₂ : pull (conjTranslate X g hK : C(fixedPoints H X, fixedPoints K X)) n
        (E.symm (a.symm 1)) = a.symm 1 := E.apply_symm_apply _
    rw [LinearMap.comp_apply, h₂, pull_weylTranslate h] at h₁
    have h₃ := congrArg a h₁
    rw [map_zsmul, a.apply_symm_apply, smul_eq_mul, mul_one] at h₃
    exact h₃
  · intro he g' hK'
    have hk : g⁻¹ * g' ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff'']
      intro x
      have h₂ := (mem_conj_iff hK (g * x * g⁻¹)).symm.trans (mem_conj_iff hK' _)
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h₂
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using h₂
    obtain ⟨k, rfl⟩ : ∃ k : Subgroup.normalizer (H : Set G), g' = g * k :=
      ⟨⟨g⁻¹ * g', hk⟩, by simp⟩
    rw [pull_conjTranslate_mul g hK]
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.comp_apply, pull_weylTranslate h, he]
    exact one_smul _ _

/-! ### Joins -/

/-- **Display (10.6):** the orientation behaviour of a join is the pointwise product. -/
theorem orientationBehaviour_join (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) :
    orientationBehaviour (PairJoin X Y) H (m + n) =
      orientationBehaviour X H m * orientationBehaviour Y H n := by
  refine MonoidHom.ext fun w => Units.ext ?_
  rw [MonoidHom.mul_apply, Units.val_mul, coe_orientationBehaviour, coe_orientationBehaviour,
    coe_orientationBehaviour, ← degree_map hX hY]
  refine degree_conj (m + n) (PairJoin.fixed H).toHomotopyEquiv _ _ ?_
  refine homotopic_of_eq fun x => ?_
  induction w using QuotientGroup.induction_on with | H k =>
  exact PairJoin.ext rfl (fun _ _ => rfl) fun _ _ => rfl

end TopComb.HomotopyRep
