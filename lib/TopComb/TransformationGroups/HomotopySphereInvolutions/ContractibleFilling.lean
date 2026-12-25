module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TopComb.TransformationGroups.HomotopySphereInvolutions.EndMaps
public import TopComb.TransformationGroups.HomotopySphereInvolutions.FixedSets
public import TopComb.TransformationGroups.HomotopySphereInvolutions.PointRemoval
public import TopComb.TransformationGroups.SphereInvolutions.Inverse

/-!
# Involutions of contractible manifolds

Let `Y` be a contractible manifold without boundary with a smooth involution that is, outside a
compact set, the product of an involution `B` of a closed manifold with a half-line. Then `B` is
`L`-equivalent to the linear involution of the sphere.

* `TopComb.SmoothInvolution.lEquivalent_linear_of_chart`: the statement for an involution that is
  linear in a given ball;
* `TopComb.SmoothInvolution.lEquivalent_linear_of_end`: the general statement.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

open DifferentialGeometry.Topology

namespace TopComb

section Split

variable {n k : ℕ}

/-- **The splitting `ℝⁿ⁺¹ = ℝⁿ × ℝ`** with the first coordinate as the last factor. -/
def splitFirstCoord (n : ℕ) : Euc (n + 1) ≃ₘ^∞⟮𝓡 (n + 1), modelQ n⟯ (Euc n × ℝ) where
  toFun y := (tailVec y, y 0)
  invFun p := WithLp.toLp 2 (Fin.cons p.2 p.1)
  left_inv y := euc_ext rfl rfl
  right_inv p := rfl
  contMDiff_toFun := contDiff_tailVec.contMDiff.prodMk
    (EuclideanSpace.proj (0 : Fin (n + 1)) : Euc (n + 1) →L[ℝ] ℝ).contDiff.contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun p : Euc n × ℝ =>
        (WithLp.toLp 2 (Fin.cons p.2 p.1) : Euc (n + 1)) :=
      contDiff_euclidean.2 fun i => Fin.cases contDiff_snd
        (fun i => (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).contDiff.comp contDiff_fst) i
    have h1 := h.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1

theorem tailVec_linInvolution (y : Euc (n + 1)) :
    tailVec (linInvolution (n + 1) (k + 1) y) = linInvolution n k (tailVec y) := by
  ext i
  change linInvolution (n + 1) (k + 1) y i.succ = _
  simp only [linInvolution_apply, Fin.val_succ, Nat.add_lt_add_iff_right]
  rfl

theorem linInvolution_apply_zero (y : Euc (n + 1)) :
    linInvolution (n + 1) (k + 1) y 0 = y 0 := by
  simp [linInvolution_apply]

end Split

namespace SmoothInvolution

variable {n k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N]
  [IsManifold (𝓡 n) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : Y → Y} {o : FixedOrientation I (id : Y → Y) (n + 1)} {o' : FixedOrientation I J (k + 1)}
  {B : SmoothInvolution n k N} {e₁ : N × ℝ → Y} {θ : Euc (n + 1) → Y}

/-- An object on the sphere with the linear involution is equivalent to the linear object. -/
theorem equivalent_linear_of_apply (hk0 : k ≠ 0) (hk : k < n) {A : SmoothInvolution n k (USph n)}
    (hA : ∀ x, A x = linSph n k x) :
    A.Equivalent (SphereInvolution.linear hk0 hk.le).toSmoothInvolution := by
  let A' : SphereInvolution n k := { A with }
  obtain ⟨h, h1, h2, h3⟩ := SphereInvolution.equivalent_linear hk0 hk (B := A') hA
  exact ⟨h, h1, h2, h3⟩

theorem image_eq_preimage_val {P W : Type*} {O : Set W} {e : P → W} {e' : P → O} {U S : Set P}
    (h : ∀ p ∈ U, (e' p : W) = e p) (hS : S ⊆ U) : e' '' S = Subtype.val ⁻¹' (e '' S) := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (h p (hS hp)).symm⟩
  · rintro ⟨p, hp, hw⟩
    exact ⟨p, hp, Subtype.ext ((h p (hS hp)).trans hw)⟩

/-- **Involutions of contractible manifolds that are linear in a ball.** -/
theorem lEquivalent_linear_of_chart [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Y]
    [SecondCountableTopology Y] [ContractibleSpace Y] [CompactSpace N] [T2Space N]
    [SimplyConnectedSpace N] (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n) (hdim : finrank ℝ E = n + 1)
    (hJ : ContMDiff I I ∞ J) (hJi : Involutive J) (hB : B.IsEnd o o' e₁ (Ioi 0))
    (hc₁ : ∀ s > 0, IsClosed (e₁ '' {p | s ≤ p.2})) (hK : IsCompact (e₁ '' {p | 2 < p.2})ᶜ)
    (hθ : IsLocalDiffeomorph (𝓡 (n + 1)) I ∞ θ) (hθi : Injective θ)
    (hθJ : ∀ y, θ (linInvolution (n + 1) (k + 1) y) = J (θ y))
    (hd : ∀ y p, 0 < p.2 → θ y ≠ e₁ p) :
    B.LEquivalent (SphereInvolution.linear hk0 hk.le).toSmoothInvolution := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero k := ⟨hk0⟩
  have hsc : SimplyConnectedSpace (USph n) :=
    TauCeti.simplyConnectedSpace_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast by lia) 0 zero_le_one
  have hθo : IsOpenEmbedding θ :=
    .of_continuous_injective_isOpenMap hθ.contMDiff.continuous hθi hθ.isOpenMap
  -- The lower end.
  let L := (SphereInvolution.linear hk0 hk.le).toSmoothInvolution (n := n)
  have he₀ : IsLocalDiffeomorph (modelQ n) I ∞ (θ ∘ expPolar n) := fun p =>
    (isLocalDiffeomorph_expPolar p).comp (hg := hθ _)
  have he₀c : ∀ x t, (θ ∘ expPolar n) (L x, t) = J ((θ ∘ expPolar n) (x, t)) := fun x t =>
    (congrArg θ (expPolar_linS (m := k + 1) x t)).trans (hθJ _)
  obtain ⟨A, hAL, hA⟩ := exists_isEnd L
    (SphereInvolution.isPreconnected_fixed hk0 hk (SphereInvolution.linear hk0 hk.le))
    (hJ.mdifferentiable (by simp)) he₀ (hθi.comp injective_expPolar) he₀c o o'
  have hAl : A.Equivalent (SphereInvolution.linear hk0 hk.le).toSmoothInvolution :=
    equivalent_linear_of_apply hk0 hk hAL
  -- The complement of the centre of the ball.
  have h0J : J (θ 0) = θ 0 := by rw [← hθJ, map_zero]
  let O : TopologicalSpace.Opens Y := ⟨{θ 0}ᶜ, isOpen_compl_singleton⟩
  have hO₀ : ∀ p : USph n × ℝ, p.2 ∈ Iio (0 : ℝ) → (θ ∘ expPolar n) p ∈ O := fun p _ h =>
    expPolar_ne_zero p (hθi h)
  have hO₁ : ∀ p : N × ℝ, p.2 ∈ Ioi (0 : ℝ) → e₁ p ∈ O := fun p hp h => hd 0 p hp h.symm
  let J' : O → O := fun w => ⟨J w, fun h => w.2 (by
    have h1 : J (J w) = J (θ 0) := congrArg J h
    rw [hJi, h0J] at h1
    exact h1)⟩
  obtain ⟨x₀, -⟩ := L.exists_apply_eq
  let w₀ : O := ⟨_, hO₀ (x₀, -1) (by norm_num)⟩
  obtain ⟨hs, d₀, hd₀, hD₀⟩ := (hA.mono (subset_univ (Iio 0))).exists_restrict isOpen_Iio O hO₀ hJ
    (J' := J') (fun _ => rfl) w₀
  obtain ⟨hs', d₁, hd₁, hD₁⟩ := hB.exists_restrict isOpen_Ioi O hO₁ hJ (J' := J') (fun _ => rfl) w₀
  have hball : ∀ {S : Set ℝ} {T : Set (Euc (n + 1))},
      (∀ y ≠ 0, y ∈ T ↔ Real.log ‖y‖ ∈ S) → 0 ∉ T →
        (θ ∘ expPolar n) '' {p | p.2 ∈ S} = θ '' T := fun {S T} hST h0 => by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, (hST _ (expPolar_ne_zero p)).2 ?_, rfl⟩
      rw [norm_expPolar, Real.log_exp]
      exact hp
    · rintro ⟨y, hy, rfl⟩
      have h1 : y ≠ 0 := fun h => h0 (h ▸ hy)
      exact ⟨(sphNormalize n y, Real.log ‖y‖), (hST y h1).1 hy,
        congrArg θ (expPolar_sphNormalize h1)⟩
  have him₀ : ∀ {S : Set ℝ} {T : Set (Euc (n + 1))}, S ⊆ Iio 0 →
      (∀ y ≠ 0, y ∈ T ↔ Real.log ‖y‖ ∈ S) →
        d₀ '' {p | p.2 ∈ S} = Subtype.val ⁻¹' (θ '' T) := fun {S T} hS hST => by
    rw [image_eq_preimage_val (U := {p | p.2 ∈ Iio (0 : ℝ)}) hd₀ fun p hp => hS hp,
      hball (T := T \ {0}) (fun y hy => (and_iff_left hy).trans (hST y hy)) fun h => h.2 rfl]
    ext w
    refine ⟨fun ⟨y, hy, h⟩ => ⟨y, hy.1, h⟩, fun ⟨y, hy, h⟩ => ⟨y, ⟨hy, fun h0 => w.2 ?_⟩, h⟩⟩
    rw [mem_singleton_iff] at h0
    rw [← h, h0]
    rfl
  have him₁ : ∀ {S : Set (N × ℝ)}, (∀ p ∈ S, 0 < p.2) →
      d₁ '' S = Subtype.val ⁻¹' (e₁ '' S) := fun {S} hS =>
    image_eq_preimage_val (U := {p | p.2 ∈ Ioi (0 : ℝ)}) hd₁ fun p hp => hS p hp
  have hlt : ∀ r : ℝ, ∀ y ≠ 0, y ∈ ball (0 : Euc (n + 1)) (Real.exp r) ↔ Real.log ‖y‖ ∈ Iio r :=
    fun r y hy => by
      rw [mem_ball_zero_iff, mem_Iio, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hy)]
  have hle : ∀ r : ℝ, ∀ y ≠ 0,
      y ∈ closedBall (0 : Euc (n + 1)) (Real.exp r) ↔ Real.log ‖y‖ ∈ Iic r := fun r y hy => by
    rw [mem_closedBall_zero_iff, mem_Iic, Real.log_le_iff_le_exp (norm_pos_iff.2 hy)]
  have : SimplyConnectedSpace Y := inferInstance
  have hW : SimplyConnectedSpace O := simplyConnectedSpace_compl_point hθo (by omega)
  have : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  have hsig : SigmaCompactSpace O := inferInstance
  refine LEquivalent.symm ((LEquivalent.symm hAl.lEquivalent).trans
    (lEquivalent_of_ends h5 hdim hs (fun w => Subtype.ext (hJi w)) hD₀ hD₁
      (fun p q hp hq h => ?_) (fun s hs => ?_) (fun s hs => ?_) ?_ ?_))
  · have h1 := (hd₀ p hp).symm.trans ((congrArg Subtype.val h).trans (hd₁ q hq))
    exact hd _ q hq h1
  · have h1 := him₀ (S := Iic s) (fun t ht => lt_of_le_of_lt ht hs) (hle s)
    change IsClosed (d₀ '' {p | p.2 ∈ Iic s})
    rw [h1]
    exact ((isCompact_closedBall _ _).image hθo.continuous).isClosed.preimage continuous_subtype_val
  · rw [him₁ fun p hp => lt_of_lt_of_le hs hp]
    exact (hc₁ s hs).preimage continuous_subtype_val
  · have h1 := him₀ (S := Iio (-2)) (fun t ht => lt_trans ht (by norm_num)) (hlt (-2))
    change IsCompact (d₀ '' {p | p.2 ∈ Iio (-2)} ∪ d₁ '' {p | 2 < p.2})ᶜ
    rw [h1, him₁ fun p (hp : 2 < p.2) => lt_trans two_pos hp, ← preimage_union, ← preimage_compl]
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 ?_
    · rw [Subtype.range_coe]
      exact compl_subset_compl.2 (singleton_subset_iff.2
        (Or.inl ⟨0, mem_ball_self (Real.exp_pos _), rfl⟩))
    · rw [compl_union, inter_comm]
      exact hK.inter_right (hθo.isOpenMap _ isOpen_ball).isClosed_compl
  · rw [him₀ (S := Iio 0) (T := ball 0 1) subset_rfl (by simpa using hlt 0)]
    exact relHomologyVanishes_compl_point hθo one_pos

/-- **Involutions of contractible manifolds** (Bredon, *Introduction to Compact Transformation
Groups*, p. 338). Let `Y` be a contractible manifold without boundary of dimension `n + 1 ≥ 6` with
a smooth involution `J` and with orientations of `Y` and of the fixed set. If the complement of a
compact set is an open product end of an object `B` of dimension `n`, then `B` is `L`-equivalent to
the linear involution of the sphere. -/
theorem lEquivalent_linear_of_end [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Y]
    [SecondCountableTopology Y] [ContractibleSpace Y] [CompactSpace N] [T2Space N]
    [SimplyConnectedSpace N] (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n) (hdim : finrank ℝ E = n + 1)
    (hJ : ContMDiff I I ∞ J) (hJi : Involutive J) (hB : B.IsEnd o o' e₁ (Ioi 0))
    (hc₁ : ∀ s > 0, IsClosed (e₁ '' {p | s ≤ p.2}))
    (hK : ∀ s > 0, IsCompact (e₁ '' {p | s < p.2})ᶜ) :
    B.LEquivalent (SphereInvolution.linear hk0 hk.le).toSmoothInvolution := by
  obtain ⟨x, hx⟩ := B.exists_apply_eq
  obtain ⟨ψ, hψ, -⟩ := exists_isPositiveChart hk B hx
  have him : ∀ {S S' : Set ℝ}, (∀ t, t ∈ S ↔ t + 2 ∈ S') →
      (fun p : N × ℝ => e₁ (p.1, p.2 + 2)) '' {p | p.2 ∈ S} = e₁ '' {p | p.2 ∈ S'} :=
    fun {S S'} h => by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, (h _).1 hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(p.1, p.2 - 2), (h _).2 (by rwa [sub_add_cancel]), ?_⟩
        simp only [sub_add_cancel]
  let g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    ⟨(Equiv.mulRight₀ (1 / 2 : ℝ) (by norm_num)).trans (Equiv.addRight 1),
      ((contDiff_id.mul contDiff_const).add contDiff_const).contMDiff,
      ((contDiff_id.sub contDiff_const).mul contDiff_const).contMDiff⟩
  have hg : ∀ t, g t = t * (1 / 2) + 1 := fun _ => rfl
  let b : Euc (n + 1) → Euc (n + 1) := ballParam 0 1
  have hb : ∀ y, |b y 0| < 1 := fun y => by
    have h1 : ‖b y‖ < 1 := by simpa using ballParam_mem (0 : Euc (n + 1)) one_pos y
    exact lt_of_le_of_lt (PiLp.norm_apply_le (b y) 0) h1
  let Λ : Euc (n + 1) → N × ℝ := Prod.map ψ g ∘ splitFirstCoord n ∘ b
  have hΛ : ∀ y, 0 < (Λ y).2 ∧ (Λ y).2 < 2 := fun y => by
    have h1 := abs_lt.1 (hb y)
    have h2 : (Λ y).2 = b y 0 * (1 / 2) + 1 := rfl
    rw [h2]
    constructor <;> linarith [h1.1, h1.2]
  have hΛd : IsLocalDiffeomorph (𝓡 (n + 1)) (modelQ n) ∞ Λ := fun y => by
    have h1 : IsLocalDiffeomorphAt (modelQ n) (modelQ n) ∞ (Prod.map ψ g)
        (splitFirstCoord n (b y)) :=
      (hψ.isLocalDiffeomorph _).prodMap (g.isLocalDiffeomorph _)
    exact ((isLocalDiffeomorph_ballParam 0 one_pos y).comp
      (hg := (splitFirstCoord n).isLocalDiffeomorph _)).comp (hg := h1)
  have hΛi : Injective Λ := (hψ.injective.prodMap g.injective).comp
    ((splitFirstCoord n).injective.comp (injective_ballParam 0 1))
  refine lEquivalent_linear_of_chart (θ := e₁ ∘ Λ) h5 hk0 hk hdim hJ hJi
    (hB.shift (V := Ioi 0) (c := 2) fun t (ht : 0 < t) => show 0 < t + 2 by linarith)
    (fun s hs => ?_) ?_ (fun y => (hΛd y).comp (hg := hB.diffeo _ (hΛ y).1))
    (fun y z h => hΛi (hB.injOn (hΛ y).1 (hΛ z).1 h)) (fun y => ?_) fun y p hp h => ?_
  · rw [show {p : N × ℝ | s ≤ p.2} = {p | p.2 ∈ Ici s} from rfl,
      him (S' := Ici (s + 2)) fun t => (add_le_add_iff_right 2).symm]
    exact hc₁ (s + 2) (by linarith)
  · rw [show {p : N × ℝ | 2 < p.2} = {p | p.2 ∈ Ioi 2} from rfl,
      him (S' := Ioi (2 + 2)) fun t => (add_lt_add_iff_right 2).symm]
    exact hK (2 + 2) (by norm_num)
  · have h1 : Λ (linInvolution (n + 1) (k + 1) y) = (B (Λ y).1, (Λ y).2) := by
      have h2 : b (linInvolution (n + 1) (k + 1) y) = linInvolution (n + 1) (k + 1) (b y) :=
        linInvolution_ballParam (map_zero _) one_pos y
      refine Prod.ext ?_ ?_
      · change ψ (tailVec (b _)) = B (ψ (tailVec (b y)))
        rw [h2, tailVec_linInvolution, hψ.apply_eq]
      · change g (b _ 0) = g (b y 0)
        rw [h2, linInvolution_apply_zero]
    exact (congrArg e₁ h1).trans (hB.apply_eq _ _ (hΛ y).1)
  · have h1 := hB.injOn (hΛ y).1 (show (p.1, p.2 + 2).2 ∈ Ioi 0 from by
      change 0 < p.2 + 2
      linarith) h
    have h2 := (hΛ y).2
    rw [h1] at h2
    change p.2 + 2 < 2 at h2
    linarith

end SmoothInvolution

end TopComb
